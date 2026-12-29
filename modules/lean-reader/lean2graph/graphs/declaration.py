from __future__ import annotations

import json
from importlib.resources import files
from pathlib import Path

import networkx as nx
import re
import yaml

from lean2graph.graphs.reference_filter import REFERENCE_FILTER


_ROLE_PREFIXES = yaml.safe_load(
    files("lean2graph").joinpath("config", "target_roles.yaml").read_text(encoding="utf-8")
)


def _target_role(
    name: str,
    kind: str,
    *,
    is_instance: bool = False,
    is_class: bool = False,
    is_projection: bool = False,
) -> str:
    for role in ("notation_infra", "logic_infra", "automation_internal"):
        if any(name == prefix or name.startswith(prefix) for prefix in _ROLE_PREFIXES[role]):
            return role
    if is_instance:
        return "instance"
    if is_class:
        return "type_former"
    if is_projection:
        return "projection"
    role = {
        "thm": "lemma",
        "theorem": "lemma",
        "instance": "instance",
        "defn": "definition",
        "def": "definition",
        "opaque": "definition",
        "axiom": "axiom",
        "ctor": "constructor",
        "constructor": "constructor",
        "induct": "type_former",
        "inductive": "type_former",
        "quot": "type_former",
        "rec": "recursor",
        "recursor": "recursor",
        "structure": "type_former",
        "class": "type_former",
    }.get(kind)
    if role is None:
        return "definition" if name.startswith(("Nat.", "Int.", "Fin.", "List.", "Array.", "String.")) else "lemma"
    return role


_AUXILIARY_SUFFIXES = (
    re.compile(r"(?:^|[._])_?proof_[0-9]+$"),
    re.compile(r"(?:^|[._])match_[0-9]+$"),
    re.compile(r"\.eq_(?:[0-9]+|def)$"),
    re.compile(r"\.(?:_f|_unsafe_rec)$"),
    re.compile(r"\.(?:_unary|_binary)$"),
    re.compile(r"\._?sparseCasesOn_[0-9]+$"),
    re.compile(r"(?:^|[._])_?(?:unfold|sunfold|lambda|closed|spec|aux)(?:_[A-Za-z0-9]+)*$"),
    re.compile(r"(?:^|[._])_?cstage[A-Za-z0-9_]*$"),
)


class DeclarationDAG:
    def __init__(self, project_id: str, scope: str = "project", keep_aux: bool = False) -> None:
        self.project_id = project_id
        self.scope = scope
        self.keep_aux = keep_aux
        self.graph = nx.MultiDiGraph()
        self.graph.graph["project_id"] = project_id
        self.graph.graph["edge_convention"] = (
            "declaration: dependent -> dependency; "
            "proof: claim -> inference -> claim; refs: inference -> declaration"
        )
        self.graph.graph["schema_version"] = 3
        self.graph.graph["reference_filter"] = REFERENCE_FILTER
        self.folded_into: dict[str, str] = {}
        self.aux_claims: dict[str, list[dict]] = {}

    @staticmethod
    def _has_source_range(value: object) -> bool:
        if isinstance(value, str):
            try:
                value = json.loads(value)
            except json.JSONDecodeError:
                return False
        try:
            return (
                isinstance(value, dict)
                and isinstance(value.get("start"), dict)
                and isinstance(value.get("end"), dict)
                and int(value["start"].get("line", 0)) > 0
                and int(value["end"].get("line", 0)) > 0
            )
        except (TypeError, ValueError):
            return False

    @classmethod
    def _is_unlocated_simp_auxiliary(cls, record: dict) -> bool:
        return bool(
            re.search(r"(?:^|\.)_simp_[0-9]+$", str(record.get("name", "")))
            and not cls._has_source_range(record.get("range"))
        )

    @staticmethod
    def _is_auxiliary_name(name: str) -> bool:
        return name.startswith("_private.") or name.startswith("_root_._private.") or any(
            pattern.search(name) for pattern in _AUXILIARY_SUFFIXES
        )

    @staticmethod
    def _aux_parent(
        name: str,
        project_names: set[str],
        *,
        is_auxiliary: bool = False,
        is_matcher: bool = False,
        is_private: bool = False,
    ) -> str | None:
        if not (
            is_auxiliary
            or is_matcher
            or is_private
            or DeclarationDAG._is_auxiliary_name(name)
        ):
            return None

        candidates: list[str] = []
        if name.startswith("_private.") or name.startswith("_root_._private."):
            private_name = name.removeprefix("_root_._private.").removeprefix("_private.")
            parts = private_name.split(".")
            if len(parts) >= 3 and parts[1].isdigit():
                private_name = ".".join([parts[0], *parts[2:]])
                candidates.append(private_name)
            suffix = parts[-1]
            matching_names = sorted(
                candidate for candidate in project_names
                if candidate.rsplit(".", 1)[-1] == suffix
            )
            if len(matching_names) == 1:
                candidates.append(matching_names[0])
        for marker in (
            r"\._proof_[0-9]+$",
            r"\.proof_[0-9]+$",
            r"\.match_[0-9]+$",
            r"\.eq_[0-9]+$",
            r"\.eq_def$",
            r"\._?f$",
            r"\._?unsafe_rec$",
            r"\._?sparseCasesOn_[0-9]+$",
            r"\._?(?:unfold|sunfold|lambda|closed|spec|aux)(?:_[A-Za-z0-9]+)*$",
            r"\._?cstage[A-Za-z0-9_]*$",
        ):
            stripped = re.sub(marker, "", name)
            if stripped != name:
                candidates.append(stripped)
        if "_proof_" in name and not name.startswith("_private."):
            candidates.append(re.sub(r"_proof_[0-9]+$", "", name).rstrip("._"))
        if name.startswith("_proof_"):
            candidates.extend(sorted(
                candidate for candidate in project_names
                if name.startswith(candidate + "_proof_")
            ))
        for candidate in candidates:
            if candidate in project_names:
                return candidate
        return None

    def add_project_declarations(
        self,
        declarations: list[dict],
        *,
        source_files: dict[str, str],
        tactic_records: list[dict] | None = None,
        constant_meta: dict[str, dict] | None = None,
        used_in_steps: dict[str, int] | None = None,
    ) -> None:
        constant_meta = constant_meta or {}
        used_in_steps = used_in_steps or {}
        project_records = {record["name"]: record for record in declarations}
        project_names = {
            name
            for name, record in project_records.items()
            if not self._is_unlocated_simp_auxiliary(record)
        }
        auxiliary_parents: dict[str, str] = {}
        for record in declarations:
            name = record["name"]
            extractor_parent = record.get("aux_parent")
            if isinstance(extractor_parent, str) and extractor_parent in project_records:
                auxiliary_parents[name] = extractor_parent
                continue
            if isinstance(extractor_parent, str) and extractor_parent:
                auxiliary_parents[name] = extractor_parent
                continue
            if record.get("aux_kind") is None and record.get("aux_parent") is None and not (
                record.get("is_auxiliary")
                or record.get("is_matcher")
                or record.get("is_private")
                or self._is_auxiliary_name(name)
            ):
                continue
            parent = self._aux_parent(
                name,
                project_names - {name},
                is_auxiliary=bool(record.get("is_auxiliary", False)),
                is_matcher=bool(record.get("is_matcher", False)),
                is_private=bool(record.get("is_private", False)),
            )
            if parent:
                auxiliary_parents[name] = parent
        for auxiliary in sorted(auxiliary_parents):
            parent = auxiliary_parents[auxiliary]
            visited = {auxiliary}
            while parent in auxiliary_parents and parent not in visited:
                visited.add(parent)
                parent = auxiliary_parents[parent]
            auxiliary_parents[auxiliary] = parent
        folded = {} if self.keep_aux else auxiliary_parents
        self.folded_into = auxiliary_parents
        project_names.difference_update(folded)
        self.aux_claims = {name: [] for name in project_names}
        for auxiliary, parent in sorted(auxiliary_parents.items()):
            if parent not in self.aux_claims:
                continue
            record = project_records.get(auxiliary)
            if not record:
                continue
            self.aux_claims[parent].append(
                {
                    "name": auxiliary,
                    "statement_pretty": record.get("statement_pretty")
                    or record.get("aux_statement_pretty")
                    or record.get("type_pretty", ""),
                    "type_expr_id": record.get("type_expr_id"),
                    "origin": "lean_env",
                }
            )

        for record in declarations:
            name = record["name"]
            if name not in project_names:
                continue
            if not self.keep_aux and name in folded:
                continue
            decl_id = f"decl:{self.project_id}:{name}"
            range_record = (
                project_records[auxiliary_parents[name]]
                if self.keep_aux and name in auxiliary_parents
                else record
            )
            range_value = range_record.get("range")
            if isinstance(range_value, str):
                try:
                    range_value = json.loads(range_value)
                except json.JSONDecodeError:
                    range_value = None
            statement_pretty = record.get("statement_pretty") or record.get("type_pretty", "")
            target_role = _target_role(
                name,
                record["kind"],
                is_instance=bool(record.get("is_instance", False)),
                is_class=bool(record.get("is_class", False)),
                is_projection=bool(record.get("is_projection", False)),
            )
            if record["kind"] in {"def", "defn"}:
                stripped = statement_pretty.strip()
                if stripped.endswith(("Type", "Sort")) or ".Type" in stripped or "Sort " in stripped:
                    target_role = "type_abbrev"
            node_data = {
                "name": name,
                "kind": record["kind"],
                "statement_pretty": statement_pretty,
                "type_expr_id": record.get("type_expr_id", ""),
                "module": record["module"],
                "origin": "lean_env",
                "range": range_value if isinstance(range_value, dict) else None,
                "name_range": range_record.get("name_range"),
                "range_origin": range_record.get(
                    "range_origin",
                    "lean" if isinstance(range_value, dict) else "none",
                ),
                "synthetic": range_value is None,
                "project": True,
                "is_instance": bool(record.get("is_instance", False)),
                "is_class": bool(record.get("is_class", False)),
                "is_projection": bool(record.get("is_projection", False)),
                "is_auto_generated": bool(record.get("is_auto_generated", False)),
                "folded_into": None,
                "aux_claims": self.aux_claims.get(name, []),
                "automation_summary": self._automation_summary(record, tactic_records or []),
                "used_in_steps": int(used_in_steps.get(decl_id, used_in_steps.get(name, 0))),
                "target_role": target_role,
            }
            docstring = record.get("docstring")
            if isinstance(docstring, str) and docstring.strip():
                node_data["docstring"] = docstring
            self.graph.add_node(decl_id, **node_data)

        pending_edges: dict[tuple[str, str, str], dict] = {}
        pending_metadata: dict[str, dict] = {}
        folded_external: dict[str, str] = {}
        for const_name, meta in constant_meta.items():
            parent = meta.get("aux_parent")
            if isinstance(parent, str) and parent and parent != const_name:
                folded_external[const_name] = parent
        folded_all = {**folded_external, **folded}
        for record in declarations:
            source_name = folded.get(record["name"], record["name"])
            if source_name not in project_names:
                continue
            source_id = f"decl:{self.project_id}:{source_name}"
            refs = record.get("const_refs", [])
            ref_metadata = {item["const_name"]: item for item in refs}
            for ref in refs:
                const_name = ref["const_name"]
                target_name = folded_all.get(const_name, const_name)
                if target_name == source_name:
                    continue
                target_record = project_records.get(target_name)
                target_data = target_record or constant_meta.get(const_name) or ref_metadata.get(const_name, {})
                if target_name in project_names:
                    target_id = f"decl:{self.project_id}:{target_name}"
                else:
                    target_id = f"decl:external:{target_name}"
                    pending_metadata.setdefault(target_id, target_data)

                origin = str(ref.get("origin", ""))
                if origin == "type":
                    edge_type = "type_uses"
                    usage_kind = "type_level"
                elif origin == "body":
                    edge_type = "body_uses"
                    usage_kind = ref.get("usage_kind", "argument")
                elif origin == "proof":
                    edge_type = "proof_uses"
                    usage_kind = ref.get("usage_kind", "argument")
                elif origin == "value":
                    if record["kind"] in {"def", "defn", "instance", "opaque"}:
                        edge_type = "body_uses"
                    else:
                        edge_type = "proof_uses"
                    usage_kind = ref.get("usage_kind", "applied_head")
                else:
                    raise ValueError(
                        f"Unsupported constant-reference origin {origin!r} "
                        f"on declaration {record['name']}"
                    )
                if usage_kind not in {"applied_head", "argument", "type_level"}:
                    raise ValueError(
                        f"Unsupported usage_kind {usage_kind!r} on {record['name']} -> {const_name}"
                    )
                if edge_type == "type_uses":
                    usage_kind = "type_level"
                target_role = _target_role(
                    target_name,
                    target_data.get("kind", "unknown"),
                    is_instance=bool(target_data.get("is_instance", False)),
                    is_class=bool(target_data.get("is_class", False)),
                    is_projection=bool(target_data.get("is_projection", False)),
                )
                aux_origin = folded.get(record["name"]) == source_name
                if aux_origin:
                    evidence = f"via_aux:{record['name']}"
                elif const_name in folded_all:
                    evidence = f"via_aux:{const_name}"
                else:
                    evidence = f"{origin}:Expr.getUsedConstants"
                edge_key = (source_id, target_id, edge_type)
                edge_data = pending_edges.setdefault(
                    edge_key,
                    {
                        "count": 0,
                        "usage_kinds": set(),
                        "evidence": set(),
                        "target_role": target_role,
                    },
                )
                edge_data["count"] += int(ref.get("count", 1))
                edge_data["usage_kinds"].add(usage_kind)
                edge_data["evidence"].add(evidence)

        for external_id, ref_data in sorted(pending_metadata.items()):
            external_name = external_id.removeprefix("decl:external:")
            statement_pretty = (
                ref_data.get("statement_pretty")
                or ref_data.get("type_pretty")
                or ""
            )
            external_role = _target_role(
                external_name,
                ref_data.get("kind", "unknown"),
                is_instance=bool(ref_data.get("is_instance", False)),
                is_class=bool(ref_data.get("is_class", False)),
                is_projection=bool(ref_data.get("is_projection", False)),
            )
            if ref_data.get("kind") in {"def", "defn"}:
                stripped = statement_pretty.strip()
                if stripped.endswith(("Type", "Sort")) or ".Type" in stripped or "Sort " in stripped:
                    external_role = "type_abbrev"
            if not statement_pretty:
                statement_pretty = external_name
            node_data = {
                "name": external_name,
                "kind": ref_data.get("kind", "unknown"),
                "target_role": external_role,
                "statement_pretty": statement_pretty,
                "type_expr_id": ref_data.get("type_expr_id") or "",
                "module": ref_data.get("module") or ref_data.get("module_name"),
                "origin": "lean_env",
                "range": None,
                "name_range": None,
                "range_origin": "none",
                "synthetic": True,
                "project": False,
                "is_instance": bool(ref_data.get("is_instance", False)),
                "is_class": bool(ref_data.get("is_class", False)),
                "is_projection": bool(ref_data.get("is_projection", False)),
                "is_auto_generated": bool(ref_data.get("is_auto_generated", False)),
            }
            docstring = ref_data.get("docstring")
            if isinstance(docstring, str) and docstring.strip():
                node_data["docstring"] = docstring
            self.graph.add_node(external_id, **node_data)

        for (source, target, edge_type), edge_data in sorted(pending_edges.items()):
            usage_kinds = sorted(edge_data["usage_kinds"])
            evidence = " | ".join(sorted(edge_data["evidence"]))
            key = json.dumps(
                [source, target, edge_type, usage_kinds],
                ensure_ascii=True,
                separators=(",", ":"),
            )
            self.graph.add_edge(
                source,
                target,
                key=key,
                type=edge_type,
                usage_kind=usage_kinds,
                count=edge_data["count"],
                origin="lean_env",
                evidence=evidence,
                target_role=edge_data["target_role"],
            )
        self.normalize_graph()

    def normalize_graph(self) -> None:
        self.graph.graph["reference_filter"] = REFERENCE_FILTER
        self.graph.graph["edge_convention"] = (
            "declaration: dependent -> dependency; "
            "proof: claim -> inference -> claim; refs: inference -> declaration"
        )
        for _node, data in self.graph.nodes(data=True):
            if self._is_unlocated_simp_auxiliary(data):
                data["project"] = False
            if not data.get("statement_pretty"):
                fallback = data.get("type_pretty") or data.get("pretty")
                if fallback:
                    data["statement_pretty"] = fallback
            data.pop("type_pretty", None)
            data.pop("pretty", None)
            docstring = data.get("docstring")
            if not isinstance(docstring, str) or not docstring.strip():
                data.pop("docstring", None)

        grouped: dict[tuple[str, str, str], dict] = {}
        for source, target, _key, data in list(
            self.graph.edges(data=True, keys=True)
        ):
            key = (source, target, str(data.get("type", "")))
            item = grouped.setdefault(
                key,
                {
                    "count": 0,
                    "usage_kinds": set(),
                    "evidence": set(),
                    "origin": set(),
                    "target_role": data.get("target_role", "lemma"),
                },
            )
            item["count"] += int(data.get("count", 1))
            usage_kinds = data.get("usage_kind", "argument")
            if isinstance(usage_kinds, str):
                usage_kinds = [usage_kinds]
            item["usage_kinds"].update(usage_kinds)
            evidence = data.get("evidence", "")
            if isinstance(evidence, str) and evidence:
                item["evidence"].update(evidence.split(" | "))
            elif isinstance(evidence, list):
                item["evidence"].update(str(value) for value in evidence if value)
            origin = data.get("origin", "")
            if origin:
                item["origin"].add(str(origin))

        self.graph.remove_edges_from(list(self.graph.edges(keys=True)))
        for (source, target, edge_type), item in sorted(grouped.items()):
            usage_kinds = sorted(item["usage_kinds"])
            key = json.dumps(
                [source, target, edge_type, usage_kinds],
                ensure_ascii=True,
                separators=(",", ":"),
            )
            self.graph.add_edge(
                source,
                target,
                key=key,
                type=edge_type,
                usage_kind=usage_kinds,
                count=item["count"],
                origin=" | ".join(sorted(item["origin"])),
                evidence=" | ".join(sorted(item["evidence"])),
                target_role=item["target_role"],
            )

    @staticmethod
    def _automation_summary(record: dict, tactic_records: list[dict]) -> dict[str, bool]:
        tactic_names = {
            "omega",
            "ring",
            "linarith",
            "nlinarith",
            "norm_num",
            "positivity",
            "simp",
            "decide",
            "aesop",
        }
        name_by_syntax = {
            "normnum": "norm_num",
            "omega": "omega",
            "ring": "ring",
            "linarith": "linarith",
            "nlinarith": "nlinarith",
            "positivity": "positivity",
            "simp": "simp",
            "decide": "decide",
            "aesop": "aesop",
        }
        result: set[str] = set()
        declaration_range = record.get("range")
        if isinstance(declaration_range, str):
            try:
                declaration_range = json.loads(declaration_range)
            except json.JSONDecodeError:
                declaration_range = None
        start = (declaration_range or {}).get("start", {}).get("line")
        end = (declaration_range or {}).get("end", {}).get("line")
        for tactic in tactic_records:
            if tactic.get("module") != record.get("module"):
                continue
            line = tactic.get("range", {}).get("start", {}).get("line")
            if (
                start is not None
                and end is not None
                and line is not None
                and not start <= line <= end
            ):
                continue
            syntax_tail = str(tactic.get("syntax_kind", "")).rsplit(".", 1)[-1].lower()
            name = name_by_syntax.get(syntax_tail)
            if name:
                result.add(name)
        if not result:
            for ref in record.get("const_refs", []):
                name = str(ref.get("const_name", ""))
                if name.startswith(("Lean.Omega.", "Mathlib.Tactic.Omega.")):
                    result.add("omega")
                elif name.startswith("Mathlib.Tactic.Ring"):
                    result.add("ring")
                elif name.startswith("Mathlib.Tactic.Linarith"):
                    result.add("linarith")
                elif name.startswith("Mathlib.Tactic.NormNum"):
                    result.add("norm_num")
        return {name: True for name in sorted(result & tactic_names)}

    def narrative_edge_keys(self):
        for source, target, key, data in self.graph.edges(data=True, keys=True):
            target_data = self.graph.nodes[target]
            role = target_data.get("target_role")
            project = target_data.get("project")
            if role == "type_abbrev":
                if project and data.get("type") == "type_uses":
                    yield source, target, key
            elif project or role in {"lemma", "definition"}:
                yield source, target, key

    def narrative_node_ids(self) -> set[str]:
        nodes = {node for node, data in self.graph.nodes(data=True) if data.get("project")}
        for source, target, _ in self.narrative_edge_keys():
            nodes.update((source, target))
        return nodes

    def write(self, directory: Path) -> tuple[Path, Path]:
        self.normalize_graph()
        directory.mkdir(parents=True, exist_ok=True)
        json_path = directory / "declaration_dag.json"
        full_json_path = directory / "declaration_dag.full.json"
        graphml_path = directory / "declaration_dag.graphml"
        full_nodes = [
            {"id": node, **dict(data)}
            for node, data in sorted(
                self.graph.nodes(data=True),
                key=lambda item: item[0],
            )
        ]
        full_edges = [
            {"source": source, "target": target, "key": key, **dict(data)}
            for source, target, key, data in sorted(
                self.graph.edges(data=True, keys=True),
                key=lambda item: (item[0], item[1], str(item[2])),
            )
        ]
        full_data = {
            "directed": True,
            "project_id": self.project_id,
            "edge_convention": self.graph.graph["edge_convention"],
            "schema_version": 3,
            "reference_filter": REFERENCE_FILTER,
            "profile": "full",
            "nodes": full_nodes,
            "edges": full_edges,
        }
        full_json = json.dumps(
            full_data,
            ensure_ascii=False,
            indent=2,
            sort_keys=True,
        ) + "\n"
        json_path.write_text(full_json, encoding="utf-8")
        full_json_path.write_text(full_json, encoding="utf-8")

        graphml_graph = nx.MultiDiGraph()
        graphml_graph.graph.update(
            {
                key: json.dumps(value) if isinstance(value, (dict, list)) else value
                for key, value in self.graph.graph.items()
            }
        )
        for node, data in self.graph.nodes(data=True):
            graphml_graph.add_node(
                node,
                **{
                    key: json.dumps(value) if isinstance(value, (dict, list)) else ("" if value is None else value)
                    for key, value in data.items()
                },
            )
        for source, target, key, data in self.graph.edges(data=True, keys=True):
            graphml_graph.add_edge(
                source,
                target,
                key=key,
                **{
                    key: json.dumps(value) if isinstance(value, (dict, list)) else ("" if value is None else value)
                    for key, value in data.items()
                },
            )
        nx.write_graphml(graphml_graph, graphml_path)

        narrative = nx.MultiDiGraph()
        narrative.graph.update(self.graph.graph)
        for node, data in self.graph.nodes(data=True):
            if data.get("project"):
                narrative.add_node(node, **data)
        for source, target, key in self.narrative_edge_keys():
            if source not in narrative:
                narrative.add_node(source, **self.graph.nodes[source])
            if target not in narrative:
                narrative.add_node(target, **self.graph.nodes[target])
            narrative.add_edge(source, target, key=key, **self.graph.edges[source, target, key])
        narrative_path = directory / "declaration_dag.narrative.json"
        narrative_path.write_text(
            json.dumps(
                {
                    "directed": True,
                    "project_id": self.project_id,
                    "edge_convention": self.graph.graph["edge_convention"],
                    "schema_version": 3,
                    "reference_filter": REFERENCE_FILTER,
                    "profile": "narrative",
                    "nodes": [
                        {"id": node, **dict(attrs)}
                        for node, attrs in sorted(
                            narrative.nodes(data=True),
                            key=lambda item: item[0],
                        )
                    ],
                    "edges": [
                        {"source": source, "target": target, "key": key, **dict(attrs)}
                        for source, target, key, attrs in sorted(
                            narrative.edges(data=True, keys=True),
                            key=lambda item: (item[0], item[1], str(item[2])),
                        )
                    ],
                },
                ensure_ascii=False,
                indent=2,
                sort_keys=True,
            ) + "\n",
            encoding="utf-8",
        )
        return json_path, graphml_path


def write_import_graph(root: Path, project_id: str, directory: Path) -> tuple[Path, Path]:
    graph = nx.DiGraph()
    graph.graph["project_id"] = project_id
    graph.graph["edge_convention"] = "module -> imported module"
    for source in sorted(p for p in root.rglob("*.lean") if ".lake" not in p.parts):
        rel = source.relative_to(root)
        module = ".".join(rel.with_suffix("").parts)
        graph.add_node(module, origin="lean_env", synthetic=False)
        text = source.read_text(encoding="utf-8", errors="replace")
        for match in re.finditer(r"(?m)^import\s+([A-Za-z0-9_.]+)", text):
            imported = match.group(1)
            graph.add_node(imported, origin="lean_env", synthetic=True)
            graph.add_edge(module, imported, origin="source_text")
    directory.mkdir(parents=True, exist_ok=True)
    json_path = directory / "import_graph.json"
    graphml_path = directory / "import_graph.graphml"
    json_path.write_text(
        json.dumps(
            {
                "directed": True,
                "project_id": project_id,
                "schema_version": 3,
                "nodes": [{"id": node, **dict(data)} for node, data in graph.nodes(data=True)],
                "edges": [
                    {"source": source, "target": target, **dict(data)}
                    for source, target, data in graph.edges(data=True)
                ],
            },
            ensure_ascii=False,
            indent=2,
            sort_keys=True,
        )
        + "\n",
        encoding="utf-8",
    )
    nx.write_graphml(graph, graphml_path)
    return json_path, graphml_path
