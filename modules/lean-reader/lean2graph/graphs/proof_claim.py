from __future__ import annotations

import json
import re
from importlib.resources import files
from pathlib import Path

import networkx as nx
import yaml

from lean2graph.graphs.reference_filter import REFERENCE_FILTER, is_infrastructure_reference


_TACTIC_ROLES = yaml.safe_load(
    files("lean2graph").joinpath("config", "tactic_roles.yaml").read_text(encoding="utf-8")
)


def _nearest_comment(comments: list, line: int) -> str | None:
    if not comments:
        return None
    nearest = min(comments, key=lambda c: abs(c.start_line - line))
    if nearest.start_line <= line <= nearest.end_line or abs(nearest.start_line - line) <= 1:
        return nearest.text
    return None


def _clean_statement(text: str) -> str:
    return re.sub(r"\s+", " ", text).strip()


_CALC_RELATION = re.compile(r"<=|>=|≤|≥|<|>|=|≠|≈|∈|∉|⊆|↔|≃|≡|≅|∼|∣")


def _calc_source_rows(source_lines: list[str], range_value: dict) -> list[dict]:
    start_line = max(1, range_value["start"]["line"])
    end_line = min(len(source_lines), range_value["end"]["line"])
    header_index = next(
        (
            index
            for index in range(start_line - 1, end_line)
            if source_lines[index].strip() == "calc"
        ),
        None,
    )
    if header_index is None:
        return []

    def is_code_line(line: str) -> bool:
        stripped = line.strip()
        return bool(stripped) and not stripped.startswith(("--", "/-", "*", "-/"))

    body_lines = [
        (index, source_lines[index])
        for index in range(header_index + 1, end_line)
        if is_code_line(source_lines[index])
    ]
    if not body_lines:
        return []
    body_indent = min(
        len(line) - len(line.lstrip())
        for _, line in body_lines
    )
    row_starts = [
        index
        for index, line in body_lines
        if len(line) - len(line.lstrip()) == body_indent
    ]

    rows = []
    previous_right = ""
    for row_index, start_index in enumerate(row_starts):
        stop_index = (
            row_starts[row_index + 1]
            if row_index + 1 < len(row_starts)
            else end_line
        )
        segment_lines = source_lines[start_index:stop_index]
        segment = "\n".join(segment_lines).rstrip()
        assignment = re.search(r":=(?!=)", segment)
        if not assignment:
            continue
        left_side = segment[:assignment.start()]
        relation = _CALC_RELATION.search(left_side)
        if not relation:
            continue
        left_operand = left_side[:relation.start()].strip()
        right_operand = left_side[relation.end():].strip()
        if left_operand == "_" and previous_right:
            left_operand = previous_right
        statement = _clean_statement(
            f"{left_operand} {relation.group(0)} {right_operand}"
        )
        if not statement or not right_operand:
            continue
        previous_right = right_operand

        before_assignment = segment[:assignment.start()]
        assignment_line = start_index + before_assignment.count("\n") + 1
        assignment_column = len(before_assignment.rsplit("\n", 1)[-1]) + 2
        rows.append(
            {
                "start_line": start_index + 1,
                "text": segment,
                "statement": statement,
                "rhs_text": segment[assignment.end():].strip(),
                "assignment_line": assignment_line,
                "assignment_column": assignment_column,
                "range": {
                    "start": {"line": start_index + 1, "column": body_indent},
                    "end": {
                        "line": stop_index,
                        "column": len(source_lines[stop_index - 1].rstrip()),
                    },
                },
                "claim_range": {
                    "start": {"line": start_index + 1, "column": body_indent},
                    "end": {
                        "line": assignment_line,
                        "column": assignment_column,
                    },
                },
            }
        )
    return rows


def _normalize_range(value: dict | None) -> dict | None:
    if not isinstance(value, dict):
        return None
    start = value.get("start")
    end = value.get("end")
    if not isinstance(start, dict):
        return None
    result = {"start": {"line": int(start.get("line", 0)), "column": int(start.get("column", 0))}}
    if isinstance(end, dict):
        result["end"] = {"line": int(end.get("line", 0)), "column": int(end.get("column", 0))}
    else:
        result["end"] = {"line": int(start.get("line", 0)), "column": int(start.get("column", 0))}
    if result["end"]["line"] <= 0:
        return None
    return result


def _is_inaccessible_name(item: dict) -> bool:
    raw_name = str(item.get("name", item.get("user_name", "")))
    if bool(item.get("inaccessible_name", False)):
        return True
    return (
        not raw_name
        or raw_name == "_"
        or "✝" in raw_name
        or "._@" in raw_name
        or "_hyg" in raw_name
    )


def _rewrite_entries(tactic_text: str) -> list[dict[str, str]]:
    match = re.search(r"\b(?:rw|rwa|rewrite)\s*\[", tactic_text)
    if not match:
        return []
    start = match.end()
    nesting = 1
    end = start
    for index in range(start, len(tactic_text)):
        if tactic_text[index] == "[":
            nesting += 1
        elif tactic_text[index] == "]":
            nesting -= 1
            if nesting == 0:
                end = index
                break
    if nesting != 0:
        return []
    entries: list[str] = []
    entry_start = start
    nesting = 0
    for index in range(start, end):
        char = tactic_text[index]
        if char in "([{":
            nesting += 1
        elif char in ")]}":
            nesting -= 1
        elif char == "," and nesting == 0:
            entries.append(tactic_text[entry_start:index].strip())
            entry_start = index + 1
    entries.append(tactic_text[entry_start:end].strip())
    parsed: list[dict[str, str]] = []
    for entry in entries:
        direction = "forward"
        if entry.startswith(("←", "<-")):
            direction = "backward"
            entry = entry[1:].lstrip() if entry.startswith("←") else entry[2:].lstrip()
        name_match = re.match(r"[^\W\d]\w*(?:\.[^\W\d]\w*)*", entry, re.UNICODE)
        if name_match:
            parsed.append({"lemma": name_match.group(0), "direction": direction})
    return parsed


def _unfold_entries(tactic_text: str) -> list[dict[str, str]]:
    match = re.search(r"\bunfold\s+(.+?)(?:\s+at\s+|$)", tactic_text, re.DOTALL)
    if not match:
        return []
    return [
        {"lemma": name, "direction": "forward"}
        for name in re.findall(r"[^\W\d]\w*(?:\.[^\W\d]\w*)*", match.group(1), re.UNICODE)
    ]


def _is_wrapper_tactic(tactic_text: str, syntax_kind: str) -> bool:
    tail = syntax_kind.rsplit(".", 1)[-1]
    text = tactic_text.strip()
    return (
        tail in {
            "skip",
            "case",
            "caseTag",
            "byTactic",
            "tacticSeq",
            "tacticSeq1Indented",
            "tacticSeqBracketed",
        }
        or (
            not text
            and tail
            in {
                "byTactic",
                "tacticSeq",
                "tacticSeq1Indented",
                "tacticSeqBracketed",
            }
        )
        or text in {"by", "skip"}
        or bool(re.match(r"^case\s+[\w'.]+\s*=>", text))
        or bool(re.match(r"^(?:have|suffices|obtain)\b.*:=\s*by\b", text, re.DOTALL))
    )


def _is_trivial_wrapper(tactic_text: str, syntax_kind: str) -> bool:
    tail = syntax_kind.rsplit(".", 1)[-1]
    return (
        tail in {
            "skip",
            "case",
            "caseTag",
            "byTactic",
            "tacticSeq",
            "tacticSeq1Indented",
            "tacticSeqBracketed",
        }
        or not tactic_text.strip()
        or tactic_text.strip() in {"by", "skip"}
    )


class ProofClaimGraph:
    def __init__(self, project_id: str, decl_name: str) -> None:
        self.project_id = project_id
        self.decl_name = decl_name
        self.graph = nx.DiGraph()
        self.graph.graph.update(
            project_id=project_id,
            decl_name=decl_name,
            edge_convention=(
                "proof: claim -> inference -> claim; "
                "refs: inference -> declaration; declaration dependencies: dependent -> dependency"
            ),
            schema_version=3,
            reference_filter=REFERENCE_FILTER,
        )

    def classify_tactic(self, text: str, syntax_kind: str) -> tuple[str, str]:
        kind = syntax_kind or ""
        stripped = (text or "").strip()
        tail = kind.rsplit(".", 1)[-1].lower()
        if _is_wrapper_tactic(text, kind) and _is_trivial_wrapper(text, kind):
            return "wrapper", "open"
        for tactic, syntax_name in _TACTIC_ROLES.get("automation", {}).items():
            if kind == syntax_name or kind.endswith(f".{tactic}"):
                return f"automation:{tactic}", "closed"
        if re.match(r"^(?:have|suffices|obtain|let)\b", stripped):
            if re.match(r"^(?:have|suffices|obtain|let)\b", stripped) and ":= by" in stripped:
                return "claim_introduction", "open"
            if stripped.startswith("let "):
                return "local_definition", "open"
            return "claim_introduction", "open"
        if tail in {"calc", "calctactic"} or kind in {"Lean.calcTactic", "Lean.calcStep"} or stripped == "calc":
            if kind == "Lean.calcStep":
                return "term_construction", "open"
            return "calc", "open"
        text_automation = {
            "omega": "omega",
            "linarith": "linarith",
            "nlinarith": "nlinarith",
            "norm_num": "norm_num",
            "ring": "ring",
            "positivity": "positivity",
            "decide": "decide",
            "aesop": "aesop",
            "simpa": "simpa",
            "norm_cast": "norm_cast",
            "push_cast": "push_cast",
            "simp": "simp",
        }
        first_word = stripped.split(None, 1)[0] if stripped else ""
        if first_word in text_automation:
            return f"automation:{text_automation[first_word]}", "closed"
        if first_word in {"rw", "rwa", "rewrite"} or re.match(r"^rw\s*\[", stripped):
            return "rewrite", "closed"
        if first_word == "unfold":
            return "definition_unfolding", "open"
        if first_word in {"exact", "apply", "refine"}:
            return "lemma_application", "closed"
        if first_word in {"intro", "intros", "rintro"}:
            return "intro", "open"
        if first_word == "classical":
            return "context_setup", "open"
        if first_word in {"constructor", "left", "right", "split"}:
            return "case_split", "open"
        if first_word in {"cases", "rcases", "by_cases", "match"}:
            return "case_split", "open"
        if first_word in {"induction", "induct"}:
            return "induction", "open"
        if first_word == "let":
            return "local_definition", "open"
        for role, syntax_kinds in _TACTIC_ROLES.items():
            if role == "automation":
                continue
            for name in syntax_kinds:
                if kind == name or kind.endswith("." + name.rsplit(".", 1)[-1]):
                    return role, "open"
        if kind.startswith("Lean.Parser.Tactic."):
            return "other", "open"
        lower = stripped.lower()
        if lower and not lower.startswith(("·", "|")):
            return "other", "open"
        return "other", "open"

    def used_consts(
        self,
        payload: dict,
        known_declarations: dict[str, dict],
    ) -> list[dict]:
        raw = payload.get("used_consts")
        names: set[str] = set()
        if isinstance(raw, list):
            for item in raw:
                name = item.get("name") if isinstance(item, dict) else str(item)
                if name:
                    names.add(name)
        pending = list(names)
        expanded: set[str] = set()
        while pending:
            name = pending.pop()
            if name in expanded:
                continue
            expanded.add(name)
            metadata = known_declarations.get(name, {})
            if "_proof_" in name:
                pending.extend(
                    ref["const_name"]
                    for ref in metadata.get("const_refs", [])
                    if ref.get("origin") == "proof"
                )
        names = expanded
        result = []
        for name in sorted(names):
            metadata = known_declarations.get(name, {})
            target_role = metadata.get("target_role")
            if is_infrastructure_reference(name, target_role):
                continue
            kind = metadata.get("kind", "theorem")
            role = {
                "def": "definition",
                "instance": "instance",
                "projection": "projection",
                "constructor": "constructor",
                "inductive": "type_former",
                "structure": "type_former",
                "class": "type_former",
                "recursor": "recursor",
                "axiom": "axiom",
                "opaque": "definition",
                "quot": "type_former",
            }.get(kind, "lemma")
            target_role = target_role or role
            item = {
                "name": name,
                "role": role,
                "target_role": target_role,
                "origin": "lean_infotree",
                "kind": kind,
                "module": metadata.get("module"),
                "project": bool(metadata.get("project", name in known_declarations)),
                "is_instance": bool(metadata.get("is_instance", False)),
                "is_class": bool(metadata.get("is_class", False)),
                "is_projection": bool(metadata.get("is_projection", False)),
                "is_auto_generated": bool(metadata.get("is_auto_generated", False)),
                "statement_pretty": metadata.get("statement_pretty")
                or metadata.get("type_pretty", ""),
            }
            docstring = metadata.get("docstring")
            if isinstance(docstring, str) and docstring.strip():
                item["docstring"] = docstring
            result.append(item)
        return result

    @staticmethod
    def _resolve_const_name(name: str, known_declarations: dict[str, dict]) -> str | None:
        if name in known_declarations:
            return name
        matches = [
            candidate
            for candidate in known_declarations
            if candidate.endswith("." + name)
        ]
        return matches[0] if len(matches) == 1 else None

    def _rewrite_data(
        self,
        tactic_text: str,
        justification: str,
        known_declarations: dict[str, dict],
        ident_refs: list[dict] | None = None,
    ) -> tuple[list[dict[str, str]], list[dict]]:
        if justification not in {"rewrite", "definition_unfolding"}:
            return [], []
        unfold_tactic = justification == "definition_unfolding"
        entries = _unfold_entries(tactic_text) if unfold_tactic else _rewrite_entries(tactic_text)
        consts_by_name: dict[str, dict] = {}
        for entry in entries:
            resolved_candidates = {
                str(item.get("resolved_const"))
                for item in ident_refs or []
                if isinstance(item, dict)
                and item.get("resolved_const")
                and (
                    item.get("resolved_const") == entry["lemma"]
                    or str(item["resolved_const"]).endswith("." + entry["lemma"])
                )
            }
            resolved = (
                next(iter(resolved_candidates))
                if len(resolved_candidates) == 1
                else self._resolve_const_name(entry["lemma"], known_declarations)
            )
            metadata = known_declarations.get(resolved or "", {})
            entry["kind"] = (
                "unfold"
                if unfold_tactic or metadata.get("kind") in {"def", "defn", "definition", "opaque"}
                else "lemma"
            )
            if resolved:
                for const in self.used_consts(
                    {"used_consts": [resolved]},
                    known_declarations,
                ):
                    consts_by_name[const["name"]] = const
        return entries, list(consts_by_name.values())

    def _add_reference_edges(
        self,
        inference_id: str,
        payload: dict,
        used_consts: list[dict],
        known_declarations: dict[str, dict],
    ) -> None:
        ident_refs = payload.get("ident_refs", [])
        authored_names = {
            item.get("resolved_const")
            for item in ident_refs
            if isinstance(item, dict)
        }
        tactic_text = str(payload.get("tactic_text") or "")
        for const in used_consts:
            name = const["name"]
            metadata = known_declarations.get(name, const)
            if name not in known_declarations:
                self.graph.nodes[inference_id]["status"] = "partial"
                self.graph.nodes[inference_id]["partial_reason"] = "missing_const_metadata"
            is_project = bool(metadata.get("project", const.get("project", False)))
            ref_id = (
                f"decl:{self.project_id}:{name}"
                if is_project
                else f"decl:external:{name}"
            )
            provenance = (
                "authored"
                if name in authored_names
                else "automation_default"
                if any(token in tactic_text for token in ("simp", "rw", "omega", "norm_cast", "push_cast", "ring", "linarith", "norm_num", "decide", "aesop"))
                else "elaborated"
            )
            self.graph.add_edge(inference_id, ref_id, kind="refs", provenance=provenance)

    def _normalize_inference_graph(
        self,
        known_declarations: dict[str, dict],
        reference_payloads: dict[str, dict],
    ) -> None:
        inference_ids = [
            node for node, data in self.graph.nodes(data=True)
            if data.get("kind") == "inference"
        ]
        inference_set = set(inference_ids)
        metadata = dict(known_declarations)
        for _node, data in self.graph.nodes(data=True):
            if data.get("kind") == "decl" and data.get("name"):
                metadata.setdefault(
                    data["name"],
                    {
                        "kind": data.get("declaration_kind", "unknown"),
                        "target_role": data.get("target_role"),
                        "module": data.get("module"),
                        "project": data.get("project", False),
                        "statement_pretty": data.get("statement_pretty", ""),
                        "docstring": data.get("docstring"),
                    },
                )

        ranges = {
            node: _normalize_range(self.graph.nodes[node].get("range"))
            for node in inference_ids
        }
        parent_by_id: dict[str, str] = {}
        for child in inference_ids:
            child_range = ranges[child]
            child_data = self.graph.nodes[child]
            if child_data.get("hierarchy_origin") == "lean_infotree":
                old_parent = child_data.get("parent_inference")
                if old_parent in inference_set:
                    parent_by_id[child] = old_parent
                continue
            if child_data.get("syntax_kind") == "Lean.calcStep":
                old_parent = child_data.get("parent_inference")
                if old_parent in inference_set:
                    parent_by_id[child] = old_parent
                continue
            if not child_range:
                old_parent = child_data.get("parent_inference")
                if old_parent in inference_set:
                    parent_by_id[child] = old_parent
                continue
            child_start = child_range["start"]
            child_end = child_range["end"]
            enclosing = []
            for parent in inference_ids:
                if parent == child or not ranges[parent]:
                    continue
                if self.graph.nodes[parent].get("syntax_kind") == "Lean.calcStep":
                    continue
                parent_range = ranges[parent]
                parent_start = parent_range["start"]
                parent_end = parent_range["end"]
                starts_before = (parent_start["line"], parent_start["column"]) < (
                    child_start["line"],
                    child_start["column"],
                )
                ends_after = (parent_end["line"], parent_end["column"]) > (
                    child_end["line"],
                    child_end["column"],
                )
                if (
                    (parent_start["line"], parent_start["column"])
                    <= (child_start["line"], child_start["column"])
                    and (parent_end["line"], parent_end["column"])
                    >= (child_end["line"], child_end["column"])
                    and (starts_before or ends_after)
                ):
                    span = (
                        (parent_end["line"] - parent_start["line"]) * 1_000_000
                        + parent_end["column"]
                        - parent_start["column"]
                    )
                    enclosing.append((span, parent))
            if enclosing:
                parent_by_id[child] = min(enclosing)[1]
            else:
                old_parent = child_data.get("parent_inference")
                if old_parent in inference_set:
                    parent_by_id[child] = old_parent

        reset_scope_nodes = set()
        for node in inference_ids:
            data = self.graph.nodes[node]
            if node not in parent_by_id and str(data.get("scope_id") or "root") != "root":
                data["scope_id"] = "root"
                reset_scope_nodes.add(node)
        for node in reset_scope_nodes:
            related_edges = [
                *self.graph.in_edges(node, data=True),
                *self.graph.out_edges(node, data=True),
            ]
            for source, target, edge in related_edges:
                if edge.get("kind") == "premise":
                    claim_id = source
                elif edge.get("kind") == "conclusion":
                    claim_id = target
                else:
                    continue
                if self.graph.nodes[claim_id].get("kind") == "claim":
                    self.graph.nodes[claim_id]["scope_id"] = "root"

        depths: dict[str, int] = {}

        def depth_for(node: str, visiting: set[str] | None = None) -> int:
            if node in depths:
                return depths[node]
            if visiting is None:
                visiting = set()
            if node in visiting:
                raise ValueError("Tactic source ranges form a containment cycle")
            visiting.add(node)
            parent = parent_by_id.get(node)
            depth = depth_for(parent, visiting) + 1 if parent else 1
            visiting.remove(node)
            depths[node] = depth
            return depth

        for node in inference_ids:
            depth_for(node)

        for source, target, edge in list(self.graph.edges(data=True)):
            if edge.get("kind") in {"contains", "next_step"}:
                self.graph.remove_edge(source, target)

        children_by_parent: dict[str, list[str]] = {}
        siblings: dict[tuple[str, str], list[str]] = {}
        for node in inference_ids:
            data = self.graph.nodes[node]
            parent = parent_by_id.get(node)
            data["parent_inference"] = parent
            data["depth"] = depths[node]
            data["depth_origin"] = (
                "lean_infotree"
                if data.get("hierarchy_origin") == "lean_infotree"
                else "heuristic"
            )
            if parent:
                children_by_parent.setdefault(parent, []).append(node)
            if parent:
                self.graph.add_edge(parent, node, kind="contains")
            siblings.setdefault((str(data.get("scope_id", "root")), parent or "root"), []).append(node)

        def source_order(node: str) -> tuple[int, int, int, int, str]:
            value = ranges[node]
            if value:
                start = value["start"]
                end = value["end"]
                return (
                    start["line"],
                    start["column"],
                    end["line"],
                    end["column"],
                    node,
                )
            return (10**9, int(self.graph.nodes[node].get("ordinal", 0)), 0, 0, node)

        for sibling_ids in siblings.values():
            sibling_ids.sort(key=source_order)
            for ordinal, node in enumerate(sibling_ids, start=1):
                self.graph.nodes[node]["ordinal"] = ordinal
                self.graph.nodes[node]["ordinal_origin"] = "heuristic"
            for previous, current in zip(sibling_ids, sibling_ids[1:]):
                self.graph.add_edge(previous, current, kind="next_step")

        wrapper_ids = set()
        for node in inference_ids:
            data = self.graph.nodes[node]
            tactic_text = str(data.get("tactic_text", ""))
            syntax_kind = str(data.get("syntax_kind", ""))
            classical_wrapper = syntax_kind.endswith(".classical") and children_by_parent.get(node)
            if not classical_wrapper and not _is_wrapper_tactic(tactic_text, syntax_kind):
                continue
            is_have_wrapper = bool(
                re.match(r"^(?:have|suffices|obtain)\b.*:=\s*by\b", tactic_text, re.DOTALL)
            )
            if is_have_wrapper and not children_by_parent.get(node):
                continue
            wrapper_ids.add(node)
        for node in wrapper_ids:
            data = self.graph.nodes[node]
            syntax_kind = str(data.get("syntax_kind", ""))
            tactic_text = str(data.get("tactic_text", ""))
            if syntax_kind.endswith(".classical") or _is_trivial_wrapper(tactic_text, syntax_kind):
                data["justification_type"] = "wrapper"
                data["is_trivial"] = True
                data["role"] = "wrapper"
                data["main_line"] = False
                data["importance"] = 0.01
        for node in inference_ids:
            data = self.graph.nodes[node]
            justification = str(data.get("justification_type", ""))
            tactic_text = str(data.get("tactic_text", ""))
            rewrites, rewrite_consts = self._rewrite_data(
                tactic_text,
                justification,
                metadata,
                reference_payloads.get(node, {}).get("ident_refs"),
            )
            data["rewrites"] = rewrites
            consts_by_name = {
                const["name"]: const
                for const in data.get("used_consts", [])
                if isinstance(const, dict) and const.get("name")
            }
            consts_by_name.update(
                {const["name"]: const for const in rewrite_consts}
            )
            data["used_consts"] = [
                consts_by_name[name] for name in sorted(consts_by_name)
            ]

        def subtree_symbols(
            node: str,
            visited: set[str],
        ) -> tuple[dict[str, dict], set[str]]:
            if node in visited:
                return {}, set()
            visited.add(node)
            node_data = self.graph.nodes[node]
            consts = {
                const["name"]: const
                for const in node_data.get("used_consts", [])
                if isinstance(const, dict) and const.get("name")
            }
            fvars = {
                str(value) for value in node_data.get("used_fvars", []) if value
            }
            for child in children_by_parent.get(node, []):
                child_consts, child_fvars = subtree_symbols(child, visited)
                consts.update(child_consts)
                fvars.update(child_fvars)
            return consts, fvars

        def externally_visible_fvars(parent: str, values: set[str]) -> set[str]:
            descendant_nodes: set[str] = set()
            pending = list(children_by_parent.get(parent, []))
            while pending:
                descendant = pending.pop()
                if descendant in descendant_nodes:
                    continue
                descendant_nodes.add(descendant)
                pending.extend(children_by_parent.get(descendant, []))
            locally_produced_claims = {
                target
                for source, target, edge in self.graph.edges(data=True)
                if source in descendant_nodes
                and edge.get("kind") == "conclusion"
                and self.graph.nodes[target].get("kind") == "claim"
            }
            parent_scope = str(
                self.graph.nodes[parent].get("scope_id") or "root"
            )
            return {
                claim_id
                for claim_id in values
                if claim_id not in locally_produced_claims
                and (
                    not self.graph.has_node(claim_id)
                    or self.graph.nodes[claim_id].get("kind") != "claim"
                    or str(self.graph.nodes[claim_id].get("scope_id") or "root")
                    == parent_scope
                )
            }

        for node in sorted(wrapper_ids, key=lambda item: depths[item], reverse=True):
            data = self.graph.nodes[node]
            child_ids = children_by_parent.get(node, [])
            if child_ids:
                data["proof_term_pretty"] = None
                data["subproof_term_size"] = 0
            consts_by_name: dict[str, dict] = {}
            fvars: set[str] = set()
            for child in child_ids:
                child_consts, child_fvars = subtree_symbols(child, set())
                consts_by_name.update(child_consts)
                fvars.update(child_fvars)
            fvars = externally_visible_fvars(node, fvars)
            data["contains_consts"] = [
                consts_by_name[name] for name in sorted(consts_by_name)
            ]
            data["contains_fvars"] = sorted(fvars)

        calc_parent_ids = {
            parent
            for parent, child_ids in children_by_parent.items()
            if any(
                self.graph.nodes[child].get("syntax_kind") == "Lean.calcStep"
                for child in child_ids
            )
        }
        for node in calc_parent_ids:
            data = self.graph.nodes[node]
            data["used_fvars"] = sorted(
                externally_visible_fvars(node, set(data.get("used_fvars", [])))
            )

        final_goal_ids = [
            node for node, data in self.graph.nodes(data=True)
            if data.get("kind") == "claim" and data.get("role") == "final_goal"
        ]
        final_goal_id = final_goal_ids[0] if len(final_goal_ids) == 1 else None
        if final_goal_id:
            hierarchy_graph = nx.DiGraph()
            hierarchy_graph.add_nodes_from(inference_ids)
            hierarchy_graph.add_edges_from(
                (source, target)
                for source, target, edge in self.graph.edges(data=True)
                if edge.get("kind") == "contains"
            )
            candidates = [
                source
                for source, target, edge in self.graph.in_edges(final_goal_id, data=True)
                if edge.get("kind") == "conclusion" and source in inference_set
            ]
            candidate_set = set(candidates)
            leaf_candidates = [
                candidate
                for candidate in candidates
                if not any(
                    descendant in candidate_set
                    for descendant in nx.descendants(hierarchy_graph, candidate)
                )
            ]
            if leaf_candidates:
                chosen = max(
                    leaf_candidates,
                    key=lambda node: (
                        depths.get(node, 1),
                        source_order(node),
                        int(self.graph.nodes[node].get("ordinal", 0)),
                    ),
                )
                final_scope = str(
                    self.graph.nodes[final_goal_id].get("scope_id") or "root"
                )
                later_outer_steps = [
                    node
                    for node in inference_ids
                    if parent_by_id.get(node) is None
                    and str(self.graph.nodes[node].get("scope_id") or "root")
                    == final_scope
                    and node != chosen
                    and not nx.has_path(hierarchy_graph, node, chosen)
                    and source_order(node) > source_order(chosen)
                ]
                if later_outer_steps:
                    chosen = max(later_outer_steps, key=source_order)
                    self.graph.add_edge(chosen, final_goal_id, kind="conclusion")
                for source in candidates:
                    if source != chosen:
                        self.graph.remove_edge(source, final_goal_id)

        for node in inference_ids:
            data = self.graph.nodes[node]
            if node in wrapper_ids or node in calc_parent_ids:
                for source, target, edge in list(self.graph.in_edges(node, data=True)):
                    if edge.get("kind") == "premise" and self.graph.nodes[source].get("kind") == "claim":
                        self.graph.remove_edge(source, node)
                for claim_id in data.get("used_fvars", []):
                    if self.graph.has_node(claim_id):
                        self.graph.add_edge(claim_id, node, kind="premise")
            for source, target, edge in list(self.graph.out_edges(node, data=True)):
                if edge.get("kind") == "refs":
                    self.graph.remove_edge(node, target)
            payload = reference_payloads.get(node, {"tactic_text": data.get("tactic_text", "")})
            self._add_reference_edges(
                node,
                payload,
                data.get("used_consts", []),
                metadata,
            )

        contains_graph = nx.DiGraph()
        contains_graph.add_nodes_from(inference_ids)
        contains_graph.add_edges_from(
            (source, target)
            for source, target, edge in self.graph.edges(data=True)
            if edge.get("kind") == "contains"
        )
        for node in inference_ids:
            data = self.graph.nodes[node]
            data["subproof_step_count"] = len(nx.descendants(contains_graph, node))
            if data.get("is_trivial") and data.get("justification_type") == "wrapper":
                data["role"] = "wrapper"
                data["main_line"] = False
                data["importance"] = 0.01
            else:
                data["main_line"] = data.get("role") == "main_line"

        final_goal_id = final_goal_ids[0] if len(final_goal_ids) == 1 else None
        if final_goal_id:
            goal_importance = float(self.graph.nodes[final_goal_id].get("importance", 0.0))
            for _node, data in self.graph.nodes(data=True):
                if data.get("kind") == "claim" and data.get("role") in {"variable", "assumption"}:
                    data["importance"] = min(
                        float(data.get("importance", 0.0)),
                        max(0.0, goal_importance - 0.01),
                    )

    def _add_claim(
        self,
        claim_id: str,
        *,
        role: str,
        user_name: str,
        statement: str,
        range_value: dict | None,
        introduced_by: str,
        origin: str,
        scope_id: str = "root",
        inaccessible_name: bool = False,
        type_expr_id: str | None = None,
    ) -> None:
        statement = _clean_statement(statement)
        self.graph.add_node(
            claim_id,
            kind="claim",
            role=role,
            user_name=user_name,
            statement_pretty=statement,
            formal=statement,
            pretty=statement,
            type_expr_id=type_expr_id or f"expr:{self.project_id}:{claim_id}",
            scope_id=scope_id,
            introduced_by=introduced_by,
            range=_normalize_range(range_value),
            range_origin="lean" if range_value else "none",
            origin=origin,
            inaccessible_name=inaccessible_name,
            branch_tag=(
                scope_id.rsplit("/", 1)[-1]
                if scope_id != "root"
                else None
            ),
            is_trivial=False,
            is_final=role == "final_goal",
            fan_out=0,
            importance=0.0,
        )

    def add_declaration(
        self,
        record: dict,
        tactic_rows: list[tuple[str, str]],
        comments: list,
        known_declarations: dict[str, dict] | None = None,
        term_records: list[dict] | None = None,
        source_text: str = "",
    ) -> None:
        final_range = record.get("range")
        decl_id = f"claim:{self.project_id}:{self.decl_name}:final"
        type_pretty = _clean_statement(record.get("type_pretty", ""))
        statement_context = record.get("statement_context") or {}
        context_variables = statement_context.get("variables", [])
        context_assumptions = statement_context.get("assumptions", [])
        final_statement = _clean_statement(
            statement_context.get("goal_pretty") or type_pretty
        )
        root_binders: list[dict] = []
        for _row_id, payload_json in tactic_rows:
            try:
                payload = json.loads(payload_json)
            except (TypeError, json.JSONDecodeError):
                continue
            if payload.get("is_root_tactic") or payload.get("parent_tactic_id") is None:
                goals = payload.get("goals_before") or []
                if goals:
                    locals_ = goals[0].get("locals", []) or []
                    marked = [local for local in locals_ if local.get("is_binder_of_decl")]
                    if marked:
                        root_binders = marked
                if root_binders and goals:
                    root_target = goals[0].get("target_pretty")
                    if root_target and ":" not in final_statement[:1]:
                        final_statement = _clean_statement(root_target)
                    break
        if root_binders:
            context_variables = []
            context_assumptions = []
            for local in root_binders:
                entry = {
                    "name": local.get("user_name") or local.get("name", ""),
                    "user_name": local.get("user_name") or local.get("name", ""),
                    "fvar_id": local.get("fvar_id"),
                    "type_pretty": local.get("type_pretty", ""),
                    "type_expr_id": local.get("type_expr_id"),
                    "inaccessible_name": local.get("inaccessible_name", False),
                    "is_let": local.get("is_let", False),
                }
                if local.get("is_prop"):
                    context_assumptions.append(entry)
                else:
                    context_variables.append(entry)
        fallback_variables: list[tuple[str, str]] = []
        fallback_assumptions: list[str] = []
        if not context_variables and not context_assumptions and type_pretty.startswith("∀"):
            match = re.match(r"^∀\s*(.+?),\s*(.+)$", type_pretty)
            if match:
                binders, rest = match.groups()
                for chunk in re.findall(r"\{([^}]*)\}", binders):
                    names_type = chunk.split(":", 1)
                    names = re.findall(r"[A-Za-z_][A-Za-z0-9_]*", names_type[0])
                    fallback_variables.extend(
                        (name, names_type[1].strip() if len(names_type) > 1 else "")
                        for name in names
                    )
                arrow_parts = [p.strip() for p in re.split(r"\s*→\s*", rest)]
                final_statement = arrow_parts[-1] if arrow_parts else rest
                fallback_assumptions = arrow_parts[:-1]

        fvar_claim_ids: dict[str, str] = {}
        claim_names: dict[str, str] = {}
        initial_names: set[str] = set()
        anon_index = 0

        def display_name(item: dict) -> tuple[str, bool]:
            nonlocal anon_index
            raw_name = str(item.get("name", item.get("user_name", "")))
            inaccessible = _is_inaccessible_name(item)
            if inaccessible:
                anon_index += 1
                return f"h_anon_{anon_index}", True
            return raw_name, False

        for index, item in enumerate(context_variables):
            name, inaccessible = display_name(item)
            claim_id = f"claim:{self.project_id}:{self.decl_name}:variable:{index}"
            type_pretty = _clean_statement(item.get("type_pretty", ""))
            self._add_claim(
                claim_id,
                role="variable",
                user_name=name,
                statement=f"{name} : {type_pretty}",
                range_value=final_range,
                introduced_by="statement",
                origin="lean_env",
                inaccessible_name=inaccessible,
                type_expr_id=item.get("type_expr_id"),
            )
            initial_names.add(str(item.get("name", "")))
            if item.get("fvar_id"):
                fvar_claim_ids[item["fvar_id"]] = claim_id
            claim_names[name] = claim_id

        for index, item in enumerate(context_assumptions, start=1):
            name, inaccessible = display_name(item)
            claim_id = f"claim:{self.project_id}:{self.decl_name}:assumption:{index}"
            statement = _clean_statement(item.get("type_pretty", ""))
            self._add_claim(
                claim_id,
                role="assumption",
                user_name=name,
                statement=statement,
                range_value=final_range,
                introduced_by="statement",
                origin="lean_env",
                inaccessible_name=inaccessible,
                type_expr_id=item.get("type_expr_id"),
            )
            initial_names.add(str(item.get("name", "")))
            if item.get("fvar_id"):
                fvar_claim_ids[item["fvar_id"]] = claim_id
            claim_names[name] = claim_id

        for index, (name, type_name) in enumerate(fallback_variables):
            claim_id = f"claim:{self.project_id}:{self.decl_name}:variable:{index}"
            self._add_claim(
                claim_id,
                role="variable",
                user_name=name,
                statement=f"{name} : {type_name or 'ℕ'}",
                range_value=final_range,
                introduced_by="statement",
                origin="lean_env",
            )
            initial_names.add(name)
            claim_names[name] = claim_id

        assumption_types = [
            item.get("type_pretty", "") for item in context_assumptions
        ] or fallback_assumptions
        for index, assumption in enumerate(assumption_types, start=1):
            if context_assumptions:
                continue
            name = f"h{index}"
            claim_id = f"claim:{self.project_id}:{self.decl_name}:assumption:{index}"
            self._add_claim(
                claim_id,
                role="assumption",
                user_name=name,
                statement=assumption,
                range_value=final_range,
                introduced_by="statement",
                origin="lean_env",
            )
            initial_names.add(name)
            claim_names[name] = claim_id

        final_type_expr_id = statement_context.get("goal_expr_id")
        self._add_claim(
            decl_id,
            role="final_goal",
            user_name="",
            statement=final_statement,
            range_value=final_range,
            introduced_by="statement",
            origin="lean_env",
            type_expr_id=final_type_expr_id,
        )
        claim_names["goal"] = decl_id

        known_declarations = known_declarations or {}
        term_records = term_records or []
        source_lines = source_text.splitlines()
        reference_payloads: dict[str, dict] = {}

        def claim_visible(claim_id: str, scope_id: str) -> bool:
            claim_scope = str(self.graph.nodes[claim_id].get("scope_id", "root"))
            return claim_scope == "root" or claim_scope == scope_id or scope_id.startswith(
                claim_scope + "/"
            )

        def map_local_fvar(
            local: dict,
            *,
            allow_new: bool,
            inference_id: str,
            scope_id: str,
            range_value: dict | None,
            claim_role: str = "intermediate",
        ) -> str | None:
            nonlocal anon_index
            fvar_id = str(local.get("fvar_id", ""))
            if fvar_id and fvar_id in fvar_claim_ids:
                return fvar_claim_ids[fvar_id]
            raw_name = str(local.get("user_name", local.get("name", "")))
            inaccessible = _is_inaccessible_name(local)
            if (
                scope_id == "root"
                and raw_name in initial_names
                and raw_name in claim_names
            ):
                claim_id = claim_names[raw_name]
                if fvar_id:
                    fvar_claim_ids[fvar_id] = claim_id
                return claim_id
            if not allow_new:
                claim_id = claim_names.get(raw_name)
                return claim_id if claim_id and claim_visible(claim_id, scope_id) else None
            anon_index += 1
            user_name = (
                f"h_anon_{anon_index}"
                if not raw_name or raw_name == "_" or inaccessible
                else raw_name
            )
            statement = _clean_statement(str(local.get("type_pretty", "")))
            if not statement:
                return None
            new_claim_id = (
                f"claim:{self.project_id}:{self.decl_name}:intermediate:"
                f"{inference_id.rsplit(':', 1)[-1]}:{len(fvar_claim_ids)}"
            )
            self._add_claim(
                new_claim_id,
                role=claim_role,
                user_name=user_name,
                statement=statement,
                range_value=range_value,
                introduced_by=inference_id,
                origin="lean_infotree",
                scope_id=scope_id,
                inaccessible_name=(not raw_name or raw_name == "_" or inaccessible),
                type_expr_id=local.get("type_expr_id"),
            )
            if fvar_id:
                fvar_claim_ids[fvar_id] = new_claim_id
            if raw_name:
                claim_names[raw_name] = new_claim_id
            claim_names[user_name] = new_claim_id
            return new_claim_id

        def add_calc_substeps(
            inference_id: str,
            payload: dict,
            *,
            inference_count: int,
            scope_id: str,
            range_value: dict | None,
        ) -> tuple[list[str], bool]:
            if not range_value or not source_lines:
                return [], False
            calc_rows = _calc_source_rows(source_lines, range_value)
            if not calc_rows:
                return [], False

            claim_ids: list[str] = []
            child_inference_ids: list[str] = []
            all_complete = True
            for step_index, row in enumerate(calc_rows, start=1):
                source_line_number = row["start_line"]
                code = row["text"].strip()
                parsed = bool(row["statement"])
                candidates = []
                rhs_lines = row["rhs_text"].splitlines()
                direct_rhs = (
                    rhs_lines[0].split("--", 1)[0].strip()
                    if len(rhs_lines) == 1
                    else ""
                )
                if direct_rhs and not direct_rhs.startswith("by "):
                    for term in term_records:
                        if term.get("module") != record.get("module"):
                            continue
                        term_range = _normalize_range(term.get("range"))
                        if not term_range:
                            continue
                        term_start = term_range["start"]
                        term_end = term_range["end"]
                        if (
                            term_start["line"] != row["assignment_line"]
                            or term_end["line"] != row["assignment_line"]
                        ):
                            continue
                        term_text = str(
                            term.get("term_text") or term.get("expr_pretty") or ""
                        ).strip()
                        if not term_text:
                            source_line = source_lines[term_start["line"] - 1]
                            term_text = source_line[
                                term_start["column"]:term_end["column"]
                            ].strip()
                        if _clean_statement(term_text) != _clean_statement(direct_rhs):
                            continue
                        expected = str(term.get("expected_type_pretty") or "")
                        if (
                            not expected
                            or expected == "<none>"
                            or not _CALC_RELATION.search(expected)
                            or "?m." in expected
                        ):
                            continue
                        span = term_end["column"] - term_start["column"]
                        candidates.append((span, term))
                term_record = min(candidates, key=lambda item: item[0])[1] if candidates else None
                if term_record is None:
                    all_complete = False
                    claim_statement = row["statement"]
                    type_expr_id = f"expr:{self.project_id}:{self.decl_name}:calc:{inference_count}:{step_index}"
                else:
                    claim_statement = str(term_record["expected_type_pretty"])
                    type_expr_id = term_record.get("expected_type_expr_id")
                    if not type_expr_id:
                        all_complete = False
                        type_expr_id = (
                            f"expr:{self.project_id}:{self.decl_name}:"
                            f"calc:{inference_count}:{step_index}"
                        )

                child_id = (
                    f"inference:{self.project_id}:{self.decl_name}:"
                    f"{inference_count}:calc:{step_index}"
                )
                claim_id = (
                    f"claim:{self.project_id}:{self.decl_name}:"
                    f"calc:{inference_count}:{step_index}"
                )
                self._add_claim(
                    claim_id,
                    role="intermediate",
                    user_name=f"calc_{step_index}",
                    statement=claim_statement,
                    range_value=row["claim_range"],
                    introduced_by=child_id,
                    origin="lean_infotree" if term_record else "heuristic",
                    scope_id=scope_id,
                    type_expr_id=type_expr_id,
                )
                previous_claim_id = claim_ids[-1] if claim_ids else None
                claim_ids.append(claim_id)

                used_fvars_for_step: list[str] = []
                mentioned_fvars_for_step: set[str] = set()
                step_status = "complete" if parsed and term_record else "partial"
                partial_reason = None
                if step_status == "partial":
                    partial_reason = (
                        "calc_step_type_unavailable"
                        if parsed
                        else "calc_step_parse_failed"
                    )
                term_fvars = term_record.get("used_fvars", []) if term_record else []
                for local in term_fvars:
                    if not isinstance(local, dict):
                        continue
                    claim_for_fvar = map_local_fvar(
                        local,
                        allow_new=False,
                        inference_id=child_id,
                        scope_id=scope_id,
                        range_value=row["claim_range"],
                    )
                    if claim_for_fvar:
                        if claim_visible(claim_for_fvar, scope_id):
                            if self.graph.nodes[claim_for_fvar].get("role") == "variable":
                                mentioned_fvars_for_step.add(claim_for_fvar)
                            else:
                                used_fvars_for_step.append(claim_for_fvar)
                        else:
                            step_status = "partial"
                            partial_reason = "cross_scope_fvar"
                            all_complete = False
                    else:
                        step_status = "partial"
                        partial_reason = "unmapped_fvar"
                        all_complete = False
                step_consts_map = {
                    const["name"]: const
                    for const in self.used_consts(
                        {"used_consts": term_record.get("used_consts", []) if term_record else []},
                        known_declarations,
                    )
                }
                row_ident_refs: list[dict] = []
                for candidate_name in re.findall(
                    r"(?<![\w.])[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*",
                    str(row.get("rhs_text", "")),
                ):
                    resolved = self._resolve_const_name(candidate_name, known_declarations)
                    if not resolved:
                        continue
                    row_ident_refs.append({"ident_text": candidate_name, "resolved_const": resolved})
                    for const in self.used_consts(
                        {"used_consts": [resolved]},
                        known_declarations,
                    ):
                        step_consts_map[const["name"]] = const
                step_consts = [step_consts_map[name] for name in sorted(step_consts_map)]
                self.graph.add_node(
                    child_id,
                    kind="inference",
                    justification_type="term_construction",
                    tactic_text=code,
                    syntax_kind="Lean.calcStep",
                    range=row["range"],
                    range_origin="lean",
                    parent_inference=inference_id,
                    depth=int(self.graph.nodes[inference_id].get("depth", 1)) + 1,
                    depth_origin="heuristic",
                    ordinal=step_index,
                    ordinal_origin="heuristic",
                    scope_id=scope_id,
                    scope_origin=self.graph.nodes[inference_id].get(
                        "scope_origin", "heuristic"
                    ),
                    branch_tag=(
                        scope_id.rsplit("/", 1)[-1]
                        if scope_id != "root"
                        else None
                    ),
                    hierarchy_origin="heuristic",
                    status=step_status,
                    partial_reason=partial_reason,
                    proof_term_pretty=(
                        term_record.get("expr_pretty")
                        if term_record and not any(
                            token in str(term_record.get("expr_pretty", ""))
                            for token in ("_fvar.", "?m.", "_uniq.")
                        )
                        else None
                    ),
                    expr_id=(
                        term_record.get("expr_id")
                        if term_record
                        else f"expr:{self.project_id}:{child_id}"
                    ),
                    used_fvars=sorted(set(used_fvars_for_step)),
                    used_consts=step_consts,
                    closed_by_automation=False,
                    origin="lean_infotree" if term_record else "heuristic",
                    comment=_nearest_comment(comments, source_line_number),
                    is_trivial=False,
                    subproof_step_count=1,
                    subproof_term_size=len(str(term_record.get("expr_pretty", "")))
                    if term_record
                    else 0,
                    fan_out=1,
                    importance=0.4,
                    role="side_claim",
                )
                reference_payloads[child_id] = {
                    "tactic_text": code,
                    "ident_refs": row_ident_refs,
                }
                # Calc rows are ordered child inferences, not hierarchy children:
                # linking a containing inference back through contains would create
                # a cycle with the final logical premise chain.
                for premise in sorted(set(used_fvars_for_step)):
                    self.graph.add_edge(premise, child_id, kind="premise")
                for variable in sorted(mentioned_fvars_for_step):
                    self.graph.add_edge(variable, child_id, kind="mentions")
                self.graph.add_edge(child_id, claim_id, kind="conclusion")
                if previous_claim_id:
                    self.graph.add_edge(previous_claim_id, child_id, kind="premise")
                if child_inference_ids:
                    self.graph.add_edge(
                        child_inference_ids[-1],
                        child_id,
                        kind="next_step",
                    )
                child_inference_ids.append(child_id)
            return claim_ids, all_complete


        all_payload_by_record: dict[int, dict] = {}
        for _row_id, payload_json in tactic_rows:
            try:
                payload = json.loads(payload_json)
            except (TypeError, json.JSONDecodeError):
                continue
            record_key = payload.get("record_index", payload.get("ordinal", -1))
            all_payload_by_record[int(record_key)] = payload
        tactic_children: dict[int, list[int]] = {}
        for record_key, payload in all_payload_by_record.items():
            parent = payload.get("parent_tactic_id")
            if parent is not None:
                tactic_children.setdefault(int(parent), []).append(record_key)

        def descendant_ident_refs(record_key: int) -> list[dict]:
            collected: list[dict] = []
            stack = [record_key]
            seen_keys: set[int] = set()
            while stack:
                current = stack.pop()
                if current in seen_keys:
                    continue
                seen_keys.add(current)
                payload = all_payload_by_record.get(current)
                if payload:
                    for item in payload.get("ident_refs", []) or []:
                        if isinstance(item, dict):
                            collected.append(item)
                stack.extend(tactic_children.get(current, []))
            return collected

        selected_steps = []
        for row_id, payload_json in tactic_rows:
            payload = json.loads(payload_json)
            if payload.get("status") != "dead" and payload.get("synthetic_syntax") is not True:
                record_key = int(payload.get("record_index", payload.get("ordinal", -1)))
                own_refs = list(payload.get("ident_refs", []) or [])
                seen_ref_keys = {
                    (item.get("ident_text"), item.get("resolved_const"), item.get("resolved_fvar"), str(item.get("range")))
                    for item in own_refs if isinstance(item, dict)
                }
                for item in descendant_ident_refs(record_key):
                    key = (item.get("ident_text"), item.get("resolved_const"), item.get("resolved_fvar"), str(item.get("range")))
                    if key not in seen_ref_keys:
                        seen_ref_keys.add(key)
                        own_refs.append(item)
                payload["ident_refs"] = own_refs
                selected_steps.append((row_id, payload))
        step_ranges = [
            _normalize_range(payload.get("range"))
            for _, payload in selected_steps
        ]
        selected_by_record = {
            int(payload.get("record_index", payload.get("ordinal", -1))): index
            for index, (_, payload) in enumerate(selected_steps)
        }
        all_by_record = {}
        for _, payload_json in tactic_rows:
            payload = json.loads(payload_json)
            record_key = payload.get("record_index", payload.get("ordinal", -1))
            all_by_record[int(record_key)] = payload
        parent_indices: dict[int, int] = {}
        step_depths: dict[int, int] = {}
        hierarchy_origins: dict[int, str] = {}
        for index, (_, payload) in enumerate(selected_steps):
            parent_tactic = payload.get("parent_tactic_id")
            if parent_tactic is not None:
                candidate = int(parent_tactic)
                seen_nodes: set[int] = set()
                while candidate not in selected_by_record and candidate in all_by_record and candidate not in seen_nodes:
                    seen_nodes.add(candidate)
                    next_parent = all_by_record[candidate].get("parent_tactic_id")
                    if next_parent is None:
                        break
                    candidate = int(next_parent)
                if candidate in selected_by_record and selected_by_record[candidate] != index:
                    parent_indices[index] = selected_by_record[candidate]
                    hierarchy_origins[index] = "lean_infotree"
                    continue
        for index, range_value in enumerate(step_ranges):
            if index in parent_indices:
                continue
            if not range_value:
                step_depths[index] = 1
                hierarchy_origins.setdefault(index, "heuristic")
                continue
            start = range_value["start"]
            end = range_value["end"]
            enclosing = []
            for candidate, outer in enumerate(step_ranges):
                if candidate == index or not outer or candidate in parent_indices:
                    continue
                outer_start = outer["start"]
                outer_end = outer["end"]
                if (
                    (outer_start["line"], outer_start["column"]) <= (start["line"], start["column"])
                    and (outer_end["line"], outer_end["column"]) >= (end["line"], end["column"])
                    and (
                        (outer_start["line"], outer_start["column"])
                        < (start["line"], start["column"])
                        or (outer_end["line"], outer_end["column"])
                        > (end["line"], end["column"])
                    )
                ):
                    span = (
                        (outer_end["line"] - outer_start["line"]) * 1_000_000
                        + outer_end["column"] - outer_start["column"]
                    )
                    enclosing.append((span, candidate))
            if enclosing:
                parent_indices[index] = min(enclosing)[1]
                hierarchy_origins[index] = "heuristic"
            else:
                step_depths[index] = 1
                hierarchy_origins[index] = "heuristic"

        def resolve_depth(index: int, visiting: set[int] | None = None) -> int:
            if index in step_depths:
                return step_depths[index]
            if visiting is None:
                visiting = set()
            if index in visiting:
                raise ValueError("Tactic source ranges form a containment cycle")
            visiting.add(index)
            parent = parent_indices.get(index)
            depth = resolve_depth(parent, visiting) + 1 if parent is not None else 1
            step_depths[index] = depth
            visiting.remove(index)
            return depth

        for index in range(len(selected_steps)):
            resolve_depth(index)

        def branch_scope(line: int, column: int) -> str:
            branch_stack: list[tuple[int, str]] = []
            declaration_start_line = (
                _normalize_range(final_range)["start"]["line"]
                if _normalize_range(final_range)
                else 1
            )
            for line_number, source_line in enumerate(
                source_lines[declaration_start_line - 1:line],
                start=declaration_start_line,
            ):
                if any(comment.start_line <= line_number <= comment.end_line for comment in comments):
                    continue
                indent = len(source_line) - len(source_line.lstrip())
                if line_number == line and indent >= column:
                    continue
                match = re.match(
                    r"^\s*(?:case\s+([A-Za-z_][\w'.]*)\s*=>|\|\s*([A-Za-z_][\w'.]*)(?:\s+.*?)?\s*=>|·\s*)",
                    source_line,
                )
                if match:
                    label = match.group(1) or match.group(2)
                    while branch_stack and branch_stack[-1][0] >= indent:
                        branch_stack.pop()
                    branch_stack.append(
                        (indent, f"case:{label}" if label else f"bullet:{line_number}")
                    )
            if not branch_stack:
                return "root"
            return "root/" + "/".join(label for _, label in branch_stack)

        inference_count = 0
        previous_by_scope: dict[str, str] = {}
        ordinals_by_scope: dict[str, int] = {}
        inference_ids = {
            index: f"inference:{self.project_id}:{self.decl_name}:{index + 1}"
            for index in range(len(selected_steps))
        }
        for step_index, (_step_id, payload) in enumerate(selected_steps):
            inference_count += 1
            inference_id = f"inference:{self.project_id}:{self.decl_name}:{inference_count}"
            tactic_text = (payload.get("tactic_text") or "").strip()
            syntax_kind = payload.get("syntax_kind")
            if not syntax_kind:
                syntax_kind = "Lean.Parser.Tactic.unknown"
            justification, closed = self.classify_tactic(tactic_text, syntax_kind)
            range_value = _normalize_range(payload.get("range"))
            line = (range_value or {}).get("start", {}).get("line", 1)
            assignments = payload.get("assignments", [])
            assignment_text = "\n".join(
                str(a.get("expr_pretty")) for a in assignments
                if a.get("expr_pretty")
            )

            status = payload.get("status", "complete")
            if status not in {"complete", "partial"}:
                status = "complete"
            partial_reason = payload.get("partial_reason")
            if not tactic_text:
                status = "partial"
                partial_reason = "missing_tactic_text"
            if not syntax_kind or syntax_kind.endswith(".unknown"):
                status = "partial"
                partial_reason = partial_reason or "missing_syntax_kind"

            range_start = (range_value or {}).get("start", {})
            inferred_scope = branch_scope(
                int(range_start.get("line", 1)),
                int(range_start.get("column", 0)),
            )
            scope_id = payload.get("scope_id") or inferred_scope
            parent_index = parent_indices.get(step_index)
            parent_inference = (
                inference_ids[parent_index]
                if parent_index is not None
                else payload.get("parent_inference")
            )
            depth = step_depths.get(step_index, 1)
            sibling_key = f"{scope_id}|{parent_inference or 'root'}"
            ordinals_by_scope[sibling_key] = ordinals_by_scope.get(sibling_key, 0) + 1
            sibling_ordinal = ordinals_by_scope[sibling_key]
            before_fvars: set[str] = set()
            new_claim_ids: list[str] = []
            for goal in payload.get("goals_before", []) or []:
                for local in goal.get("locals", []) or []:
                    local_id = str(local.get("fvar_id", ""))
                    if local_id:
                        before_fvars.add(local_id)
                    map_local_fvar(
                        local,
                        allow_new=scope_id != "root",
                        inference_id=inference_id,
                        scope_id=scope_id,
                        range_value=range_value,
                        claim_role="assumption",
                    )

            is_pattern_tactic = (
                justification in {"intro", "case_split", "induction"}
                or bool(re.match(r"^(?:obtain|rintro|rcases|cases|intro|intros)\b", tactic_text))
            )
            for goal in payload.get("goals_after", []) or []:
                for local in goal.get("locals", []) or []:
                    local_id = str(local.get("fvar_id", ""))
                    if local_id and local_id not in before_fvars and local_id not in fvar_claim_ids:
                        claim_id = map_local_fvar(
                            local,
                            allow_new=True,
                            inference_id=inference_id,
                            scope_id=scope_id,
                            range_value=range_value,
                            claim_role="assumption" if is_pattern_tactic else "intermediate",
                        )
                        if claim_id:
                            new_claim_ids.append(claim_id)
                            if is_pattern_tactic:
                                self.graph.nodes[claim_id]["pattern_variable"] = True
                                self.graph.nodes[claim_id]["pattern_of"] = inference_id
                    else:
                        map_local_fvar(
                            local,
                            allow_new=False,
                            inference_id=inference_id,
                            scope_id=scope_id,
                            range_value=range_value,
                        )

            # Accept older raw fixtures while all newly exported facts use FVarId objects.
            if not new_claim_ids:
                for index, local in enumerate(payload.get("introduced_claims", []) or []):
                    name = str(local.get("user_name", ""))
                    claim_id = (
                        f"claim:{self.project_id}:{self.decl_name}:intermediate:"
                        f"{inference_count}:{index}"
                    )
                    self._add_claim(
                        claim_id,
                        role="intermediate",
                        user_name=name or f"h_anon_{index + 1}",
                        statement=str(local.get("type_pretty", "")),
                        range_value=local.get("range") or range_value,
                        introduced_by=inference_id,
                        origin="lean_infotree",
                        scope_id=local.get("scope_id", scope_id),
                        inaccessible_name=not bool(name),
                        type_expr_id=local.get("type_expr_id"),
                    )
                    new_claim_ids.append(claim_id)
                    if name:
                        claim_names[name] = claim_id

            used_fvars: list[str] = []
            mentioned_vars: list[str] = []
            unmapped = False
            raw_used_fvars = payload.get("used_fvars", []) or []
            if not raw_used_fvars:
                raw_used_fvars = [
                    fvar
                    for assignment in assignments
                    for fvar in assignment.get("used_fvars", []) or []
                ]
            for raw_fvar in raw_used_fvars:
                if isinstance(raw_fvar, dict):
                    fvar_id = str(raw_fvar.get("fvar_id", ""))
                    user_name = str(raw_fvar.get("user_name", ""))
                    claim_id = fvar_claim_ids.get(fvar_id) or claim_names.get(user_name)
                    is_premise_fvar = bool(
                        raw_fvar.get("is_prop", True) or raw_fvar.get("is_let", False)
                    )
                    if claim_id and claim_id in new_claim_ids:
                        continue
                    if claim_id and claim_visible(claim_id, scope_id):
                        claim_role = str(self.graph.nodes[claim_id].get("role", ""))
                        if is_premise_fvar and claim_role not in {"variable"}:
                            used_fvars.append(claim_id)
                        else:
                            mentioned_vars.append(claim_id)
                    elif claim_id:
                        unmapped = True
                    elif fvar_id:
                        unmapped = True
                else:
                    name = str(raw_fvar).removeprefix("_fvar.")
                    claim_id = claim_names.get(name)
                    if claim_id and claim_id in new_claim_ids:
                        continue
                    if claim_id and claim_visible(claim_id, scope_id):
                        claim_role = str(self.graph.nodes[claim_id].get("role", ""))
                        if claim_role == "variable":
                            mentioned_vars.append(claim_id)
                        else:
                            used_fvars.append(claim_id)
                    elif claim_id:
                        unmapped = True
                    elif name:
                        unmapped = True

            if unmapped:
                status = "partial"
                partial_reason = "unmapped_fvar"
            if status == "partial" and not partial_reason:
                partial_reason = "incomplete_assignment"
            if justification == "other" and not partial_reason:
                partial_reason = "unclassified_tactic"

            used_consts = self.used_consts(payload, known_declarations)
            rewrites, rewrite_consts = self._rewrite_data(
                tactic_text,
                justification,
                known_declarations,
                payload.get("ident_refs"),
            )
            consts_by_name = {const["name"]: const for const in used_consts}
            consts_by_name.update(
                {const["name"]: const for const in rewrite_consts}
            )
            for ident_ref in payload.get("ident_refs", []) or []:
                if not isinstance(ident_ref, dict):
                    continue
                resolved = ident_ref.get("resolved_const")
                if not resolved:
                    continue
                if str(resolved) in consts_by_name:
                    continue
                for const in self.used_consts(
                    {"used_consts": [resolved]},
                    known_declarations,
                ):
                    consts_by_name[const["name"]] = const
            used_consts = [
                consts_by_name[name] for name in sorted(consts_by_name)
            ]
            safe_proof_term = assignment_text
            if any(token in safe_proof_term for token in ("_fvar.", "?m.", "_uniq.")):
                safe_proof_term = ""
            if len(safe_proof_term) > 1000:
                safe_proof_term = safe_proof_term[:997] + "..."
            direct_expr_ids = [
                assignment.get("expr_id")
                for assignment in assignments
                if assignment.get("kind") == "direct" and assignment.get("expr_id")
            ]

            self.graph.add_node(
                inference_id,
                kind="inference",
                justification_type=justification,
                tactic_text=tactic_text,
                syntax_kind=syntax_kind,
                range=range_value,
                range_origin="lean" if range_value else "none",
                used_consts=used_consts,
                used_fvars=sorted(set(used_fvars)),
                mentions=sorted(set(mentioned_vars)),
                closed_by_automation=justification.startswith("automation:"),
                status=status,
                partial_reason=partial_reason,
                parent_tactic_id=payload.get("parent_tactic_id"),
                record_index=payload.get("record_index", payload.get("ordinal")),
                proof_term_pretty=safe_proof_term or None,
                expr_id=direct_expr_ids[0] if direct_expr_ids else f"expr:{self.project_id}:{inference_id}",
                origin="lean_infotree",
                comment=_nearest_comment(comments, line),
                is_trivial=bool(
                    tactic_text in {"trivial", "rfl", "assumption"} or
                    re.match(r"^exact\s+[A-Za-z_][A-Za-z0-9_]*$", tactic_text)
                ),
                is_trivial_origin="heuristic",
                rewrites=rewrites,
                subproof_step_count=1,
                subproof_term_size=len(assignment_text),
                fan_out=0,
                depth=depth,
                depth_origin=(
                    "lean_infotree" if hierarchy_origins.get(step_index) == "lean_infotree" else "heuristic"
                ),
                ordinal=sibling_ordinal,
                ordinal_origin="heuristic",
                scope_id=scope_id,
                scope_origin=(
                    "lean_infotree" if payload.get("scope_id") is not None else "heuristic"
                ),
                branch_tag=(
                    scope_id.rsplit("/", 1)[-1]
                    if scope_id != "root"
                    else None
                ),
                parent_inference=parent_inference,
                hierarchy_origin=hierarchy_origins.get(step_index, "heuristic"),
                role="main_line",
                importance=0.5,
            )
            reference_payloads[inference_id] = payload

            if justification == "calc":
                calc_claims, calc_complete = add_calc_substeps(
                    inference_id,
                    payload,
                    inference_count=inference_count,
                    scope_id=scope_id,
                    range_value=range_value,
                )
                if calc_claims:
                    used_fvars = []
                    used_consts = []
                    self.graph.nodes[inference_id]["used_fvars"] = []
                    self.graph.nodes[inference_id]["used_consts"] = []
                    self.graph.nodes[inference_id]["proof_term_pretty"] = None
                    self.graph.add_edge(calc_claims[-1], inference_id, kind="premise")
                    if not calc_complete:
                        self.graph.nodes[inference_id]["status"] = "partial"
                        self.graph.nodes[inference_id]["partial_reason"] = "incomplete_calc_step"
                else:
                    self.graph.nodes[inference_id]["status"] = "partial"
                    self.graph.nodes[inference_id]["partial_reason"] = "calc_steps_unavailable"

            if used_fvars:
                for claim_id in set(used_fvars):
                    if claim_id != decl_id:
                        self.graph.add_edge(claim_id, inference_id, kind="premise")
            if mentioned_vars:
                for claim_id in set(mentioned_vars):
                    if claim_id != decl_id and not self.graph.has_edge(claim_id, inference_id):
                        self.graph.add_edge(claim_id, inference_id, kind="mentions")
            for claim_id in sorted(set(new_claim_ids)):
                self.graph.add_edge(inference_id, claim_id, kind="conclusion")
            subgoal_claim_id: str | None = None
            if not new_claim_ids and payload.get("goals_after"):
                goal_after = payload["goals_after"][0]
                target_statement = _clean_statement(str(goal_after.get("target_pretty", "")))
                if target_statement:
                    subgoal_claim_id = (
                        f"claim:{self.project_id}:{self.decl_name}:subgoal:{inference_count}"
                    )
                    self._add_claim(
                        subgoal_claim_id,
                        role="subgoal",
                        user_name="",
                        statement=target_statement,
                        range_value=range_value,
                        introduced_by=inference_id,
                        origin="lean_infotree",
                        scope_id=scope_id,
                        type_expr_id=goal_after.get("target_expr_id"),
                    )
                    self.graph.nodes[subgoal_claim_id]["goal_after_of"] = inference_id
                    self.graph.add_edge(inference_id, subgoal_claim_id, kind="conclusion")
            if payload.get("goals_after") == [] and not new_claim_ids:
                self.graph.add_edge(inference_id, decl_id, kind="conclusion")

            if parent_inference and self.graph.has_node(parent_inference):
                self.graph.add_edge(parent_inference, inference_id, kind="contains")
            previous_inference = previous_by_scope.get(sibling_key)
            if previous_inference:
                self.graph.add_edge(previous_inference, inference_id, kind="next_step")
            previous_by_scope[sibling_key] = inference_id

        step_index_by_inference = {
            inference_ids[index]: index for index in range(len(selected_steps))
        }
        for node_id, node_data in list(self.graph.nodes(data=True)):
            if node_data.get("kind") != "claim" or node_data.get("role") != "subgoal":
                continue
            parent_inference = node_data.get("goal_after_of")
            parent_index = step_index_by_inference.get(parent_inference)
            if parent_index is None:
                continue
            parent_scope = str(node_data.get("scope_id", "root"))
            has_consumer = any(
                edge.get("kind") == "premise"
                for _source, _target, edge in self.graph.out_edges(node_id, data=True)
            )
            if has_consumer:
                continue
            candidate = None
            for index in range(parent_index + 1, len(selected_steps)):
                candidate_id = inference_ids[index]
                candidate_data = self.graph.nodes[candidate_id]
                candidate_scope = str(candidate_data.get("scope_id", "root"))
                if candidate_scope == parent_scope or candidate_scope.startswith(parent_scope + "/"):
                    candidate = candidate_id
                    break
            if candidate is not None:
                self.graph.add_edge(node_id, candidate, kind="premise")
            else:
                self.graph.remove_node(node_id)

        # Ensure every non-technical inference has a conclusion (goal chain).
        final_closer = None
        for source, target, edge in self.graph.edges(data=True):
            if edge.get("kind") == "conclusion" and target == decl_id:
                final_closer = source
                break
        for inference_id, inference_data in list(self.graph.nodes(data=True)):
            if inference_data.get("kind") != "inference":
                continue
            justification = str(inference_data.get("justification_type", ""))
            tactic_text_local = str(inference_data.get("tactic_text", "")).strip()
            if justification in {"context_setup", "wrapper"} or tactic_text_local.split(None, 1)[0] in {"first", "try", "focus", "case"}:
                continue
            has_conclusion = any(
                edge.get("kind") == "conclusion"
                for _source, _target, edge in self.graph.out_edges(inference_id, data=True)
            )
            if has_conclusion:
                continue
            statement = ""
            for _row_id, payload_json in tactic_rows:
                try:
                    p = json.loads(payload_json)
                except (TypeError, json.JSONDecodeError):
                    continue
                if int(p.get("record_index", p.get("ordinal", -1))) == int(
                    inference_data.get("record_index", -1)
                ):
                    goals_before = p.get("goals_before") or []
                    if goals_before:
                        statement = _clean_statement(str(goals_before[0].get("target_pretty", "")))
                    break
            if not statement:
                statement = final_statement
            if not statement:
                continue
            claim_id = f"claim:{self.project_id}:{self.decl_name}:subgoal:{inference_id.rsplit(':', 1)[-1]}:extra"
            if not self.graph.has_node(claim_id):
                self._add_claim(
                    claim_id,
                    role="subgoal",
                    user_name="",
                    statement=statement,
                    range_value=inference_data.get("range"),
                    introduced_by=inference_id,
                    origin="lean_infotree",
                    scope_id=str(inference_data.get("scope_id", "root")),
                    type_expr_id=None,
                )
                self.graph.nodes[claim_id]["goal_after_of"] = inference_id
                self.graph.add_edge(inference_id, claim_id, kind="conclusion")
            if final_closer and final_closer != inference_id:
                self.graph.add_edge(claim_id, final_closer, kind="premise")

        self._normalize_inference_graph(known_declarations, reference_payloads)

        contains_pre = nx.DiGraph()
        contains_pre.add_nodes_from(
            node for node, data in self.graph.nodes(data=True)
            if data.get("kind") == "inference"
        )
        contains_pre.add_edges_from(
            (source, target)
            for source, target, edge in self.graph.edges(data=True)
            if edge.get("kind") == "contains"
        )
        final_closer_ids = [
            source
            for source, target, edge in self.graph.edges(data=True)
            if edge.get("kind") == "conclusion" and target == decl_id
        ]
        final_closer_after = final_closer_ids[0] if final_closer_ids else None
        for inference_id, inference_data in list(self.graph.nodes(data=True)):
            if inference_data.get("kind") != "inference":
                continue
            justification = str(inference_data.get("justification_type", ""))
            tactic_text_local = str(inference_data.get("tactic_text", "")).strip()
            if justification in {"context_setup", "wrapper"} or tactic_text_local.split(None, 1)[0] in {"first", "try", "focus", "case"}:
                inference_data["relevance_override"] = "technical"
                continue
            has_conclusion = any(
                edge.get("kind") == "conclusion"
                for _source, _target, edge in self.graph.out_edges(inference_id, data=True)
            )
            if has_conclusion:
                continue
            if final_closer_after and final_closer_after != inference_id and nx.has_path(
                contains_pre, inference_id, final_closer_after
            ):
                inference_data["relevance_override"] = "technical"
                continue
            statement = str(final_statement or "")
            if not statement:
                continue
            claim_id = f"claim:{self.project_id}:{self.decl_name}:subgoal:{inference_id.rsplit(':', 1)[-1]}:extra"
            if not self.graph.has_node(claim_id):
                self._add_claim(
                    claim_id,
                    role="subgoal",
                    user_name="",
                    statement=statement,
                    range_value=inference_data.get("range"),
                    introduced_by=inference_id,
                    origin="lean_infotree",
                    scope_id=str(inference_data.get("scope_id", "root")),
                    type_expr_id=None,
                )
                self.graph.add_edge(inference_id, claim_id, kind="conclusion")
            if final_closer_after and final_closer_after != inference_id:
                self.graph.add_edge(claim_id, final_closer_after, kind="premise")

        logical_graph = nx.DiGraph()
        logical_graph.add_nodes_from(
            node for node, data in self.graph.nodes(data=True)
            if data.get("kind") in {"claim", "inference"}
        )
        logical_graph.add_edges_from(
            (source, target)
            for source, target, edge in self.graph.edges(data=True)
            if edge.get("kind") in {"premise", "conclusion"}
            and source in logical_graph
            and target in logical_graph
        )
        critical_nodes = (
            nx.ancestors(logical_graph, decl_id) | {decl_id}
            if decl_id in logical_graph
            else set()
        )
        contains_graph = nx.DiGraph()
        contains_graph.add_nodes_from(
            node for node, data in self.graph.nodes(data=True)
            if data.get("kind") == "inference"
        )
        contains_graph.add_edges_from(
            (source, target)
            for source, target, edge in self.graph.edges(data=True)
            if edge.get("kind") == "contains"
        )

        for claim_id, data in list(self.graph.nodes(data=True)):
            if data.get("kind") != "claim":
                continue
            fan_out = len({
                target
                for _source, target, edge in self.graph.out_edges(claim_id, data=True)
                if edge.get("kind") == "premise"
            })
            data["fan_out"] = fan_out
            role = (
                "technical"
                if data.get("role") in {"variable", "assumption"}
                else "case_branch"
                if data.get("scope_id") != "root"
                else "main_line"
                if claim_id in critical_nodes
                else "side_claim"
            )
            data["proof_role"] = role
            data["role_origin"] = "heuristic"
            data["importance"] = min(
                1.0,
                (0.45 if claim_id in critical_nodes else 0.0)
                + 0.25 * min(fan_out / 3, 1)
                + 0.2 * (1 if role == "main_line" else 0)
                + 0.1 / (1 + int(data.get("depth", 0))),
            )
            data["importance_origin"] = "heuristic"

        final_goal_importance = float(self.graph.nodes[decl_id].get("importance", 0.0))
        for claim_id, data in self.graph.nodes(data=True):
            if data.get("kind") == "claim" and data.get("role") in {"variable", "assumption"}:
                data["importance"] = min(
                    float(data.get("importance", 0.0)),
                    max(0.0, final_goal_importance - 0.01),
                )

        for inference_id, data in list(self.graph.nodes(data=True)):
            if data.get("kind") != "inference":
                continue
            fan_out = len({
                target
                for _source, target, edge in self.graph.out_edges(inference_id, data=True)
                if edge.get("kind") == "conclusion"
                and self.graph.nodes[target].get("kind") == "claim"
            })
            data["fan_out"] = fan_out
            subproof_size = len(nx.descendants(contains_graph, inference_id))
            if data.get("is_trivial") and data.get("justification_type") == "wrapper":
                role = "wrapper"
                importance = 0.01
                data["main_line"] = False
            else:
                role = (
                    "case_branch"
                    if data.get("scope_id") != "root"
                    else "main_line"
                    if inference_id in critical_nodes
                    else "side_claim"
                )
                importance = min(
                    1.0,
                    (0.45 if inference_id in critical_nodes else 0.0)
                    + 0.25 * min(fan_out / 3, 1)
                    + 0.2 * min((subproof_size + 1) / 5, 1)
                    + 0.1 / (1 + int(data.get("depth", 1))),
                )
            data["role"] = role
            data["role_origin"] = "heuristic"
            data["importance"] = importance
            data["main_line"] = role == "main_line"
            data["importance_origin"] = "heuristic"
            data["subproof_step_count"] = subproof_size
            data["is_trivial_origin"] = "heuristic"
            justification_type = str(data.get("justification_type", ""))
            tactic_text = str(data.get("tactic_text", "")).strip()
            if data.get("relevance_override") == "technical":
                relevance = "technical"
            elif justification_type in {"context_setup", "wrapper"}:
                relevance = "technical"
            elif justification_type == "automation:simp" and tactic_text.startswith("simp only"):
                relevance = "technical"
            elif justification_type == "intro" and tactic_text in {"intro", "intro _", "intros"}:
                relevance = "technical"
            elif justification_type.startswith("automation:"):
                relevance = "supporting"
            else:
                relevance = "essential"
            data["relevance"] = relevance
            data["relevance_origin"] = "heuristic"
            if relevance == "technical":
                collapsed_into = data.get("parent_inference")
                if not collapsed_into:
                    siblings = [
                        node for node in contains_graph.nodes
                        if node != inference_id
                        and self.graph.nodes[node].get("scope_id") == data.get("scope_id")
                    ]
                    collapsed_into = siblings[0] if siblings else decl_id
                data["collapsed_into"] = collapsed_into
            if relevance == "technical":
                data["importance"] = min(importance, 0.05)
            elif relevance == "supporting":
                data["importance"] = min(importance, 0.35)

    def write(
        self, directory: Path, *, full_targets: set[str] | None = None,
        narrative_targets: set[str] | None = None,
    ) -> tuple[Path, Path]:
        directory.mkdir(parents=True, exist_ok=True)
        base = self.decl_name.replace(".", "_")
        json_path = directory / f"{base}.json"
        full_path = directory / f"{base}.full.json"
        graphml_path = directory / f"{base}.graphml"
        nodes = [
            {"id": node, **dict(attrs)}
            for node, attrs in self.graph.nodes(data=True)
            if attrs.get("kind") in {"claim", "inference"}
        ]
        all_edges = [
            {"source": source, "target": target, **dict(attrs)}
            for source, target, attrs in self.graph.edges(data=True)
        ]
        if full_targets is not None:
            missing: dict[str, set[str]] = {}
            resolved_edges = []
            for edge in all_edges:
                target = edge["target"]
                if edge.get("kind") == "refs" and target not in full_targets:
                    missing.setdefault(edge["source"], set()).add(target.split(":", 2)[-1])
                else:
                    resolved_edges.append(edge)
            for node in nodes:
                names = missing.get(node["id"])
                if not names:
                    continue
                node["unresolved_refs"] = sorted(names)
                node["status"] = "partial"
                node["partial_reason"] = node.get("partial_reason") or "unresolved_reference"
                node["used_consts"] = [
                    const for const in node.get("used_consts", []) if const.get("name") not in names
                ]
            all_edges = resolved_edges
        narrative_edges = []
        for edge in all_edges:
            kind = edge.get("kind")
            if kind == "mentions":
                continue
            if kind == "refs":
                target = str(edge.get("target", ""))
                provenance = edge.get("provenance")
                is_project_target = target.startswith(f"decl:{self.project_id}:")
                if narrative_targets is not None and target not in narrative_targets:
                    continue
                if provenance == "automation_default":
                    continue
                if provenance != "authored" and not is_project_target:
                    continue
            narrative_edges.append(edge)

        def payload(profile: str, edges: list[dict]) -> dict:
            return {
                "directed": True,
                "project_id": self.project_id,
                "decl_name": self.decl_name,
                "schema_version": 3,
                "profile": profile,
                "edge_convention": self.graph.graph["edge_convention"],
                "reference_filter": REFERENCE_FILTER,
                "nodes": nodes,
                "edges": edges,
            }

        json_path.write_text(
            json.dumps(payload("narrative", narrative_edges), ensure_ascii=False, indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
        )
        full_path.write_text(
            json.dumps(payload("full", all_edges), ensure_ascii=False, indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
        )
        graphml_graph = nx.DiGraph()
        graphml_graph.graph.update(
            {
                key: json.dumps(value) if isinstance(value, (dict, list)) else value
                for key, value in self.graph.graph.items()
            }
        )
        included_nodes = {node["id"] for node in nodes}
        for node in nodes:
            attrs = {key: value for key, value in node.items() if key != "id"}
            graphml_graph.add_node(
                node["id"],
                **{
                    key: json.dumps(value) if isinstance(value, (dict, list)) else ("" if value is None else value)
                    for key, value in attrs.items()
                },
            )
        for edge in narrative_edges:
            if edge["source"] in included_nodes and edge["target"] in included_nodes:
                graphml_graph.add_edge(
                    edge["source"],
                    edge["target"],
                    **{
                        key: json.dumps(value) if isinstance(value, (dict, list)) else ("" if value is None else value)
                        for key, value in edge.items()
                        if key not in {"source", "target"}
                    },
                )
        nx.write_graphml(graphml_graph, graphml_path)
        return json_path, graphml_path
