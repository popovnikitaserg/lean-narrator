from __future__ import annotations

import json
from pathlib import Path

from jsonschema import Draft202012Validator

from lean2graph.graphs.declaration import DeclarationDAG
from lean2graph.graphs.proof_claim import ProofClaimGraph
from lean2graph.graphs.reference_filter import REFERENCE_FILTER, is_infrastructure_reference


FIXTURE = (
    Path(__file__).parents[2]
    / "proof_narrator"
    / "tests"
    / "fixtures"
    / "lean2graph_real"
    / "project-683cb2be9fa7ff9d"
)


def _read_graph(path: Path) -> dict:
    return json.loads(path.read_text(encoding="utf-8"))


def _as_attributes(item: dict, excluded: set[str]) -> dict:
    return {key: value for key, value in item.items() if key not in excluded}


def test_proof_refs_use_the_matching_dag_profile(tmp_path: Path) -> None:
    proof = ProofClaimGraph("project-test", "example")
    proof.graph.add_node("step", kind="inference", status="complete", used_consts=[
        {"name": "FullOnly"}, {"name": "Missing"}, {"name": "Shared"},
    ])
    for name in ("FullOnly", "Missing", "Shared"):
        proof.graph.add_edge("step", f"decl:external:{name}", kind="refs", provenance="authored")

    narrative_path, _ = proof.write(
        tmp_path,
        full_targets={"decl:external:FullOnly", "decl:external:Shared"},
        narrative_targets={"decl:external:Shared"},
    )
    full = _read_graph(tmp_path / "example.full.json")
    narrative = _read_graph(narrative_path)
    assert {edge["target"] for edge in full["edges"]} == {
        "decl:external:FullOnly", "decl:external:Shared",
    }
    assert [edge["target"] for edge in narrative["edges"]] == ["decl:external:Shared"]
    assert full["nodes"][0]["unresolved_refs"] == ["Missing"]
    assert full["nodes"][0]["status"] == "partial"


def test_requested_real_graphs_satisfy_export_invariants(tmp_path: Path) -> None:
    proof_data = _read_graph(
        FIXTURE
        / "graphs"
        / "proofs"
        / "OAI_ErdosDistinctDistances_eval_physicalSeparator_ne.json"
    )
    dag_data = _read_graph(FIXTURE / "graphs" / "declaration_dag.full.json")

    declaration_dag = DeclarationDAG(dag_data["project_id"])
    declaration_dag.graph.add_nodes_from(
        (
            node["id"],
            _as_attributes(node, {"id"}),
        )
        for node in dag_data["nodes"]
    )
    for edge in dag_data["edges"]:
        declaration_dag.graph.add_edge(
            edge["source"],
            edge["target"],
            key=edge.get("key"),
            **_as_attributes(edge, {"source", "target", "key"}),
        )
    declaration_dag.normalize_graph()

    known_declarations = {
        data["name"]: {
            "kind": data.get("kind", "unknown"),
            "target_role": data.get("target_role"),
            "module": data.get("module"),
            "project": data.get("project", False),
            "statement_pretty": data.get("statement_pretty", ""),
            "docstring": data.get("docstring"),
        }
        for _node, data in declaration_dag.graph.nodes(data=True)
        if data.get("name")
    }
    proof_graph = ProofClaimGraph(proof_data["project_id"], proof_data["decl_name"])
    proof_graph.graph.add_nodes_from(
        (
            node["id"],
            _as_attributes(node, {"id"}),
        )
        for node in proof_data["nodes"]
    )
    proof_graph.graph.add_edges_from(
        (
            edge["source"],
            edge["target"],
            _as_attributes(edge, {"source", "target"}),
        )
        for edge in proof_data["edges"]
    )
    proof_graph._normalize_inference_graph(known_declarations, {})

    proof_nodes = proof_graph.graph.nodes
    inferences = {
        node: data
        for node, data in proof_graph.graph.nodes(data=True)
        if data.get("kind") == "inference"
    }
    wrapper_id = next(
        node for node, data in inferences.items()
        if data.get("syntax_kind", "").endswith(".classical")
    )
    rw_id = next(
        node for node, data in inferences.items()
        if data.get("tactic_text", "").startswith("rw ")
    )
    apply_id = next(
        node for node, data in inferences.items()
        if data.get("tactic_text", "").startswith("apply ")
    )
    simp_id = next(
        node for node, data in inferences.items()
        if data.get("tactic_text", "").startswith("simp ")
    )
    edges = list(proof_graph.graph.edges(data=True))
    edge_pairs = {
        (source, target, attrs.get("kind"))
        for source, target, attrs in edges
    }

    assert (wrapper_id, simp_id, "contains") in edge_pairs
    assert inferences[simp_id]["parent_inference"] == wrapper_id
    assert inferences[simp_id]["depth"] == inferences[wrapper_id]["depth"] + 1
    assert (wrapper_id, simp_id, "next_step") not in edge_pairs
    assert {(rw_id, apply_id, "next_step"), (apply_id, simp_id, "next_step")} <= edge_pairs
    for source, target, kind in edge_pairs:
        if kind == "next_step":
            assert inferences[source]["parent_inference"] == inferences[target]["parent_inference"]
            assert inferences[source]["scope_id"] == inferences[target]["scope_id"]

    final_goal = next(
        node for node, data in proof_nodes(data=True)
        if data.get("kind") == "claim" and data.get("role") == "final_goal"
    )
    final_conclusions = [
        source
        for source, target, data in edges
        if target == final_goal and data.get("kind") == "conclusion"
    ]
    assert final_conclusions == [simp_id]
    assert inferences[wrapper_id]["justification_type"] == "wrapper"
    assert inferences[wrapper_id]["is_trivial"] is True
    assert inferences[wrapper_id]["main_line"] is False
    assert inferences[wrapper_id]["importance"] <= 0.01
    assert inferences[wrapper_id]["subproof_step_count"] == 3

    children = {
        target
        for source, target, kind in edge_pairs
        if source == wrapper_id and kind == "contains"
    }
    child_const_names = {
        const["name"]
        for child in children
        for const in inferences[child].get("used_consts", [])
    }
    assert {
        const["name"] for const in inferences[wrapper_id]["used_consts"]
    } == child_const_names
    child_fvars = {
        fvar
        for child in children
        for fvar in inferences[child].get("used_fvars", [])
    }
    assert set(inferences[wrapper_id]["used_fvars"]) == child_fvars

    claim_names = {
        node: data.get("user_name")
        for node, data in proof_nodes(data=True)
        if data.get("kind") == "claim"
    }
    for inference_id, inference in inferences.items():
        premise_claims = {
            source
            for source, target, data in edges
            if target == inference_id
            and data.get("kind") == "premise"
            and proof_nodes[source].get("kind") == "claim"
        }
        assert premise_claims == set(inference.get("used_fvars", []))
    apply_fvar_names = {
        claim_names[claim]
        for claim in inferences[apply_id]["used_fvars"]
        if claim in claim_names
    }
    assert {"hp", "hq", "hpq"} <= apply_fvar_names

    rewrite_kinds = {
        rewrite["lemma"]: rewrite["kind"]
        for rewrite in inferences[rw_id]["rewrites"]
    }
    assert rewrite_kinds["physicalSeparator"] == "unfold"
    assert rewrite_kinds["map_prod"] == "lemma"
    rw_consts = {const["name"] for const in inferences[rw_id]["used_consts"]}
    rw_refs = {
        proof_nodes[target].get("name")
        for source, target, data in edges
        if source == rw_id and data.get("kind") == "refs"
    }
    assert any(name.endswith(".physicalSeparator") for name in rw_consts | rw_refs)
    assert any(
        name == "map_prod" or name.endswith(".map_prod")
        for name in rw_consts | rw_refs
    )

    goal_importance = proof_nodes[final_goal]["importance"]
    assert all(
        data["importance"] < goal_importance
        for _node, data in proof_nodes(data=True)
        if data.get("kind") == "claim"
        and data.get("role") in {"variable", "assumption"}
    )

    dag = declaration_dag.graph
    dag_edges = list(dag.edges(data=True, keys=True))
    dag_edge_triples = [
        (source, target, data.get("type"))
        for source, target, _key, data in dag_edges
    ]
    dag_keys = [key for _source, _target, key, _data in dag_edges]
    assert len(dag_edge_triples) == len(set(dag_edge_triples))
    assert len(dag_keys) == len(set(dag_keys))
    for source, target, key, data in dag_edges:
        assert json.loads(key) == [source, target, data["type"], data["usage_kind"]]
        assert isinstance(data["usage_kind"], list)
    assert all(
        not (
            data.get("project")
            and data.get("name", "").rsplit(".", 1)[-1].startswith("_simp_")
            and data.get("range") is None
        )
        for _node, data in dag.nodes(data=True)
    )
    assert all(
        "pretty" not in data and "type_pretty" not in data
        for _node, data in dag.nodes(data=True)
    )
    assert all(
        not isinstance(data.get("docstring"), str) or data["docstring"].strip()
        for _node, data in dag.nodes(data=True)
    )

    target_decl_id = f"decl:{dag_data['project_id']}:{proof_data['decl_name']}"
    dag_node_by_id = dag.nodes
    declaration_dependencies = {
        dag_node_by_id[target].get("name")
        for source, target, _key, data in dag_edges
        if source == target_decl_id
        and data.get("type") in {"type_uses", "proof_uses", "body_uses"}
        and not is_infrastructure_reference(
            dag_node_by_id[target].get("name", ""),
            dag_node_by_id[target].get("target_role"),
        )
    }
    proof_references = {
        proof_nodes[target].get("name")
        for source, target, data in edges
        if data.get("kind") == "refs"
        and not is_infrastructure_reference(
            proof_nodes[target].get("name", ""),
            proof_nodes[target].get("target_role"),
        )
    }
    assert proof_references == declaration_dependencies
    assert proof_graph.graph.graph["reference_filter"] == REFERENCE_FILTER
    assert dag.graph["reference_filter"] == REFERENCE_FILTER

    proof_json, _ = proof_graph.write(tmp_path / "proofs")
    dag_json, _ = declaration_dag.write(tmp_path / "declaration-dag")
    proof_schema = json.loads(
        (Path(__file__).parents[1] / "docs" / "schemas" / "proof_claim.v3.json")
        .read_text(encoding="utf-8")
    )
    dag_schema = json.loads(
        (Path(__file__).parents[1] / "docs" / "schemas" / "declaration_dag.v3.json")
        .read_text(encoding="utf-8")
    )
    Draft202012Validator(proof_schema).validate(_read_graph(proof_json))
    Draft202012Validator(dag_schema).validate(_read_graph(dag_json))
