import json

from app.services.narrative_generator import NarrativeGeneratorAdapter


def test_normalization_copies_only_graph_inputs_and_preserves_source(tmp_path):
    run_dir = tmp_path / "lean-run"
    graphs = run_dir / "graphs"
    proofs = graphs / "proofs"
    proofs.mkdir(parents=True)
    full_dag = {
        "schema_version": 3,
        "profile": "full",
        "project_id": "project-test",
        "nodes": [],
        "edges": [],
    }
    narrative_dag = {
        "schema_version": 3,
        "profile": "narrative",
        "project_id": "project-test",
        "nodes": [{"id": "decl:main"}],
        "edges": [],
    }
    (graphs / "declaration_dag.full.json").write_text(
        json.dumps(full_dag), encoding="utf-8"
    )
    (graphs / "declaration_dag.narrative.json").write_text(
        json.dumps(narrative_dag), encoding="utf-8"
    )
    (proofs / "Main_theorem.json").write_text('{"nodes":[]}', encoding="utf-8")
    (proofs / "Main_theorem.full.json").write_text('{"nodes":["full"]}', encoding="utf-8")
    (run_dir / "facts.sqlite").write_bytes(b"large raw data placeholder")

    normalized = NarrativeGeneratorAdapter()._normalize_for_narrator(
        run_dir, tmp_path / "narrative"
    )

    adapted_dag = json.loads(
        (normalized / "graphs" / "declaration_dag.full.json").read_text(encoding="utf-8")
    )
    assert adapted_dag["schema_version"] == 3
    assert adapted_dag["profile"] == "narrative"
    assert adapted_dag["nodes"] == [{"id": "decl:main"}]
    assert (normalized / "graphs" / "proofs" / "Main_theorem.json").is_file()
    assert not (normalized / "graphs" / "proofs" / "Main_theorem.full.json").exists()
    assert not (normalized / "facts.sqlite").exists()
    assert json.loads((graphs / "declaration_dag.full.json").read_text())["profile"] == "full"
