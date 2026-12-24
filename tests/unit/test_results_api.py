from __future__ import annotations

import json

from app.api.routes.results import get_graph, get_result


def test_graph_endpoint_serves_requested_reader_profile(monkeypatch, tmp_path):
    graph_dir = tmp_path / "graph"
    graph_dir.mkdir()
    full_graph = {"profile": "full", "schema_version": 3}
    narrative_graph = {"profile": "narrative", "schema_version": 3}
    (graph_dir / "declaration_dag.full.json").write_text(
        json.dumps(full_graph), encoding="utf-8"
    )
    (graph_dir / "declaration_dag.narrative.json").write_text(
        json.dumps(narrative_graph), encoding="utf-8"
    )
    monkeypatch.setattr("app.api.routes.results.result_dir", lambda _analysis_id: tmp_path)

    assert get_graph("analysis-id") == full_graph
    assert get_graph("analysis-id", profile="narrative") == narrative_graph


def test_result_endpoint_includes_lean_validation_report(monkeypatch, tmp_path):
    (tmp_path / "metadata.json").write_text("{}", encoding="utf-8")
    (tmp_path / "report.json").write_text(
        json.dumps({"trace": {}, "lean_validation": {"schema_version": 3}}),
        encoding="utf-8",
    )
    (tmp_path / "narrative").mkdir()
    monkeypatch.setattr("app.api.routes.results.result_dir", lambda _analysis_id: tmp_path)

    result = get_result("analysis-id")

    assert result["lean_validation"] == {"schema_version": 3}
