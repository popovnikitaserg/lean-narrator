import shutil
from contextlib import nullcontext
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import Mock

from fastapi.testclient import TestClient

from app.core.pipeline import AnalysisPipeline
from app.core.config import settings
from app.main import app


def test_pipeline_preserves_progress_when_analysis_fails():
    pipeline = AnalysisPipeline()
    pipeline.project_manager.prepare = Mock(side_effect=RuntimeError("bad input"))
    analysis = SimpleNamespace(
        id="analysis-test",
        input_name="Main.lean",
        declaration=None,
        audience="all",
        polish=0,
        status="queued",
        stage="queued",
        message="Waiting for worker",
        progress=0,
        error=None,
        updated_at="",
    )
    session = Mock()

    pipeline.run(session, analysis, b"")

    assert analysis.status == "failed"
    assert analysis.progress == 10
    assert analysis.error == "bad input"


def test_health():
    with TestClient(app) as client:
        response = client.get("/health")
        assert response.status_code == 200
        assert response.json()["status"] == "ok"


def test_ready():
    with TestClient(app) as client:
        response = client.get("/ready")
        assert response.status_code == 200
        assert response.json()["status"] in {"ready", "not_ready"}

def test_running_analysis_status_includes_command_output(tmp_path, monkeypatch):
    workspace = tmp_path / "example"
    workspace.mkdir()
    (workspace / "commands.log").write_text("Downloading Mathlib cache: 12%\n", encoding="utf-8")
    analysis = SimpleNamespace(
        id="example", status="building", stage="mathlib_cache", message="Downloading",
        progress=25, error=None, created_at="2026-01-01", updated_at="2026-01-01",
    )
    monkeypatch.setattr(settings, "workspace_dir", tmp_path)
    monkeypatch.setattr("app.api.routes.analyses.SessionLocal", lambda: nullcontext(
        SimpleNamespace(get=lambda *_: analysis),
    ))

    response = TestClient(app).get("/api/v1/analyses/example")
    assert response.status_code == 200
    status = response.json()
    assert status["progress"]["stage"] == "mathlib_cache"
    assert status["log_tail"] == "Downloading Mathlib cache: 12%\n"


def test_select_theorem_uses_saved_proof_and_reuses_narrative(tmp_path, monkeypatch):
    root = tmp_path / "example"
    narrative = root / "narrative"
    fixture = (
        Path(__file__).resolve().parents[2] / "modules" / "proof_narrator" / "tests"
        / "fixtures" / "lean2graph_synthetic" / "polyiso-synthetic"
    )
    saved = narrative / "_normalized"
    shutil.copytree(fixture, saved)
    dag = saved / "graphs" / "declaration_dag.full.json"
    original = dag.read_bytes()
    (root / "metadata.json").write_text('{"audience": "student", "polish": false}')
    (root / "report.json").write_text("{}")
    (narrative / "student.md").write_text("Overview")
    monkeypatch.setattr(settings, "results_dir", tmp_path)
    lean = Mock(side_effect=AssertionError("Lean Reader must not run again"))
    monkeypatch.setattr("app.services.lean_analyzer.LeanAnalyzerAdapter.analyze_project", lean)

    client = TestClient(app)
    url = "/api/v1/analyses/example"
    overview = client.get(f"{url}/result").json()
    [theorem] = overview["theorems"]
    response = client.post(f"{url}/narrative", data={"declaration": theorem})
    assert response.status_code == 200, response.text
    result = response.json()
    assert result["selected_declaration"] == theorem
    assert result["narratives"]["student"] != "Overview"
    assert "student" in result["trace"]
    assert any(node["kind"] == "step" for node in result["graph"]["nodes"])
    assert client.get(f"{url}/files/{result['narrative_path']}/student.plan.md").is_success
    assert client.get(f"{url}/result").json()["narratives"]["student"] == "Overview"
    assert dag.read_bytes() == original
    lean.assert_not_called()

    monkeypatch.setattr(
        "app.services.narrative_generator.NarrativeGeneratorAdapter.generate_narrative",
        Mock(side_effect=AssertionError("Saved narrative should be reused")),
    )
    assert client.post(f"{url}/narrative", data={"declaration": theorem}).json() == result
    assert client.post(f"{url}/narrative", data={"declaration": "unknown"}).status_code == 404
