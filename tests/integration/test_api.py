from fastapi.testclient import TestClient
from types import SimpleNamespace
from unittest.mock import Mock

from app.core.pipeline import AnalysisPipeline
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
