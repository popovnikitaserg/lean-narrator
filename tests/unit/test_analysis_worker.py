import asyncio
from io import BytesIO
import threading
from unittest.mock import MagicMock, Mock, patch

from fastapi import UploadFile

from app.core.config import settings
from app.api.routes import analyses
from app.api.routes.analyses import create_analysis
from app.workers.analysis_worker import AnalysisWorker


class AnalysisState:
    status = "queued"
    stage = "queued"
    message = "Waiting for worker"
    error = None
    progress = 0
    updated_at = ""


class FakeSession:
    def __init__(self, analysis):
        self.analysis = analysis

    def __enter__(self):
        return self

    def __exit__(self, *args):
        return None

    def get(self, model, analysis_id):
        return self.analysis

    def commit(self):
        pass


def test_unexpected_task_error_is_recorded_without_escaping_worker():
    analysis = AnalysisState()
    session = FakeSession(analysis)
    pipeline = Mock()
    pipeline.run.side_effect = RuntimeError("unexpected pipeline failure")

    with patch("app.workers.analysis_worker.AnalysisPipeline", return_value=pipeline):
        worker = AnalysisWorker()
    with patch("app.workers.analysis_worker.SessionLocal", return_value=session):
        worker._process("analysis-id")

    assert analysis.status == "failed"
    assert analysis.stage == "failed"
    assert analysis.error == "unexpected pipeline failure"
    assert analysis.message == "Analysis worker failed unexpectedly"
    assert analysis.progress == 0


def test_upload_ensures_worker_is_running_before_enqueue():
    worker = analyses.worker
    upload = UploadFile(filename="Main.lean", file=BytesIO(b"theorem t : True := trivial"))
    session_context = MagicMock()

    with (
        patch.object(worker, "start") as start,
        patch.object(worker, "persist_input") as persist_input,
        patch.object(worker, "enqueue") as enqueue,
        patch("app.api.routes.analyses.SessionLocal", return_value=session_context),
    ):
        response = asyncio.run(
            create_analysis(
                file=upload, audience="all", declaration=None, polish=False
            )
        )

    start.assert_called_once_with()
    persist_input.assert_called_once_with(
        response.analysis_id, "Main.lean", b"theorem t : True := trivial"
    )
    enqueue.assert_called_once_with(response.analysis_id, b"theorem t : True := trivial")


def test_worker_starts_configured_number_of_consumers(monkeypatch):
    monkeypatch.setattr(settings, "max_concurrent_jobs", 2)
    entered = 0
    entered_lock = threading.Lock()
    both_entered = threading.Event()
    release = threading.Event()

    def loop():
        nonlocal entered
        with entered_lock:
            entered += 1
            if entered == 2:
                both_entered.set()
        release.wait(timeout=2)

    with patch("app.workers.analysis_worker.AnalysisPipeline"):
        worker = AnalysisWorker()
    monkeypatch.setattr(worker, "_recover", Mock())
    monkeypatch.setattr(worker, "_loop", loop)

    worker.start()
    try:
        assert both_entered.wait(timeout=1)
        assert worker.is_running
        assert len(worker._threads) == 2
        worker.start()
        assert len(worker._threads) == 2
    finally:
        release.set()
        for thread in worker._threads:
            thread.join(timeout=1)


def test_persist_input_uses_atomic_final_filename(tmp_path):
    with patch.object(settings, "workspace_dir", tmp_path):
        with patch("app.workers.analysis_worker.AnalysisPipeline"):
            worker = AnalysisWorker()
        worker.persist_input("analysis-id", "Main.lean", b"theorem t : True := trivial")

    input_dir = tmp_path / "analysis-id" / "input"
    assert (input_dir / "Main.lean").read_bytes() == b"theorem t : True := trivial"
    assert sorted(path.name for path in input_dir.iterdir()) == ["Main.lean"]
