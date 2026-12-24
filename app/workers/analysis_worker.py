from __future__ import annotations

import logging
import queue
import threading
from datetime import datetime, timezone
from pathlib import Path

from app.core.config import settings
from app.storage.database import SessionLocal
from app.storage.models import Analysis
from app.core.pipeline import AnalysisPipeline


logger = logging.getLogger(__name__)


class AnalysisWorker:
    def __init__(self) -> None:
        self.queue: queue.Queue[str] = queue.Queue()
        self.pipeline = AnalysisPipeline()
        self.input_cache: dict[str, bytes] = {}
        self._threads: list[threading.Thread] = []
        self._start_lock = threading.Lock()

    def start(self) -> None:
        with self._start_lock:
            self._threads = [thread for thread in self._threads if thread.is_alive()]
            if not self._threads:
                self._recover()
            worker_count = max(1, settings.max_concurrent_jobs)
            for index in range(len(self._threads), worker_count):
                thread = threading.Thread(
                    target=self._loop,
                    name=f"analysis-worker-{index + 1}",
                    daemon=True,
                )
                self._threads.append(thread)
                thread.start()

    @property
    def is_running(self) -> bool:
        return any(thread.is_alive() for thread in self._threads)

    def _recover(self) -> None:
        with SessionLocal() as session:
            for analysis in session.query(Analysis).filter(Analysis.status.in_(["queued", "building"])).all():
                input_path = (
                    settings.workspace_dir
                    / analysis.id
                    / "input"
                    / Path(analysis.input_name).name
                )
                if input_path.is_file():
                    analysis.status = "queued"
                    analysis.stage = "queued"
                    analysis.message = "Waiting for worker after restart"
                    analysis.updated_at = datetime.now(timezone.utc).isoformat()
                    session.commit()
                    self.enqueue(analysis.id, input_path.read_bytes())
                else:
                    analysis.status = "failed"
                    analysis.stage = "failed"
                    analysis.message = "Task interrupted and input is unavailable"
                    analysis.error = "Task interrupted and input is unavailable"
                    analysis.updated_at = datetime.now(timezone.utc).isoformat()
                    session.commit()

    def persist_input(self, analysis_id: str, filename: str, content: bytes) -> None:
        input_dir = settings.workspace_dir / analysis_id / "input"
        input_dir.mkdir(parents=True, exist_ok=True)
        input_path = input_dir / Path(filename).name
        temporary_path = input_dir / f".{input_path.name}.tmp"
        temporary_path.write_bytes(content)
        temporary_path.replace(input_path)

    def enqueue(self, analysis_id: str, content: bytes) -> None:
        self.input_cache[analysis_id] = content
        self.queue.put(analysis_id)

    def _loop(self) -> None:
        while True:
            analysis_id = self.queue.get()
            try:
                self._process(analysis_id)
            finally:
                self.queue.task_done()

    def _process(self, analysis_id: str) -> None:
        try:
            with SessionLocal() as session:
                analysis = session.get(Analysis, analysis_id)
                content = self.input_cache.pop(analysis_id, b"")
                if analysis is not None:
                    self.pipeline.run(session, analysis, content)
        except Exception as exc:
            logger.exception("Unexpected worker error for analysis %s", analysis_id)
            try:
                with SessionLocal() as session:
                    analysis = session.get(Analysis, analysis_id)
                    if analysis is None:
                        return
                    analysis.status = "failed"
                    analysis.stage = "failed"
                    analysis.message = "Analysis worker failed unexpectedly"
                    analysis.error = str(exc)
                    analysis.progress = 0
                    analysis.updated_at = datetime.now(timezone.utc).isoformat()
                    session.commit()
            except Exception:
                logger.exception("Could not mark analysis %s as failed", analysis_id)
