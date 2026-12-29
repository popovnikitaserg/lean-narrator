from __future__ import annotations

import json
from datetime import datetime, timezone
from pathlib import Path
from threading import BoundedSemaphore

from sqlalchemy.orm import Session

from app.core.config import settings
from app.services.analysis_progress import AnalysisProgress, LOG_NAME
from app.services.project_manager import ProjectManager
from app.services.lean_analyzer import LeanAnalyzerAdapter
from app.services.narrative_generator import NarrativeGeneratorAdapter
from app.storage.filesystem import FilesystemStorage
from app.storage.models import Analysis


STAGE_PERCENT = {
    "lean_toolchain": 15,
    "lean_dependencies": 20,
    "mathlib_cache": 25,
    "lean_build": 30,
    "lean_analysis": 35,
    "narrative_generation": 75,
}


def now() -> str:
    return datetime.now(timezone.utc).isoformat()


class AnalysisPipeline:
    def __init__(self) -> None:
        self.project_manager = ProjectManager()
        self.lean = LeanAnalyzerAdapter()
        self.narrator = NarrativeGeneratorAdapter()
        self.storage = FilesystemStorage(settings.workspace_dir, settings.results_dir)

    def run(self, session: Session, analysis: Analysis, content: bytes) -> None:
        sem = getattr(self, "_semaphore", None)
        if sem is None:
            sem = BoundedSemaphore(settings.max_concurrent_jobs)
            self._semaphore = sem
        sem.acquire()
        try:
            analysis.status = "building"
            analysis.stage = "project_preparation"
            analysis.message = "Preparing input"
            analysis.progress = 10
            analysis.updated_at = now()
            session.commit()

            prepared = self.project_manager.prepare(analysis.id, analysis.input_name, content)
            workspace = self.storage.workspace(analysis.id)
            log_path = workspace / LOG_NAME
            log_path.write_bytes(b"")
            graphs_out = workspace / "graphs"

            def update_stage(stage: str, message: str) -> None:
                analysis.stage = stage
                analysis.message = message
                analysis.progress = STAGE_PERCENT[stage]
                analysis.updated_at = now()
                session.commit()

            progress = AnalysisProgress(log_path, update_stage)
            result = self.lean.analyze_project(prepared["project"], graphs_out, progress=progress)
            run_dir = Path(result["run_dir"])

            progress.stage("narrative_generation", "Генерация нарратива")

            result_dir = self.storage.result_dir(analysis.id)
            narrative_dir = result_dir / "narrative"
            generated = self.narrator.generate_narrative(
                run_dir,
                narrative_dir,
                analysis.audience,
                analysis.declaration,
                bool(analysis.polish),
                progress=progress,
            )

            graph_payload = self.lean.get_declaration_graph(run_dir)
            (result_dir / "graph").mkdir(parents=True, exist_ok=True)
            (result_dir / "graph" / "declaration_dag.full.json").write_text(
                json.dumps(graph_payload, ensure_ascii=False, indent=2),
                encoding="utf-8",
            )
            narrative_graph_path = run_dir / "graphs" / "declaration_dag.narrative.json"
            if narrative_graph_path.is_file():
                (result_dir / "graph" / "declaration_dag.narrative.json").write_bytes(
                    narrative_graph_path.read_bytes()
                )
            trace = self.narrator.get_trace(narrative_dir)
            validation_path = run_dir / "reports" / "validation.json"
            lean_validation = (
                json.loads(validation_path.read_text(encoding="utf-8"))
                if validation_path.is_file()
                else None
            )
            (result_dir / "metadata.json").write_text(
                json.dumps({
                    "analysis_id": analysis.id,
                    "lean": result["manifest"],
                    "lean_environment": result["environment"],
                    "narrative": generated["stdout"],
                    "audience": analysis.audience,
                    "polish": bool(analysis.polish),
                }, ensure_ascii=False, indent=2),
                encoding="utf-8",
            )
            (result_dir / "report.json").write_text(
                json.dumps(
                    {"trace": trace, "lean_validation": lean_validation},
                    ensure_ascii=False,
                    indent=2,
                ),
                encoding="utf-8",
            )

            analysis.status = "completed"
            analysis.stage = "completed"
            analysis.message = "Analysis completed"
            analysis.progress = 100
            analysis.error = None
            analysis.updated_at = now()
            session.commit()
        except Exception as exc:
            analysis.status = "failed"
            analysis.stage = "failed"
            analysis.message = str(exc)
            analysis.error = str(exc)
            analysis.updated_at = now()
            session.commit()
        finally:
            sem.release()
