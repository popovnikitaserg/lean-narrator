from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

from app.core.config import settings
from app.core.exceptions import PipelineError
from app.services.analysis_progress import AnalysisProgress
from app.services.lean_environment_manager import LeanEnvironmentManager


ROOT = Path(__file__).resolve().parents[2]
LEAN_READER = ROOT / "modules" / "lean-reader"


class LeanAnalyzerAdapter:
    def __init__(self) -> None:
        self.environments = LeanEnvironmentManager()

    def analyze_project(
        self, project: Path, out: Path, declaration: str | None = None, *,
        progress: AnalysisProgress | None = None,
    ) -> dict:
        out.mkdir(parents=True, exist_ok=True)
        environment = self.environments.prepare(
            project, out.parent / "lean-environment", progress=progress,
        )
        command = [
            sys.executable, "-m", "lean2graph", "analyze", str(environment.project_dir),
            "--out", str(out),
            "--scope", "project",
            "--timeout-module", str(settings.job_timeout),
            "--timeout-decl", "60",
            "--mathlib-cache", "none",
            "--verbose",
            "--required-free-gb", "0",
        ]
        if declaration:
            command.extend(["--only-decl", declaration])
        try:
            if progress:
                progress.stage("lean_analysis", "Построение графов Lean Reader")
            with self.environments.lease(environment):
                options = {
                    "cwd": LEAN_READER, "timeout": settings.lean_reader_timeout,
                    "env": self.environments.runtime_env(),
                }
                completed = (
                    progress.run(command, **options) if progress else
                    subprocess.run(command, **options, capture_output=True, text=True)
                )
        except subprocess.TimeoutExpired as exc:
            raise PipelineError(
                "Превышено время выполнения Lean Reader "
                f"({settings.lean_reader_timeout} с)"
            ) from exc
        if completed.returncode != 0:
            detail = (completed.stderr or completed.stdout).strip()
            raise PipelineError(detail[-4000:] or "Lean Reader завершился с ошибкой")

        manifests = list(out.rglob("run_manifest.json"))
        if not manifests:
            raise PipelineError("Lean Reader не создал run_manifest.json")
        manifest = json.loads(manifests[0].read_text(encoding="utf-8"))
        run_dir = manifests[0].parent
        if manifest.get("status") != "built":
            build_log_path = run_dir / "reports" / "build.log"
            build_log = (
                build_log_path.read_text(encoding="utf-8").strip()
                if build_log_path.is_file()
                else ""
            )
            detail = (
                "Lean Reader project build failed "
                f"(status: {manifest.get('status', 'unknown')})"
            )
            if build_log:
                detail += f":\n{build_log[-4000:]}"
            raise PipelineError(detail)
        return {
            "manifest": manifest,
            "run_dir": run_dir,
            "environment": {
                "fingerprint": environment.fingerprint,
                "toolchain": environment.toolchain,
                "mathlib_revision": environment.mathlib_revision,
                "mathlib_cache_warning": environment.mathlib_cache_warning,
            },
        }

    def get_graphs(self, run_dir: Path) -> list[dict]:
        graphs = run_dir / "graphs"
        return [json.loads(path.read_text(encoding="utf-8")) for path in sorted(graphs.rglob("*.json"))]

    def get_declaration_graph(self, run_dir: Path) -> dict:
        path = run_dir / "graphs" / "declaration_dag.full.json"
        if not path.is_file():
            raise PipelineError("Declaration DAG не найден")
        return json.loads(path.read_text(encoding="utf-8"))

    def get_metadata(self, run_dir: Path) -> dict:
        path = run_dir / "run_manifest.json"
        if not path.is_file():
            raise PipelineError("Метаданные Lean Reader не найдены")
        return json.loads(path.read_text(encoding="utf-8"))

