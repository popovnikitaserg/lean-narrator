from __future__ import annotations

import json
import os
import subprocess
import sys
import shutil
from pathlib import Path

from app.core.config import settings
from app.core.exceptions import PipelineError
from app.services.analysis_progress import AnalysisProgress


ROOT = Path(__file__).resolve().parents[2]
PROOF_NARRATOR = ROOT / "modules" / "proof_narrator"
AUDIENCE_ALIASES = {"plain": "student", "formal": "phd", "kid": "school"}


class NarrativeGeneratorAdapter:
    def _normalize_for_narrator(self, run_dir: Path, out: Path) -> Path:
        normalized = out / "_normalized"
        source_graphs = run_dir / "graphs" if (run_dir / "graphs").is_dir() else run_dir
        normalized_graphs = normalized / "graphs"
        normalized_graphs.mkdir(parents=True, exist_ok=True)
        dag_source = source_graphs / "declaration_dag.narrative.json"
        if not dag_source.is_file():
            dag_source = source_graphs / "declaration_dag.full.json"
        if not dag_source.is_file():
            raise PipelineError("Lean Reader did not produce declaration_dag.full.json")
        dag_data = json.loads(dag_source.read_text(encoding="utf-8"))
        (normalized_graphs / "declaration_dag.full.json").write_text(
            json.dumps(dag_data, ensure_ascii=False, indent=2),
            encoding="utf-8",
        )
        source_proofs = source_graphs / "proofs"
        if source_proofs.is_dir():
            target_proofs = normalized_graphs / "proofs"
            for path in source_proofs.rglob("*.json"):
                if path.name.endswith(".full.json"):
                    continue
                destination = target_proofs / path.relative_to(source_proofs)
                destination.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(path, destination)
        return normalized

    def generate_narrative(
        self,
        run_dir: Path,
        out: Path,
        audience: str = "all",
        declaration: str | None = None,
        polish: bool = False,
        texts: Path | None = None,
        *,
        normalized_input: bool = False,
        progress: AnalysisProgress | None = None,
    ) -> dict:
        out.mkdir(parents=True, exist_ok=True)
        if not normalized_input:
            run_dir = self._normalize_for_narrator(run_dir, out)
        normalized = AUDIENCE_ALIASES.get(audience, audience)
        if normalized not in {"all", "school", "student", "phd", "combinatorics", "algebra"}:
            raise PipelineError(f"Неизвестная аудитория: {audience}")

        command = [
            sys.executable, "-m", "narrator",
            "--lean2graph", str(run_dir),
            "--audience", normalized,
            "--out", str(out),
        ]
        if declaration:
            command.extend(["--decl", declaration])
        if texts:
            command.extend(["--texts", str(texts)])
        if polish:
            command.append("--polish")

        env = dict(os.environ)
        if settings.llm_api_key:
            env["ANTHROPIC_API_KEY"] = settings.llm_api_key
        try:
            options = {"cwd": PROOF_NARRATOR, "timeout": settings.job_timeout, "env": env}
            completed = (
                progress.run(command, **options) if progress else
                subprocess.run(command, **options, capture_output=True, text=True)
            )
        except subprocess.TimeoutExpired as exc:
            raise PipelineError("Превышено время генерации нарратива") from exc
        if completed.returncode != 0:
            detail = (completed.stderr or completed.stdout).strip()
            raise PipelineError(detail[-4000:] or "Proof Narrator завершился с ошибкой")

        stem = declaration.rsplit(".", 1)[-1] if declaration else "file"
        graph_path = out / f"{stem}.graph.json"
        converted_graph = json.loads(graph_path.read_text(encoding="utf-8")) if graph_path.is_file() else None
        return {
            "narratives": self.generate_for_audience(out),
            "converted_graph": converted_graph,
            "stdout": completed.stdout,
        }

    def generate_for_audience(self, out: Path) -> dict:
        return {
            path.stem: path.read_text(encoding="utf-8")
            for path in sorted(out.glob("*.md"))
            if not path.name.endswith(".annotated.md") and not path.name.endswith(".plan.md")
        }

    def get_trace(self, out: Path) -> dict:
        traces = {}
        for path in sorted(out.glob("*.trace.json")):
            traces[path.stem.removesuffix(".trace")] = json.loads(path.read_text(encoding="utf-8"))
        return traces

    def get_annotated_narrative(self, out: Path) -> dict:
        return {
            path.name.removesuffix(".annotated.md"): path.read_text(encoding="utf-8")
            for path in sorted(out.glob("*.annotated.md"))
        }
