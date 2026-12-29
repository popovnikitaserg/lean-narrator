from fastapi import APIRouter, Form, HTTPException
from fastapi.responses import FileResponse
from pathlib import Path
from hashlib import sha256
import json
from tempfile import TemporaryDirectory
from typing import Literal

from app.core.config import settings
from app.core.exceptions import PipelineError
from app.services.narrative_generator import NarrativeGeneratorAdapter

router = APIRouter()


def result_dir(analysis_id: str) -> Path:
    path = settings.results_dir / analysis_id
    if not path.is_dir():
        raise HTTPException(status_code=404, detail="Результат не готов")
    return path


def _narrator_graph(narrative_dir: Path) -> dict | None:
    path = next(iter(sorted(narrative_dir.glob("*.graph.json"))), None)
    return json.loads(path.read_text(encoding="utf-8")) if path else None


def _available_theorems(root: Path) -> list[str]:
    graphs = root / "narrative" / "_normalized" / "graphs"
    dag = graphs / "declaration_dag.full.json"
    if not dag.is_file():
        return []
    return sorted({
        node["name"] for node in json.loads(dag.read_text(encoding="utf-8"))["nodes"]
        if node.get("project") and node.get("kind") == "theorem"
        and (graphs / "proofs" / (node["name"].replace(".", "_") + ".json")).is_file()
    })


def _read_result(analysis_id: str, root: Path, narrative_dir: Path) -> dict:
    if not (root / "metadata.json").is_file() or not (root / "report.json").is_file():
        raise HTTPException(status_code=404, detail="Результат не готов")
    metadata = json.loads((root / "metadata.json").read_text(encoding="utf-8"))
    report = json.loads((root / "report.json").read_text(encoding="utf-8"))
    conversion = next(iter(sorted(narrative_dir.glob("*.conversion.json"))), None)
    narratives = {
        path.stem: path.read_text(encoding="utf-8")
        for path in sorted(narrative_dir.glob("*.md"))
        if not path.name.endswith(".annotated.md") and not path.name.endswith(".plan.md")
    }
    annotated = {
        path.name.removesuffix(".annotated.md"): path.read_text(encoding="utf-8")
        for path in sorted(narrative_dir.glob("*.annotated.md"))
    }
    return {
        "analysis_id": analysis_id,
        "narrative": narratives,
        "narratives": narratives,
        "annotated": annotated,
        "trace": NarrativeGeneratorAdapter().get_trace(narrative_dir),
        "lean_validation": report.get("lean_validation"),
        "metadata": metadata,
        "theorems": _available_theorems(root),
        "selected_declaration": (
            json.loads(conversion.read_text(encoding="utf-8")).get("selected_declaration")
            if conversion else None
        ),
        "narrative_path": narrative_dir.relative_to(root).as_posix(),
    }


@router.get("/api/v1/analyses/{analysis_id}/result")
def get_result(analysis_id: str):
    root = result_dir(analysis_id)
    return _read_result(analysis_id, root, root / "narrative")


@router.post("/api/v1/analyses/{analysis_id}/narrative")
def select_theorem(analysis_id: str, declaration: str = Form(...)):
    root = result_dir(analysis_id)
    base = _read_result(analysis_id, root, root / "narrative")
    if declaration not in base["theorems"]:
        raise HTTPException(status_code=404, detail="Сохранённый граф доказательства не найден")
    if declaration == base["selected_declaration"]:
        return {**base, "graph": _narrator_graph(root / "narrative")}

    variants = root / "narrative_variants"
    variants.mkdir(exist_ok=True)
    destination = variants / sha256(declaration.encode("utf-8")).hexdigest()
    if not destination.is_dir():
        metadata = base["metadata"]
        audience = metadata.get("audience") or (
            next(iter(base["narratives"])) if len(base["narratives"]) == 1 else "all"
        )
        with TemporaryDirectory(prefix=".pending-", dir=variants) as temporary:
            staging = Path(temporary) / "output"
            try:
                NarrativeGeneratorAdapter().generate_narrative(
                    root / "narrative" / "_normalized", staging,
                    audience, declaration, bool(metadata.get("polish")),
                    normalized_input=True,
                )
            except PipelineError as exc:
                raise HTTPException(status_code=422, detail=str(exc)) from exc
            try:
                staging.rename(destination)
            except OSError:
                if not destination.is_dir():
                    raise
    return {
        **_read_result(analysis_id, root, destination),
        "graph": _narrator_graph(destination),
    }


@router.get("/api/v1/analyses/{analysis_id}/graph")
def get_graph(
    analysis_id: str,
    declaration: str | None = None,
    profile: Literal["full", "narrative"] = "full",
):
    root = result_dir(analysis_id)
    converted = list((root / "narrative").glob("*.graph.json")) if (root / "narrative").is_dir() else []
    if declaration:
        candidate = root / "narrative" / f"{declaration.rsplit('.', 1)[-1]}.graph.json"
        converted = [candidate] if candidate.is_file() else converted
    if converted:
        path = converted[0]
        return json.loads(path.read_text(encoding="utf-8"))
    graph_dir = root / "graph"
    path = graph_dir / f"declaration_dag.{profile}.json"
    if not path.is_file() and profile == "narrative":
        path = graph_dir / "declaration_dag.full.json"
    if not path.is_file():
        raise HTTPException(status_code=404, detail="Граф не найден")
    return json.loads(path.read_text(encoding="utf-8"))


@router.get("/api/v1/analyses/{analysis_id}/files/{name:path}")
def get_file(analysis_id: str, name: str):
    root = result_dir(analysis_id).resolve()
    path = (root / name).resolve()
    if root not in path.parents or not path.is_file():
        raise HTTPException(status_code=404, detail="Файл не найден")
    return FileResponse(path)


@router.get("/api/v1/analyses/{analysis_id}/files")
def get_files(analysis_id: str):
    root = result_dir(analysis_id)
    return {
        "analysis_id": analysis_id,
        "files": [
            {"name": str(path.relative_to(root)), "size": path.stat().st_size}
            for path in sorted(root.rglob("*"))
            if path.is_file()
        ],
    }
