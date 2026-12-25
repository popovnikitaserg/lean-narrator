from fastapi import APIRouter, HTTPException
from fastapi.responses import FileResponse
from pathlib import Path
import json
from typing import Literal

from app.core.config import settings

router = APIRouter()


def result_dir(analysis_id: str) -> Path:
    path = settings.results_dir / analysis_id
    if not path.is_dir():
        raise HTTPException(status_code=404, detail="Результат не готов")
    return path


@router.get("/api/v1/analyses/{analysis_id}/result")
def get_result(analysis_id: str):
    root = result_dir(analysis_id)
    metadata = json.loads((root / "metadata.json").read_text(encoding="utf-8"))
    report = json.loads((root / "report.json").read_text(encoding="utf-8"))
    narrative_dir = root / "narrative"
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
        "trace": report.get("trace", {}),
        "lean_validation": report.get("lean_validation"),
        "metadata": metadata,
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
