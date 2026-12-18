from fastapi import APIRouter
from pathlib import Path

from app.core.config import settings

router = APIRouter()


@router.get("/health")
def health():
    return {"status": "ok"}


@router.get("/ready")
def ready():
    modules = [
        Path(__file__).resolve().parents[3] / "modules" / "lean-reader",
        Path(__file__).resolve().parents[3] / "modules" / "proof_narrator",
    ]
    ready = all(path.is_dir() for path in modules)
    settings.workspace_dir.mkdir(parents=True, exist_ok=True)
    settings.results_dir.mkdir(parents=True, exist_ok=True)
    return {"status": "ready" if ready else "not_ready", "components": {
        "lean_reader": modules[0].is_dir(),
        "proof_narrator": modules[1].is_dir(),
        "workspace": settings.workspace_dir.is_dir(),
        "results": settings.results_dir.is_dir(),
    }}
