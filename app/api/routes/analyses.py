from __future__ import annotations

import uuid
from datetime import datetime, timezone
from pathlib import Path

from fastapi import APIRouter, UploadFile, File, Form, HTTPException

from app.core.config import settings
from app.services.analysis_progress import LOG_NAME, read_log_tail
from app.storage.database import SessionLocal
from app.storage.models import Analysis
from app.workers.analysis_worker import AnalysisWorker
from app.api.schemas.responses import CreatedResponse, StatusResponse


router = APIRouter()
worker = AnalysisWorker()


def timestamp() -> str:
    return datetime.now(timezone.utc).isoformat()


@router.post("/api/v1/analyses", response_model=CreatedResponse)
async def create_analysis(
    file: UploadFile = File(...),
    audience: str = Form("all"),
    declaration: str | None = Form(None),
    polish: bool = Form(False),
):
    content = await file.read(settings.max_upload_size + 1)
    if len(content) > settings.max_upload_size:
        raise HTTPException(status_code=413, detail="Размер файла превышает лимит")
    if not file.filename or Path(file.filename).suffix.lower() not in {".lean", ".zip"}:
        raise HTTPException(status_code=400, detail="Ожидается .lean файл или .zip архив")

    worker.start()
    analysis_id = str(uuid.uuid4())
    created = timestamp()
    input_name = Path(file.filename).name
    worker.persist_input(analysis_id, input_name, content)
    with SessionLocal() as session:
        analysis = Analysis(
            id=analysis_id,
            status="queued",
            stage="queued",
            message="Waiting for worker",
            progress=0,
            audience=audience,
            declaration=declaration,
            polish=int(polish),
            input_name=input_name,
            input_kind="lean_file" if file.filename.lower().endswith(".lean") else "lean_project",
            created_at=created,
            updated_at=created,
        )
        session.add(analysis)
        session.commit()
    worker.enqueue(analysis_id, content)
    return CreatedResponse(analysis_id=analysis_id, status="queued")


@router.get("/api/v1/analyses/{analysis_id}", response_model=StatusResponse)
def get_status(analysis_id: str):
    with SessionLocal() as session:
        analysis = session.get(Analysis, analysis_id)
        if not analysis:
            raise HTTPException(status_code=404, detail="Анализ не найден")
        return StatusResponse(
            analysis_id=analysis.id,
            status=analysis.status,
            progress={
                "stage": analysis.stage,
                "message": analysis.message,
                "percent": analysis.progress,
            },
            created_at=analysis.created_at,
            updated_at=analysis.updated_at,
            error=analysis.error,
            log_tail=read_log_tail(settings.workspace_dir / analysis.id / LOG_NAME),
        )
