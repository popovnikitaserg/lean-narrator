from pydantic import BaseModel
from typing import Any


class CreatedResponse(BaseModel):
    analysis_id: str
    status: str


class StatusResponse(BaseModel):
    analysis_id: str
    status: str
    progress: dict[str, Any]
    created_at: str
    updated_at: str
    error: str | None = None
    log_tail: str = ""

