from contextlib import asynccontextmanager

from pathlib import Path

from fastapi import FastAPI
from fastapi.responses import FileResponse

from app.storage.database import init_db
from app.api.routes import health, analyses, results


@asynccontextmanager
async def lifespan(app: FastAPI):
    init_db()
    analyses.worker.start()
    yield


app = FastAPI(
    title="Lean Proof Narrator",
    version="1.0.0",
    description="Бэкенд для перевода формального доказательства lean в человекочитаемый нарратив.",
    lifespan=lifespan,
)

app.include_router(health.router)
app.include_router(analyses.router)
app.include_router(results.router)


@app.get("/", include_in_schema=False)
def index():
    """Веб-интерфейс: одна страница без сборки."""
    return FileResponse(Path(__file__).parent / "static" / "index.html")
