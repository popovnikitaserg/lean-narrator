"""Демо-сервер для веб-интерфейса: тот же API, что у app/, но без Lean.

Lean и Mathlib не нужны: вместо построения графа берётся готовый вывод lean2graph
(по умолчанию — граф PolynomialIsolation.lean из тестов proof_narrator), а тексты
пишет настоящий proof_narrator. Загруженный файл сохраняется, но не анализируется.

Нужен только Python 3.10+ (без сторонних пакетов). Запуск из корня репозитория:

    python tools/demo_server.py            # http://127.0.0.1:8000
    python tools/demo_server.py --port 8080 --graph путь/к/out/<project_id>
"""
from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
import sys
import threading
import time
import uuid
from datetime import datetime, timezone
from email.parser import BytesParser
from email.policy import default as email_policy
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import unquote, urlparse

ROOT = Path(__file__).resolve().parents[1]
NARRATOR = ROOT / "modules" / "proof_narrator"
DEFAULT_GRAPH = NARRATOR / "tests" / "fixtures" / "lean2graph_real" / "project-683cb2be9fa7ff9d"
DEFAULT_TEXTS = NARRATOR / "data" / "texts" / "elementary_card_bound.texts.json"
INDEX = ROOT / "app" / "static" / "index.html"
AUDIENCES = {"all", "school", "student", "phd", "combinatorics", "algebra"}
ALIASES = {"plain": "student", "formal": "phd", "kid": "school"}

JOBS: dict[str, dict] = {}
LOCK = threading.Lock()
CONFIG: dict = {}


def now() -> str:
    return datetime.now(timezone.utc).isoformat()


def update(job_id: str, **kw) -> None:
    with LOCK:
        JOBS[job_id].update(kw, updated_at=now())


def run_job(job_id: str) -> None:
    job = JOBS[job_id]
    out = CONFIG["results"] / job_id
    narrative = out / "narrative"
    try:
        update(job_id, status="running", stage="preparing", message="Подготовка входа", progress=10)
        time.sleep(0.6)
        update(job_id, stage="lean_analysis", progress=35,
               message="Демо: Lean не запускается, берётся готовый граф lean2graph")
        time.sleep(1.2)
        update(job_id, stage="narrative_generation", progress=75, message="Генерация текста")
        cmd = [sys.executable, "-m", "narrator", "--lean2graph", str(CONFIG["graph"]),
               "--audience", job["audience"], "--out", str(narrative)]
        if CONFIG["texts"]:
            cmd += ["--texts", str(CONFIG["texts"])]
        if job["declaration"]:
            cmd += ["--decl", job["declaration"]]
        if job["polish"]:
            cmd.append("--polish")
        # UTF-8 явно: в Windows вывод в канал иначе идёт в cp1251, и символы вроде «→» роняют процесс
        env = {**os.environ, "PYTHONIOENCODING": "utf-8", "PYTHONUTF8": "1"}
        done = subprocess.run(cmd, cwd=NARRATOR, capture_output=True, text=True, encoding="utf-8",
                              errors="replace", env=env, timeout=600)
        if done.returncode != 0:
            raise RuntimeError((done.stderr or done.stdout).strip()[-4000:] or "proof_narrator завершился с ошибкой")
        traces = {p.name.removesuffix(".trace.json"): json.loads(p.read_text(encoding="utf-8"))
                  for p in sorted(narrative.glob("*.trace.json"))}
        (out / "report.json").write_text(json.dumps({"trace": traces}, ensure_ascii=False, indent=2), encoding="utf-8")
        (out / "metadata.json").write_text(json.dumps({
            "analysis_id": job_id, "demo": True, "input_name": job["input_name"],
            "graph_source": str(CONFIG["graph"]), "narrative": done.stdout,
        }, ensure_ascii=False, indent=2), encoding="utf-8")
        update(job_id, status="completed", stage="completed", message="Готово", progress=100, error=None)
    except Exception as exc:  # статус ошибки виден в интерфейсе
        update(job_id, status="failed", stage="failed", message=str(exc), error=str(exc))


def parse_multipart(content_type: str, body: bytes) -> dict:
    msg = BytesParser(policy=email_policy).parsebytes(
        b"Content-Type: " + content_type.encode() + b"\r\nMIME-Version: 1.0\r\n\r\n" + body)
    fields = {}
    for part in msg.iter_parts():
        name = part.get_param("name", header="content-disposition")
        if not name:
            continue
        filename = part.get_filename()
        data = part.get_payload(decode=True) or b""
        fields[name] = (filename, data) if filename is not None else data.decode("utf-8", "replace")
    return fields


class Handler(BaseHTTPRequestHandler):
    def log_message(self, fmt, *args):
        sys.stderr.write("  " + fmt % args + "\n")

    def send_json(self, data, code=200):
        body = json.dumps(data, ensure_ascii=False).encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def send_file(self, path: Path):
        ctype = {".html": "text/html", ".md": "text/markdown", ".json": "application/json"}.get(path.suffix, "text/plain")
        body = path.read_bytes()
        self.send_response(200)
        self.send_header("Content-Type", ctype + "; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def result_dir(self, job_id: str) -> Path | None:
        path = CONFIG["results"] / job_id
        if JOBS.get(job_id, {}).get("status") != "completed" or not path.is_dir():
            self.send_json({"detail": "Результат не готов"}, 404)
            return None
        return path

    def do_GET(self):
        parts = [unquote(p) for p in urlparse(self.path).path.strip("/").split("/") if p]
        if parts in ([], ["index.html"]):
            return self.send_file(INDEX)
        if parts == ["health"]:
            return self.send_json({"status": "ok", "demo": True})
        if parts == ["ready"]:
            return self.send_json({"status": "ready", "demo": True})
        if len(parts) < 4 or parts[:3] != ["api", "v1", "analyses"]:
            return self.send_json({"detail": "Not Found"}, 404)
        job_id, rest = parts[3], parts[4:]
        if job_id not in JOBS:
            return self.send_json({"detail": "Анализ не найден"}, 404)
        if not rest:
            j = JOBS[job_id]
            return self.send_json({"analysis_id": job_id, "status": j["status"],
                                   "progress": {"stage": j["stage"], "message": j["message"], "percent": j["progress"]},
                                   "created_at": j["created_at"], "updated_at": j["updated_at"], "error": j["error"]})
        root = self.result_dir(job_id)
        if root is None:
            return
        nd = root / "narrative"
        if rest == ["result"]:
            narratives = {p.stem: p.read_text(encoding="utf-8") for p in sorted(nd.glob("*.md"))
                          if not p.name.endswith((".annotated.md", ".plan.md"))}
            annotated = {p.name.removesuffix(".annotated.md"): p.read_text(encoding="utf-8")
                         for p in sorted(nd.glob("*.annotated.md"))}
            report = json.loads((root / "report.json").read_text(encoding="utf-8"))
            metadata = json.loads((root / "metadata.json").read_text(encoding="utf-8"))
            return self.send_json({"analysis_id": job_id, "narrative": narratives, "narratives": narratives,
                                   "annotated": annotated, "trace": report.get("trace", {}), "metadata": metadata})
        if rest == ["graph"]:
            graphs = sorted(nd.glob("*.graph.json"))
            if not graphs:
                return self.send_json({"detail": "Граф не найден"}, 404)
            return self.send_file(graphs[0])
        if rest == ["files"]:
            return self.send_json({"analysis_id": job_id, "files": [
                {"name": p.relative_to(root).as_posix(), "size": p.stat().st_size}
                for p in sorted(root.rglob("*")) if p.is_file()]})
        if rest[0] == "files" and len(rest) > 1:
            target = (root / "/".join(rest[1:])).resolve()
            if root.resolve() not in target.parents or not target.is_file():
                return self.send_json({"detail": "Файл не найден"}, 404)
            return self.send_file(target)
        return self.send_json({"detail": "Not Found"}, 404)

    def do_POST(self):
        if urlparse(self.path).path.rstrip("/") != "/api/v1/analyses":
            return self.send_json({"detail": "Not Found"}, 404)
        length = int(self.headers.get("Content-Length") or 0)
        fields = parse_multipart(self.headers.get("Content-Type", ""), self.rfile.read(length))
        file = fields.get("file")
        if not isinstance(file, tuple) or not file[0]:
            return self.send_json({"detail": "Нужно поле file"}, 422)
        filename = Path(file[0]).name
        if Path(filename).suffix.lower() not in {".lean", ".zip"}:
            return self.send_json({"detail": "Ожидается .lean файл или .zip архив"}, 400)
        audience = ALIASES.get(fields.get("audience") or "all", fields.get("audience") or "all")
        if audience not in AUDIENCES:
            return self.send_json({"detail": f"Неизвестная аудитория: {audience}"}, 400)
        job_id = str(uuid.uuid4())
        inp = CONFIG["results"] / job_id / "input"
        inp.mkdir(parents=True, exist_ok=True)
        (inp / filename).write_bytes(file[1])
        with LOCK:
            JOBS[job_id] = {"status": "queued", "stage": "queued", "message": "В очереди", "progress": 0,
                            "error": None, "created_at": now(), "updated_at": now(), "input_name": filename,
                            "audience": audience, "declaration": (fields.get("declaration") or "").strip() or None,
                            "polish": str(fields.get("polish", "false")).lower() in {"true", "1", "on"}}
        threading.Thread(target=run_job, args=(job_id,), daemon=True).start()
        return self.send_json({"analysis_id": job_id, "status": "queued"})


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--port", type=int, default=8000)
    ap.add_argument("--host", default="127.0.0.1")
    ap.add_argument("--graph", default=DEFAULT_GRAPH, help="каталог вывода lean2graph (out/<project_id>)")
    ap.add_argument("--texts", default=DEFAULT_TEXTS, help="файл текстов узлов; пустая строка = без него")
    ap.add_argument("--results", default=ROOT / "demo_results", help="куда складывать результаты")
    args = ap.parse_args()
    CONFIG.update(graph=Path(args.graph).resolve(), texts=Path(args.texts).resolve() if args.texts else None,
                  results=Path(args.results).resolve())
    if CONFIG["results"].exists():
        shutil.rmtree(CONFIG["results"])
    CONFIG["results"].mkdir(parents=True)
    print(f"Демо-сервер: http://{args.host}:{args.port}  (граф: {CONFIG['graph'].name}; Ctrl+C — остановить)")
    ThreadingHTTPServer((args.host, args.port), Handler).serve_forever()


if __name__ == "__main__":
    main()
