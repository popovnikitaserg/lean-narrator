from pathlib import Path
import io
import zipfile

from app.core.config import settings
from app.services.project_manager import ProjectManager
from app.core.exceptions import ValidationAppError


def test_prepare_lean_file(tmp_path, monkeypatch):
    monkeypatch.setattr(settings, "workspace_dir", tmp_path)
    result = ProjectManager().prepare("unit-1", "Main.lean", b"theorem test : True := by trivial")
    assert result["kind"] == "lean_file"
    assert result["project"].read_text() == "theorem test : True := by trivial"


def test_reject_zip_slip(tmp_path, monkeypatch):
    monkeypatch.setattr(settings, "workspace_dir", tmp_path)
    buffer = io.BytesIO()
    with zipfile.ZipFile(buffer, "w") as archive:
        archive.writestr("../outside.lean", "theorem x : True := trivial")
    try:
        ProjectManager().prepare("unit-2", "bad.zip", buffer.getvalue())
    except ValidationAppError:
        return
    raise AssertionError("ZIP path traversal was accepted")
