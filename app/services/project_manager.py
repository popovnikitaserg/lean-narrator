from __future__ import annotations

import shutil
import zipfile
from pathlib import Path

from app.core.config import settings
from app.core.exceptions import ValidationAppError


class ProjectManager:
    def prepare(self, analysis_id: str, filename: str, content: bytes) -> dict:
        if len(content) > settings.max_upload_size:
            raise ValidationAppError("Размер файла превышает установленный лимит")

        safe_name = Path(filename).name
        if not safe_name:
            raise ValidationAppError("Некорректное имя файла")

        root = settings.workspace_dir / analysis_id
        input_dir = root / "input"
        project_dir = root / "project"
        input_dir.mkdir(parents=True, exist_ok=True)
        project_dir.mkdir(parents=True, exist_ok=True)

        input_path = input_dir / safe_name
        input_path.write_bytes(content)
        suffix = input_path.suffix.lower()

        if suffix == ".lean":
            return {"kind": "lean_file", "input": input_path, "project": input_path}
        if suffix == ".zip":
            extracted = project_dir / "extracted"
            try:
                with zipfile.ZipFile(input_path, "r") as archive:
                    total = 0
                    for member in archive.infolist():
                        if member.is_dir():
                            continue
                        member_path = Path(member.filename)
                        if member_path.is_absolute() or ".." in member_path.parts:
                            raise ValidationAppError("Архив содержит небезопасный путь")
                        total += member.file_size
                        if total > settings.max_archive_size:
                            raise ValidationAppError("Распакованный размер архива превышает лимит")
                    archive.extractall(extracted)
            except zipfile.BadZipFile as exc:
                raise ValidationAppError("Повреждённый ZIP-архив") from exc
            detected = self._find_project_root(extracted)
            if detected is None:
                raise ValidationAppError("ZIP не содержит Lean/Lake-проект")
            return {"kind": "lean_project", "input": input_path, "project": detected}
        raise ValidationAppError("Поддерживаются только .lean файлы и ZIP-архивы")

    @staticmethod
    def _find_project_root(extracted: Path) -> Path | None:
        candidates = []
        for path in extracted.rglob("*"):
            if path.is_file() and path.name in {"lakefile.lean", "lakefile.toml", "lean-toolchain"}:
                candidates.append(path.parent)
        if candidates:
            return sorted(set(candidates), key=lambda p: len(p.parts))[0]

        lean_files = [path for path in extracted.rglob("*.lean") if ".lake" not in path.parts]
        if not lean_files:
            return None
        dirs = [path.parent for path in lean_files]
        if len(dirs) == 1:
            return dirs[0]
        return extracted
