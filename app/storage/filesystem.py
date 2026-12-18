from pathlib import Path
import shutil


class FilesystemStorage:
    def __init__(self, workspace_dir: Path, results_dir: Path) -> None:
        self.workspace_dir = workspace_dir
        self.results_dir = results_dir

    def workspace(self, analysis_id: str) -> Path:
        path = self.workspace_dir / analysis_id
        path.mkdir(parents=True, exist_ok=True)
        return path

    def result_dir(self, analysis_id: str) -> Path:
        path = self.results_dir / analysis_id
        path.mkdir(parents=True, exist_ok=True)
        return path

    def artifacts(self, analysis_id: str) -> list[dict]:
        root = self.result_dir(analysis_id)
        return [
            {"name": str(path.relative_to(root)), "size": path.stat().st_size}
            for path in sorted(root.rglob("*"))
            if path.is_file()
        ]

