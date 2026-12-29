from __future__ import annotations

import json
import os
import shutil
import subprocess
from dataclasses import dataclass
from pathlib import Path


@dataclass
class BuildResult:
    status: str
    toolchain: str | None
    dependencies: list[dict[str, str]]
    log: str
    synthetic: bool
    matched_toolchain: bool


class ProjectBuilder:
    def __init__(self, sandbox: str | None = "none", timeout_seconds: int = 300) -> None:
        self.sandbox = sandbox
        self.timeout_seconds = timeout_seconds

    def read_toolchain(self, root: Path) -> str | None:
        path = root / "lean-toolchain"
        if not path.is_file():
            return None
        value = path.read_text(encoding="utf-8").strip()
        return value or None

    def read_dependencies(self, root: Path) -> list[dict[str, str]]:
        path = root / "lake-manifest.json"
        if not path.is_file():
            return []
        try:
            manifest = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            return []
        packages = manifest.get("packages", manifest.get("packagesFlat", []))
        result = []
        if not isinstance(packages, list):
            return result
        for package in packages:
            if not isinstance(package, dict):
                continue
            source = package.get("source")
            source_data = source if isinstance(source, dict) else package
            if "type" in source_data:
                source_type = str(source_data.get("type", "git"))
                url = str(source_data.get("url", ""))
            else:
                source_type = "git" if "rev" in package else "unknown"
                url = ""
            result.append({
                "name": str(package.get("name", "")),
                "source": source_type,
                "url": url,
                "rev": str(package.get("rev", "")),
            })
        return [item for item in result if item["name"]]

    def ensure_toolchain(self, toolchain: str | None) -> tuple[bool, str]:
        if toolchain is None:
            return True, "toolchain not specified"
        if shutil.which("elan") is None:
            return shutil.which("lean") is not None or shutil.which("lake") is not None, "Lean installed"
        try:
            completed = subprocess.run(
                ["elan", "toolchain", "install", toolchain],
                capture_output=True,
                text=True,
                timeout=self.timeout_seconds,
            )
            if completed.returncode == 0:
                return True, completed.stdout.strip()[-2000:] or "toolchain installed"
        except (OSError, subprocess.TimeoutExpired):
            pass
        return False, "Could not prepare Lean toolchain"

    def _run(self, root: Path, command: list[str]) -> str:
        if self.sandbox == "docker":
            raise RuntimeError("Docker sandbox build is not implemented by this adapter")
        try:
            completed = subprocess.run(
                command,
                cwd=root,
                capture_output=True,
                text=True,
                timeout=self.timeout_seconds,
            )
        except subprocess.TimeoutExpired as exc:
            return f"timeout after {self.timeout_seconds}s\nexit_code=124"
        output = ((completed.stdout or "") + "\n" + (completed.stderr or "")).strip()
        return output + f"\nexit_code={completed.returncode}"

    def build(
        self,
        root: Path,
        *,
        synthetic: bool = False,
        project_id: str,
        mathlib_cache: str = "none",
    ) -> BuildResult:
        toolchain = self.read_toolchain(root)
        dependencies = self.read_dependencies(root)
        matched, toolchain_log = self.ensure_toolchain(toolchain)
        lake = shutil.which("lake") or os.environ.get("LAKE_EXECUTABLE", "lake")
        output = self._run(root, [lake, "build"])

        log_parts = [toolchain_log, output]
        log = "\n".join(part for part in log_parts if part)
        exit_match = "\nexit_code=0" in "\n" + output
        no_targets = "no targets specified" in output.lower() or "nothing to build" in output.lower()
        status = "built" if matched and exit_match and not no_targets else "build_failed"
        return BuildResult(
            status=status,
            toolchain=toolchain,
            dependencies=dependencies,
            log=log,
            synthetic=synthetic,
            matched_toolchain=matched,
        )
