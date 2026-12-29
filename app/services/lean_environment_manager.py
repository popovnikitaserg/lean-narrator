from __future__ import annotations

import fcntl
import hashlib
import json
import os
import platform
import re
import shutil
import stat
import subprocess
import time
import uuid
from contextlib import contextmanager
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import Iterator, Sequence
from urllib.parse import urlparse

from app.core.config import settings
from app.core.exceptions import PipelineError
from app.services.analysis_progress import AnalysisProgress


_LEAN_IMPORT = re.compile(r"(?m)^[ \t]*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_'.]+)")
_IGNORED_DIRS = {".git", ".lake", "__pycache__", ".pytest_cache"}


def _is_mathlib_module(name: str) -> bool:
    return name == "Mathlib" or name.startswith("Mathlib.")


def _missing_lake_package(error: PipelineError) -> bool:
    return "configuration file is missing a package declaration" in str(error).replace("`", "")


def _git_source(package: dict) -> tuple[str, str] | None:
    source = package.get("source")
    source = source if isinstance(source, dict) else package
    if source.get("type") == "git":
        return str(source.get("url") or ""), str(package.get("rev") or "").lower()
    return None


@dataclass(frozen=True)
class LeanEnvironment:
    fingerprint: str
    root: Path
    project_dir: Path
    toolchain: str
    mathlib_revision: str | None
    manifest: dict
    mathlib_cache_warning: str | None = None


class LeanEnvironmentManager:
    """Prepares immutable, fingerprinted Lake dependency trees shared by analyses."""

    def __init__(
        self,
        shared_root: Path | None = None,
        *,
        command_timeout: int | None = None,
    ) -> None:
        self.shared_root = (shared_root or settings.shared_lean_dir).resolve()
        self.command_timeout = command_timeout or settings.job_timeout
        self.toolchains_dir = self.shared_root / "toolchains"
        self.environments_dir = self.shared_root / "environments"
        self.package_sources_dir = self.shared_root / "package-sources"
        self.mathlib_cache_dir = self.shared_root / "mathlib-cache"
        self.lake_artifact_cache_dir = self.shared_root / "lake-artifact-cache"
        self.locks_dir = self.shared_root / "locks"
        self.resolutions_dir = self.shared_root / "resolutions"
        for directory in (
            self.toolchains_dir,
            self.environments_dir,
            self.package_sources_dir,
            self.mathlib_cache_dir,
            self.lake_artifact_cache_dir,
            self.locks_dir,
            self.resolutions_dir,
        ):
            directory.mkdir(parents=True, exist_ok=True)

    @staticmethod
    def _canonical_json(data: object) -> bytes:
        return json.dumps(
            data, ensure_ascii=False, sort_keys=True, separators=(",", ":")
        ).encode("utf-8")

    @staticmethod
    def _sha256(data: bytes) -> str:
        return hashlib.sha256(data).hexdigest()

    @contextmanager
    def _file_lock(
        self, key: str, *, shared: bool = False, blocking: bool = True,
        progress: AnalysisProgress | None = None,
    ) -> Iterator[None]:
        path = self.locks_dir / f"{key}.lock"
        descriptor = os.open(path, os.O_CREAT | os.O_RDWR, 0o600)
        operation = fcntl.LOCK_SH if shared else fcntl.LOCK_EX
        if not blocking:
            operation |= fcntl.LOCK_NB
        try:
            if progress and blocking:
                try:
                    fcntl.flock(descriptor, operation | fcntl.LOCK_NB)
                except BlockingIOError:
                    progress.note(f"Ожидание другой задачи ({key})")
                    fcntl.flock(descriptor, operation)
            else:
                fcntl.flock(descriptor, operation)
            yield
        finally:
            fcntl.flock(descriptor, fcntl.LOCK_UN)
            os.close(descriptor)

    @staticmethod
    def _find_elan() -> str | None:
        configured = os.path.expanduser(settings.elan_executable)
        executable = shutil.which(configured)
        if executable or configured != "elan":
            return executable
        homes = [Path.home() / ".elan"]
        if elan_home := os.environ.get("ELAN_HOME"):
            homes.insert(0, Path(elan_home).expanduser())
        for home in homes:
            if executable := shutil.which(str(home / "bin" / "elan")):
                return executable
        return None

    def runtime_env(self) -> dict[str, str]:
        env = os.environ.copy()
        if elan := self._find_elan():
            elan_bin = str(Path(elan).absolute().parent)
            path = env.get("PATH", os.defpath).split(os.pathsep)
            if elan_bin not in path:
                env["PATH"] = os.pathsep.join([*path, elan_bin])
        env.update({
            "ELAN_HOME": str(self.shared_root),
            "LEAN2GRAPH_CACHE_DIR": str(self.shared_root / "lean2graph-cache"),
            "MATHLIB_CACHE_DIR": str(self.mathlib_cache_dir),
            "LAKE_ARTIFACT_CACHE": str(self.lake_artifact_cache_dir),
            "LEAN_EXECUTABLE": settings.lean_executable,
            "LAKE_EXECUTABLE": settings.lake_executable,
            "MATHLIB_NO_CACHE_ON_UPDATE": "1",
        })
        return env

    def _run(
        self,
        command: Sequence[str],
        cwd: Path,
        *,
        timeout: int | None = None,
        progress: AnalysisProgress | None = None,
    ) -> str:
        try:
            options = {"cwd": cwd, "env": self.runtime_env(), "timeout": timeout or self.command_timeout}
            result = (
                progress.run(command, **options) if progress else
                subprocess.run(command, **options, capture_output=True, text=True, check=False)
            )
        except subprocess.TimeoutExpired as exc:
            raise PipelineError(
                f"Команда {Path(command[0]).name} превысила лимит "
                f"{timeout or self.command_timeout} секунд"
            ) from exc
        except OSError as exc:
            raise PipelineError(f"Не удалось запустить {command[0]}: {exc}") from exc
        output = "\n".join(part for part in (result.stdout, result.stderr) if part).strip()
        if result.returncode:
            detail = output[-4000:] or f"exit code {result.returncode}"
            raise PipelineError(f"Команда {Path(command[0]).name} завершилась с ошибкой:\n{detail}")
        return output

    def _ensure_toolchain(self, toolchain: str, *, progress: AnalysisProgress | None = None) -> None:
        elan = self._find_elan()
        if elan is None:
            raise PipelineError(
                f"Не найден elan ({settings.elan_executable!r}). Установите elan "
                "на машине, где запущен сервер, или задайте абсолютный путь в ELAN_EXECUTABLE."
            )
        safe = re.sub(r"[^A-Za-z0-9._-]", "-", toolchain)
        with self._file_lock(f"toolchain-{safe}", progress=progress):
            marker = self.toolchains_dir / f"{safe}.json"
            self._run(
                [elan, "toolchain", "install", toolchain], self.shared_root, progress=progress,
            )
            marker.write_text(
                json.dumps(
                    {"toolchain": toolchain, "installed_at": self._now()},
                    ensure_ascii=False,
                    indent=2,
                ) + "\n",
                encoding="utf-8",
            )

    def _prepare_project_copy(self, source: Path, destination: Path) -> tuple[bool, bool]:
        destination.mkdir(parents=True, exist_ok=True)
        if source.is_file():
            shutil.copy2(source, destination / source.name)
            return True, True
        if not source.is_dir():
            raise PipelineError(f"Lean project path does not exist: {source}")

        def ignore(_directory: str, names: list[str]) -> set[str]:
            return set(names).intersection(_IGNORED_DIRS)

        for item in source.iterdir():
            if item.name in _IGNORED_DIRS:
                continue
            target = destination / item.name
            if item.is_dir():
                shutil.copytree(item, target, ignore=ignore, symlinks=False)
            elif item.is_file():
                shutil.copy2(item, target)
        is_standalone = not any(
            (destination / name).is_file()
            for name in ("lakefile.lean", "lakefile.toml")
        )
        return False, is_standalone

    @staticmethod
    def _source_imports(project: Path) -> list[str]:
        imports: set[str] = set()
        for path in project.rglob("*.lean"):
            if any(part in _IGNORED_DIRS for part in path.relative_to(project).parts):
                continue
            try:
                imports.update(_LEAN_IMPORT.findall(path.read_text(encoding="utf-8")))
            except (OSError, UnicodeDecodeError):
                continue
        return sorted(imports)

    def _write_synthetic_lakefile(self, project: Path, imports: list[str]) -> None:
        lean_files = sorted(
            path for path in project.rglob("*.lean")
            if not any(part in _IGNORED_DIRS for part in path.relative_to(project).parts)
            and path.name != "lakefile.lean"
        )
        if not lean_files:
            raise PipelineError("Проект не содержит Lean-файлов")
        modules = [
            ".".join(path.relative_to(project).with_suffix("").parts)
            for path in lean_files
        ]
        roots = ", ".join(f"`{module}" for module in modules)
        lakefile = (
            "-- Generated by Lean Proof Narrator.\n"
            "import Lake\nopen Lake DSL\n\n"
            "package leanNarratorWorkspace\n\n"
            "@[default_target]\n"
            "lean_lib LeanNarrator where\n"
            f"  roots := #[{roots}]\n"
        )
        if any(_is_mathlib_module(name) for name in imports):
            lakefile += (
                "\nrequire mathlib from git\n"
                '  "https://github.com/leanprover-community/mathlib4.git"\n'
                f'  @ "{settings.standalone_mathlib_revision}"\n'
            )
        project.joinpath("lakefile.lean").write_text(lakefile, encoding="utf-8")

    def _manifest_path(self, project: Path) -> Path:
        return project / "lake-manifest.json"

    def _load_manifest(self, project: Path) -> dict:
        path = self._manifest_path(project)
        try:
            manifest = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError) as exc:
            raise PipelineError(f"Не удалось прочитать lake-manifest.json: {exc}") from exc
        if not isinstance(manifest, dict) or not isinstance(manifest.get("packages", []), list):
            raise PipelineError("Некорректный формат lake-manifest.json")
        return manifest

    def _resolve_manifest(
        self, project: Path, toolchain: str, *, generated_standalone: bool,
        progress: AnalysisProgress | None = None,
    ) -> dict:
        path = self._manifest_path(project)
        if path.is_file():
            return self._load_manifest(project)

        lakefile = project / "lakefile.lean"
        lakefile_toml = project / "lakefile.toml"
        config_content = (lakefile if lakefile.is_file() else lakefile_toml)
        config_bytes = config_content.read_bytes() if config_content.is_file() else b""
        has_require = b"require " in config_bytes or b"dependencies" in config_bytes
        if has_require and not generated_standalone:
            raise PipelineError(
                "Проект объявляет зависимости, но не содержит lake-manifest.json. "
                "Для воспроизводимого shared-окружения предоставьте lock-файл; "
                "автоматически обновлять версии зависимостей приложение не будет."
            )

        resolution_config = (
            f"standalone-mathlib={settings.standalone_mathlib_revision}"
            if generated_standalone and b"require mathlib" in config_bytes
            else f"standalone-core:{toolchain}"
            if generated_standalone
            else config_bytes.decode("utf-8", errors="replace")
        )
        resolution_key = self._sha256(
            b"\0".join((
                toolchain.encode(),
                resolution_config.encode(),
            ))
        )
        resolution_file = self.resolutions_dir / f"{resolution_key}.json"
        with self._file_lock(f"resolution-{resolution_key}", progress=progress):
            if resolution_file.is_file():
                try:
                    manifest = json.loads(resolution_file.read_text(encoding="utf-8"))
                except json.JSONDecodeError:
                    resolution_file.unlink()
                else:
                    path.write_text(
                        json.dumps(manifest, ensure_ascii=False, indent=2) + "\n",
                        encoding="utf-8",
                    )
                    return manifest

            self._run([settings.lake_executable, "update"], project, progress=progress)
            if not path.is_file():
                raise PipelineError("Lake update не создал lake-manifest.json")
            manifest = self._load_manifest(project)
            temporary = resolution_file.with_suffix(f".{uuid.uuid4().hex}.tmp")
            temporary.write_bytes(self._canonical_json(manifest) + b"\n")
            os.replace(temporary, resolution_file)
            return manifest

    @staticmethod
    def _manifest_for_fingerprint(manifest: dict) -> dict:
        # Input refs and direct/transitive labels do not change a locked package's artifacts.
        normalized = {
            key: value
            for key, value in manifest.items()
            if key not in {
                "name", "packagesDir", "lakeDir", "fixedToolchain", "packages"
            }
        }
        packages = []
        for package in manifest.get("packages", []):
            if not isinstance(package, dict):
                packages.append(package)
                continue
            packages.append({
                key: value for key, value in package.items()
                if key not in {"inherited", "inputRev"}
            })
        normalized["packages"] = sorted(
            packages,
            key=lambda item: (
                str(item.get("name", "")) if isinstance(item, dict) else "",
                json.dumps(item, sort_keys=True, separators=(",", ":")),
            ),
        )
        return normalized

    def _fingerprint(self, toolchain: str, manifest: dict) -> tuple[str, str | None, dict]:
        packages = manifest.get("packages", [])
        mathlib = next(
            (package for package in packages
             if isinstance(package, dict) and package.get("name") == "mathlib"),
            None,
        )
        mathlib_revision = str(mathlib.get("rev")) if mathlib and mathlib.get("rev") else None
        payload = {
            "schema": 1,
            "toolchain": toolchain,
            "mathlib_revision": mathlib_revision,
            "manifest": self._manifest_for_fingerprint(manifest),
            "platform": {"system": platform.system(), "machine": platform.machine()},
            "lake_artifact_cache_schema": 1,
        }
        fingerprint = self._sha256(self._canonical_json(payload))
        return fingerprint, mathlib_revision, payload

    @staticmethod
    def _has_mathlib_import(project: Path) -> bool:
        return any(_is_mathlib_module(name) for name in LeanEnvironmentManager._source_imports(project))

    def _package_dir(self, project: Path, manifest: dict) -> Path:
        relative = Path(str(manifest.get("packagesDir") or ".lake/packages"))
        if relative.is_absolute():
            raise PipelineError("Абсолютный packagesDir в lake-manifest.json не поддерживается")
        package_dir = (project / relative).resolve()
        if project.resolve() not in package_dir.parents:
            raise PipelineError("packagesDir выходит за пределы workspace проекта")
        return package_dir

    @staticmethod
    def _git_head(package_path: Path) -> str | None:
        try:
            result = subprocess.run(
                ["git", "-C", str(package_path), "rev-parse", "HEAD"],
                capture_output=True,
                text=True,
                timeout=10,
                check=False,
            )
        except (OSError, subprocess.TimeoutExpired):
            return None
        if result.returncode:
            return None
        return result.stdout.strip()

    def _verify_environment(
        self, environment_dir: Path, fingerprint: str, manifest: dict
    ) -> bool:
        metadata_path = environment_dir / "metadata.json"
        manifest_path = environment_dir / "manifest.json"
        packages_path = environment_dir / "packages"
        if not packages_path.is_dir():
            return False
        try:
            metadata = json.loads(metadata_path.read_text(encoding="utf-8"))
            stored_manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            return False
        if metadata.get("status") != "ready" or metadata.get("fingerprint") != fingerprint:
            return False
        if self._sha256(self._canonical_json(stored_manifest)) != metadata.get("manifest_sha256"):
            return False
        if self._canonical_json(
            self._manifest_for_fingerprint(stored_manifest)
        ) != self._canonical_json(self._manifest_for_fingerprint(manifest)):
            return False
        for package in manifest.get("packages", []):
            if not isinstance(package, dict) or not package.get("name"):
                return False
            package_path = packages_path / str(package["name"])
            if not package_path.is_dir():
                return False
            if package_path.stat().st_mode & 0o222:
                return False
            expected_rev = str(package.get("rev") or "").lower()
            if expected_rev:
                if not (package_path / ".git").exists():
                    return False
                if self._git_head(package_path) != expected_rev:
                    return False
        return True

    @staticmethod
    def _make_readonly(root: Path) -> None:
        for current, directories, files in os.walk(root, followlinks=False):
            current_path = Path(current)
            for name in files:
                path = current_path / name
                if not path.is_symlink():
                    path.chmod(stat.S_IMODE(path.stat().st_mode) & ~0o222)
            for name in directories:
                path = current_path / name
                if not path.is_symlink():
                    path.chmod(stat.S_IMODE(path.stat().st_mode) & ~0o222)
        root.chmod(stat.S_IMODE(root.stat().st_mode) & ~0o222)

    @staticmethod
    def _make_writable(root: Path) -> None:
        for current, directories, files in os.walk(root, topdown=True, followlinks=False):
            current_path = Path(current)
            current_path.chmod(stat.S_IMODE(current_path.stat().st_mode) | 0o700)
            for name in files + directories:
                path = current_path / name
                if not path.is_symlink():
                    path.chmod(stat.S_IMODE(path.stat().st_mode) | 0o600)

    @staticmethod
    def _remove_tree(path: Path) -> None:
        if not path.exists():
            return
        for current, directories, files in os.walk(path, topdown=True, followlinks=False):
            current_path = Path(current)
            for name in files + directories:
                child = current_path / name
                if not child.is_symlink():
                    child.chmod(stat.S_IMODE(child.stat().st_mode) | 0o700)
            current_path.chmod(stat.S_IMODE(current_path.stat().st_mode) | 0o700)
        shutil.rmtree(path)

    def _cache_get(self, project: Path, *, progress: AnalysisProgress | None = None) -> None:
        imports = self._source_imports(project)
        modules = [
            name for name in imports
            if _is_mathlib_module(name)
        ]
        command = [settings.lake_executable, "exe", "cache", "get"]
        if modules and "Mathlib" not in modules:
            command.extend(modules)
        try:
            self._run(command, project, progress=progress)
        except PipelineError as exc:
            if not _missing_lake_package(exc):
                raise
            if progress:
                progress.note("Повторная загрузка конфигурации Lake из исходников (lake -R)")
            self._run([command[0], "-R", *command[1:]], project, progress=progress)

    def _publish_package_source(
        self, checkout: Path, cache: Path, revision: str, project: Path,
        *, progress: AnalysisProgress | None = None,
    ) -> None:
        staging = cache.with_suffix(".tmp")
        self._remove_tree(staging)
        try:
            self._run(
                ["git", "clone", "--bare", "--local", "--no-hardlinks", str(checkout), str(staging)],
                project, progress=progress,
            )
            if self._git_head(staging) != revision:
                raise PipelineError("Git source cache does not match the locked commit")
            os.replace(staging, cache)
        finally:
            self._remove_tree(staging)

    def _seed_package_source(
        self, source: tuple[str, str], cache: Path, project: Path,
        *, progress: AnalysisProgress | None = None,
    ) -> None:
        for environment in sorted(self.environments_dir.iterdir()):
            if not re.fullmatch(r"[a-f0-9]{64}", environment.name) or not environment.is_dir():
                continue
            try:
                lock = self._file_lock(f"environment-{environment.name}", shared=True, blocking=False)
                with lock:
                    manifest = json.loads((environment / "manifest.json").read_text(encoding="utf-8"))
                    for package in manifest.get("packages", []):
                        if not isinstance(package, dict) or _git_source(package) != source:
                            continue
                        name = package.get("name")
                        if not isinstance(name, str) or Path(name).name != name or name in {"", ".", ".."}:
                            continue
                        checkout = environment / "packages" / name
                        if (checkout / ".git").is_dir() and self._git_head(checkout) == source[1]:
                            self._publish_package_source(checkout, cache, source[1], project, progress=progress)
                            return
            except (FileNotFoundError, BlockingIOError, json.JSONDecodeError):
                continue

    def _materialize_git_package(
        self, destination: Path, source: tuple[str, str], project: Path,
        *, progress: AnalysisProgress | None = None,
    ) -> None:
        url, revision = source
        key = self._sha256(self._canonical_json([url, revision]))
        cache = self.package_sources_dir / key
        with self._file_lock(f"package-source-{key}", progress=progress):
            cached = cache.is_dir() and self._git_head(cache) == revision
            if not cached:
                self._remove_tree(cache)
            if (destination / ".git").is_dir() and self._git_head(destination) == revision:
                if not cached:
                    self._publish_package_source(destination, cache, revision, project, progress=progress)
                return
            self._remove_tree(destination)
            if not cached:
                self._seed_package_source(source, cache, project, progress=progress)
            if cache.is_dir():
                if progress:
                    progress.note(f"{destination.name}: Git-кэш, {revision[:12]}")
                self._run(
                    ["git", "clone", "--local", "--no-hardlinks", str(cache), str(destination)],
                    project, progress=progress,
                )
                self._run(
                    ["git", "-C", str(destination), "remote", "set-url", "origin", url],
                    project, progress=progress,
                )
            else:
                if progress:
                    progress.note(f"{destination.name}: загрузка Git, {revision[:12]}")
                self._run(["git", "init", str(destination)], project, progress=progress)
                self._run(
                    ["git", "-C", str(destination), "remote", "add", "origin", url],
                    project, progress=progress,
                )
                self._run(
                    ["git", "-C", str(destination), "fetch", *(["--progress"] if progress else []),
                     "--depth", "1", "origin", revision],
                    project, progress=progress,
                )
                self._run(
                    ["git", "-C", str(destination), "checkout", "--detach", "FETCH_HEAD"],
                    project, progress=progress,
                )
            if self._git_head(destination) != revision:
                raise PipelineError(
                    f"{destination.name}: checkout does not match the locked commit in lake-manifest.json"
                )
            if not cache.is_dir():
                self._publish_package_source(destination, cache, revision, project, progress=progress)

    def _materialize_locked_packages(
        self, project: Path, manifest: dict, *, progress: AnalysisProgress | None = None,
    ) -> Path:
        package_dir = self._package_dir(project, manifest)
        package_dir.mkdir(parents=True, exist_ok=True)
        for package in manifest.get("packages", []):
            if not isinstance(package, dict) or not package.get("name"):
                raise PipelineError("Некорректная запись зависимости в lake-manifest.json")
            name = str(package["name"])
            if Path(name).name != name or name in {".", ".."} or Path(name).is_absolute():
                raise PipelineError(f"Недопустимое имя Lake dependency: {name!r}")
            destination = package_dir / name
            source = _git_source(package)
            if source is None:
                raise PipelineError(
                    f"Зависимость {name} не является закреплённым Git-пакетом; "
                    "этот вид Lake dependency пока нельзя безопасно разделить."
                )
            url, revision = source
            if not re.fullmatch(r"[0-9a-fA-F]{40}|[0-9a-fA-F]{64}", revision):
                raise PipelineError(f"{name}: lake-manifest.json не задаёт точный commit SHA")
            parsed = urlparse(url)
            if not (parsed.scheme in {"https", "http", "ssh", "git"} or url.startswith("git@")):
                raise PipelineError(f"{name}: unsupported git source in Lake manifest")
            self._materialize_git_package(destination, source, project, progress=progress)
        return package_dir

    def _find_invalid_lakefile(
        self, project: Path, manifest: dict, packages: Path,
    ) -> str | None:
        configs: list[tuple[Path, str | None]] = [(project, None)]
        for package in manifest.get("packages", []):
            source = package.get("source")
            source = source if isinstance(source, dict) else package
            checkout = (packages / package["name"]).resolve()
            package_root = (checkout / (source.get("subDir") or ".")).resolve()
            if not package_root.is_relative_to(checkout):
                continue
            config_file = package.get("configFile")
            if config_file and not (package_root / config_file).resolve().is_relative_to(package_root):
                continue
            configs.append((package_root, config_file))

        deadline = time.monotonic() + min(60, self.command_timeout)
        with TemporaryDirectory(prefix="lake-config-") as directory:
            for i, (package_root, config_file) in enumerate(configs):
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    break
                options = [f"--dir={package_root}"]
                if config_file:
                    options.append(f"--file={config_file}")
                try:
                    self._run(
                        [settings.lake_executable, "-R", *options, "translate-config", "toml",
                         str(Path(directory) / f"{i}.toml")],
                        project, timeout=min(10, max(1, int(remaining))),
                    )
                except PipelineError as exc:
                    if _missing_lake_package(exc) or "package configuration has errors" in str(exc):
                        if config_file is None:
                            config_file = "lakefile.lean" if (package_root / "lakefile.lean").is_file() else "lakefile.toml"
                        return f"{package_root / config_file}\n{exc}"
        return None

    def _build_environment(
        self,
        project: Path,
        fingerprint: str,
        manifest: dict,
        toolchain: str,
        mathlib_revision: str | None,
        payload: dict,
        *,
        progress: AnalysisProgress | None = None,
    ) -> Path:
        environment = self.environments_dir / fingerprint
        staging = self.environments_dir / f".{fingerprint}.{uuid.uuid4().hex}.tmp"
        cache_warning: str | None = None
        try:
            staging.mkdir(parents=True)
            if progress:
                progress.stage("lean_dependencies", "Подготовка исходников зависимостей Lake")
            package_source = self._materialize_locked_packages(project, manifest, progress=progress)
            if mathlib_revision:
                if progress:
                    progress.stage("mathlib_cache", "Скачивание готовых артефактов Mathlib")
                try:
                    with self._file_lock("mathlib-cache-download", progress=progress):
                        self._cache_get(project, progress=progress)
                except PipelineError as exc:
                    detail = str(exc)
                    if _missing_lake_package(exc) or "package configuration has errors" in detail:
                        invalid_file = self._find_invalid_lakefile(project, manifest, package_source)
                        if invalid_file:
                            detail = invalid_file
                        raise PipelineError(
                            f"Lake не смог загрузить конфигурацию проекта или зависимости в {project}. "
                            f"Проверьте объявления package в lakefile.lean или имя пакета в lakefile.toml.\n{detail}"
                        ) from exc
                    cache_warning = str(exc)
            toolchain_lock = self._sha256(toolchain.encode("utf-8"))[:16]
            if progress:
                message = "Кэш Mathlib недоступен. Сборка из исходников" if cache_warning else "Сборка Lake"
                progress.stage("lean_build", message)
            with self._file_lock(f"lake-artifacts-{toolchain_lock}", progress=progress):
                self._run([settings.lake_executable, "build"], project, progress=progress)
            if package_source.is_symlink():
                raise PipelineError("Lake packagesDir unexpectedly became a symlink during preparation")
            if package_source.exists():
                shutil.copytree(package_source, staging / "packages", symlinks=True)
            else:
                (staging / "packages").mkdir()
            self._make_readonly(staging / "packages")

            stored_manifest = staging / "manifest.json"
            stored_manifest.write_bytes(self._canonical_json(manifest) + b"\n")
            metadata = {
                "status": "ready",
                "fingerprint": fingerprint,
                "toolchain": toolchain,
                "mathlib_revision": mathlib_revision,
                "manifest_sha256": self._sha256(self._canonical_json(manifest)),
                "dependency_fingerprint": payload,
                "created_at": self._now(),
                "mathlib_cache_warning": cache_warning,
                "packages": [
                    {"name": package.get("name"), "rev": package.get("rev")}
                    for package in manifest.get("packages", [])
                    if isinstance(package, dict)
                ],
            }
            (staging / "metadata.json").write_text(
                json.dumps(metadata, ensure_ascii=False, indent=2) + "\n",
                encoding="utf-8",
            )
            build_dir = staging / "build"
            build_dir.mkdir()
            (build_dir / "metadata.json").write_text(
                json.dumps({
                    "status": "built",
                    "toolchain": toolchain,
                    "completed_at": self._now(),
                    "artifacts": "packages/*/.lake/build and LAKE_ARTIFACT_CACHE",
                }, ensure_ascii=False, indent=2) + "\n",
                encoding="utf-8",
            )
            if not self._verify_environment(staging, fingerprint, manifest):
                raise PipelineError("Shared Lean environment failed its integrity check")
            os.replace(staging, environment)
            return environment
        except Exception:
            self._remove_tree(staging)
            raise

    def prepare(
        self, source: Path, workspace: Path, *, progress: AnalysisProgress | None = None,
    ) -> LeanEnvironment:
        source = source.resolve()
        workspace = workspace.resolve()
        workspace.mkdir(parents=True, exist_ok=True)
        project = workspace / "project"
        if project.exists():
            self._remove_tree(project)
        is_file, standalone = self._prepare_project_copy(source, project)
        imports = self._source_imports(project)
        if standalone:
            self._write_synthetic_lakefile(project, imports)

        toolchain_path = project / "lean-toolchain"
        if toolchain_path.is_file():
            toolchain = toolchain_path.read_text(encoding="utf-8").strip()
            if not toolchain:
                raise PipelineError("Файл lean-toolchain пуст")
        else:
            toolchain = settings.standalone_lean_toolchain
            toolchain_path.write_text(toolchain + "\n", encoding="utf-8")
        if not toolchain:
            raise PipelineError("Не удалось определить Lean toolchain")
        if progress:
            progress.stage("lean_toolchain", f"Проверка и установка Lean: {toolchain}")
        self._ensure_toolchain(toolchain, progress=progress)

        if progress:
            message = (
                "Проверка зависимостей Lake, включая исходники Mathlib"
                if any(_is_mathlib_module(name) for name in imports)
                else "Проверка и загрузка зависимостей Lake"
            )
            progress.stage("lean_dependencies", message)
        manifest = self._resolve_manifest(
            project, toolchain, generated_standalone=standalone or is_file, progress=progress,
        )
        has_mathlib = any(
            isinstance(package, dict) and package.get("name") == "mathlib"
            for package in manifest.get("packages", [])
        )
        if self._has_mathlib_import(project) and not has_mathlib:
            raise PipelineError(
                "В Lean-файле используется Mathlib, но manifest не закрепляет пакет mathlib. "
                "Для одиночного файла задайте STANDALONE_MATHLIB_REVISION."
            )

        fingerprint, mathlib_revision, payload = self._fingerprint(toolchain, manifest)
        environment = self.environments_dir / fingerprint
        with self._file_lock(f"environment-{fingerprint}", progress=progress):
            for stale in self.environments_dir.glob(f".{fingerprint}.*.tmp"):
                self._remove_tree(stale)
            if not self._verify_environment(environment, fingerprint, manifest):
                if environment.exists():
                    self._remove_tree(environment)
                self._build_environment(
                    project, fingerprint, manifest, toolchain, mathlib_revision, payload,
                    progress=progress,
                )
            else:
                # Another project can need modules absent from the shared snapshot.
                project_packages = self._package_dir(project, manifest)
                if project_packages.exists() or project_packages.is_symlink():
                    raise PipelineError(
                        f"Обнаружен неожиданный packagesDir в изолированном workspace: {project_packages}"
                    )
                if progress:
                    progress.note("Подготовка локальной копии пакетов и артефактов Lake")
                shutil.copytree(environment / "packages", project_packages, symlinks=True)
                self._make_writable(project_packages)
            last_used = environment / ".last_used"
            last_used.touch()

        metadata = json.loads(
            (environment / "metadata.json").read_text(encoding="utf-8")
        )
        return LeanEnvironment(
            fingerprint=fingerprint,
            root=environment,
            project_dir=project,
            toolchain=toolchain,
            mathlib_revision=mathlib_revision,
            manifest=manifest,
            mathlib_cache_warning=metadata.get("mathlib_cache_warning"),
        )

    @contextmanager
    def lease(self, environment: LeanEnvironment) -> Iterator[None]:
        with self._file_lock(f"environment-{environment.fingerprint}", shared=True):
            if not environment.root.is_dir():
                raise PipelineError("Shared Lean environment disappeared before use")
            (environment.root / ".last_used").touch()
            yield

    def collect_garbage(self, retention_days: int, *, now: float | None = None) -> list[str]:
        if retention_days < 0:
            raise ValueError("retention_days must be non-negative")
        if retention_days == 0:
            return []
        cutoff = (time.time() if now is None else now) - retention_days * 86400
        removed: list[str] = []
        for environment in sorted(self.environments_dir.iterdir()):
            if not environment.is_dir() or environment.name.startswith("."):
                continue
            key = environment.name
            lock_path = self.locks_dir / f"environment-{key}.lock"
            descriptor = os.open(lock_path, os.O_CREAT | os.O_RDWR, 0o600)
            try:
                try:
                    fcntl.flock(descriptor, fcntl.LOCK_EX | fcntl.LOCK_NB)
                except BlockingIOError:
                    continue
                last_used = environment / ".last_used"
                used_at = last_used.stat().st_mtime if last_used.exists() else environment.stat().st_mtime
                if used_at < cutoff:
                    self._remove_tree(environment)
                    removed.append(key)
            finally:
                try:
                    fcntl.flock(descriptor, fcntl.LOCK_UN)
                finally:
                    os.close(descriptor)
        return removed

    @staticmethod
    def _now() -> str:
        return datetime.now(timezone.utc).isoformat()


def main() -> None:
    import argparse

    parser = argparse.ArgumentParser(description="Collect unused shared Lean environments")
    parser.add_argument(
        "--older-than-days",
        type=int,
        default=settings.lean_environment_retention_days,
    )
    args = parser.parse_args()
    manager = LeanEnvironmentManager()
    removed = manager.collect_garbage(args.older_than_days)
    print(json.dumps({"removed": removed}, ensure_ascii=False))


if __name__ == "__main__":
    main()
