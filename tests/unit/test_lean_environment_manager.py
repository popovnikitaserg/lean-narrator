from __future__ import annotations

import json
import os
import shutil
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import pytest

from app.core.exceptions import PipelineError
from app.core.config import settings
from app.services.analysis_progress import AnalysisProgress
from app.services.lean_environment_manager import LeanEnvironmentManager


TOOLCHAIN = "leanprover/lean4:v4.34.1"
REV_A = "a" * 40
REV_B = "b" * 40
REV_C = "c" * 40


def write_project(
    root: Path,
    *,
    toolchain: str = TOOLCHAIN,
    mathlib_revision: str = REV_A,
    project_name: str = "first",
) -> Path:
    root.mkdir(parents=True)
    (root / "lean-toolchain").write_text(toolchain + "\n", encoding="utf-8")
    (root / "lakefile.lean").write_text(
        "import Lake\nopen Lake DSL\npackage sample\n",
        encoding="utf-8",
    )
    (root / "Main.lean").write_text(
        "import Mathlib.Data.Nat.Basic\ntheorem sample : True := by trivial\n",
        encoding="utf-8",
    )
    manifest = {
        "version": "1.3.0",
        "packagesDir": ".lake/packages",
        "packages": [{
            "name": "mathlib",
            "rev": mathlib_revision,
            "type": "git",
            "url": "https://github.com/leanprover-community/mathlib4.git",
        }],
        "name": project_name,
        "lakeDir": ".lake",
        "fixedToolchain": False,
    }
    (root / "lake-manifest.json").write_text(
        json.dumps(manifest), encoding="utf-8"
    )
    return root


def manager_with_fake_lake(shared: Path, monkeypatch, *, fail_build: bool = False):
    manager = LeanEnvironmentManager(shared, command_timeout=5)
    monkeypatch.setattr(manager, "_ensure_toolchain", lambda _toolchain, **_kwargs: None)
    calls: list[list[str]] = []
    lock = threading.Lock()

    def run(command, cwd, timeout=None, *, progress=None):
        with lock:
            calls.append(list(command))
        if command[1:4] == ["exe", "cache", "get"]:
            time.sleep(0.02)
            return "cache fetched"
        if command[0] == "git":
            if command[1] == "init":
                (Path(command[2]) / ".git").mkdir(parents=True, exist_ok=True)
            elif command[1] == "clone":
                source, destination = map(Path, command[-2:])
                destination.mkdir()
                if "--bare" not in command:
                    (destination / ".git").mkdir()
                (destination / ".locked-rev").write_text(
                    (source / ".locked-rev").read_text(encoding="utf-8"), encoding="utf-8",
                )
            elif "fetch" in command:
                package_dir = Path(command[2])
                (package_dir / ".locked-rev").write_text(command[-1], encoding="utf-8")
            return "git operation ok"
        if command[-1] == "build":
            if fail_build:
                raise PipelineError("simulated build failure")
            package_dir = manager._package_dir(cwd, json.loads(
                (cwd / "lake-manifest.json").read_text(encoding="utf-8")
            ))
            package_dir.mkdir(parents=True, exist_ok=True)
            (package_dir / "mathlib").mkdir(exist_ok=True)
            (package_dir / "mathlib" / "Mathlib.lean").write_text("-- shared\n")
            return "build ok"
        if command[-1] == "update":
            lakefile = (cwd / "lakefile.lean").read_text(encoding="utf-8")
            packages = []
            if "require mathlib" in lakefile:
                packages.append({
                    "name": "mathlib",
                    "rev": REV_C,
                    "type": "git",
                    "url": "https://github.com/leanprover-community/mathlib4.git",
                })
            (cwd / "lake-manifest.json").write_text(
                json.dumps({
                    "version": "1.3.0",
                    "packagesDir": ".lake/packages",
                    "packages": packages,
                    "name": "leanNarratorWorkspace",
                    "lakeDir": ".lake",
                    "fixedToolchain": False,
                }),
                encoding="utf-8",
            )
            return "update ok"
        return "update ok"

    monkeypatch.setattr(manager, "_run", run)
    monkeypatch.setattr(
        manager,
        "_git_head",
        lambda package: (
            (package / ".locked-rev").read_text(encoding="utf-8")
            if (package / ".locked-rev").is_file()
            else None
        ),
    )
    return manager, calls


def count_calls(calls: list[list[str]], suffix: list[str]) -> int:
    return sum(command[-len(suffix):] == suffix for command in calls)


def test_finds_elan_outside_server_path(tmp_path, monkeypatch):
    bin_dir = tmp_path / "home" / ".elan" / "bin"
    bin_dir.mkdir(parents=True)
    elan = bin_dir / "elan"
    elan.touch(mode=0o755)
    monkeypatch.setenv("HOME", str(tmp_path / "home"))
    monkeypatch.setenv("PATH", str(tmp_path / "empty-path"))
    monkeypatch.delenv("ELAN_HOME", raising=False)
    monkeypatch.setattr(settings, "elan_executable", "elan")
    manager = LeanEnvironmentManager(tmp_path / "shared")

    assert manager._find_elan() == str(elan)
    env = manager.runtime_env()
    assert str(bin_dir) in env["PATH"].split(os.pathsep)
    assert env["ELAN_HOME"] == str(manager.shared_root)

    monkeypatch.setattr(settings, "elan_executable", "~/.elan/bin/elan")
    assert manager._find_elan() == str(elan)
    monkeypatch.setattr(settings, "elan_executable", str(tmp_path / "wrong-elan"))
    assert manager._find_elan() is None


def test_synthetic_project_detects_public_mathlib_imports(tmp_path, monkeypatch):
    manager, calls = manager_with_fake_lake(tmp_path / "shared", monkeypatch)
    project = tmp_path / "project"
    project.mkdir()
    (project / "Puncture.lean").write_text(
        "module\n\npublic import Mathlib.Data.Nat.Basic\n"
        "public meta import Mathlib.Tactic\nimport all Lean\n",
        encoding="utf-8",
    )

    imports = manager._source_imports(project)
    assert imports == ["Lean", "Mathlib.Data.Nat.Basic", "Mathlib.Tactic"]
    assert manager._has_mathlib_import(project)
    manager._write_synthetic_lakefile(project, imports)
    assert "require mathlib from git" in (project / "lakefile.lean").read_text(encoding="utf-8")
    manager._cache_get(project)
    assert count_calls(calls, ["exe", "cache", "get", "Mathlib.Data.Nat.Basic", "Mathlib.Tactic"]) == 1


def test_same_mathlib_environment_is_prepared_once_and_reused(tmp_path, monkeypatch):
    manager, calls = manager_with_fake_lake(tmp_path / "shared", monkeypatch)
    first = write_project(tmp_path / "src-a", project_name="alpha")
    second = write_project(tmp_path / "src-b", project_name="beta")

    environment_a = manager.prepare(first, tmp_path / "job-a")
    environment_b = manager.prepare(second, tmp_path / "job-b")

    assert environment_a.fingerprint == environment_b.fingerprint
    assert count_calls(calls, ["exe", "cache", "get", "Mathlib.Data.Nat.Basic"]) == 1
    assert count_calls(calls, ["build"]) == 1
    assert count_calls(calls, ["fetch", "--depth", "1", "origin", REV_A]) == 1
    packages_a = environment_a.project_dir / ".lake/packages"
    packages_b = environment_b.project_dir / ".lake/packages"
    cached = environment_a.root / "packages"
    for packages in (packages_a, packages_b):
        assert not packages.is_symlink()
        assert (packages / "mathlib/Mathlib.lean").read_text() == "-- shared\n"

    rebuilt = packages_b / "mathlib/.lake/build/ir/Mathlib/Util/New.setup.json"
    rebuilt.parent.mkdir(parents=True)
    rebuilt.write_text("{}")
    (packages_b / "mathlib/Mathlib.lean").write_text("-- changed\n")
    assert (cached / "mathlib/Mathlib.lean").read_text() == "-- shared\n"
    assert (packages_a / "mathlib/Mathlib.lean").read_text() == "-- shared\n"
    assert not (cached / rebuilt.relative_to(packages_b)).exists()


def test_different_mathlib_revisions_create_distinct_environments(tmp_path, monkeypatch):
    manager, _calls = manager_with_fake_lake(tmp_path / "shared", monkeypatch)
    first = manager.prepare(
        write_project(tmp_path / "src-a", mathlib_revision=REV_A),
        tmp_path / "job-a",
    )
    second = manager.prepare(
        write_project(tmp_path / "src-b", mathlib_revision=REV_B),
        tmp_path / "job-b",
    )
    assert first.fingerprint != second.fingerprint
    assert first.root != second.root


def test_cold_environment_reports_first_run_stages(tmp_path, monkeypatch):
    manager, _ = manager_with_fake_lake(tmp_path / "shared", monkeypatch)
    source = write_project(tmp_path / "source")
    stages = []
    progress = AnalysisProgress(tmp_path / "commands.log", lambda stage, _: stages.append(stage))
    manager.prepare(source, tmp_path / "job", progress=progress)
    assert stages == [
        "lean_toolchain", "lean_dependencies", "lean_dependencies", "mathlib_cache", "lean_build",
    ]


@pytest.mark.parametrize("reconfigured", [True, False])
def test_missing_package_reconfigures_lake_before_build(tmp_path, monkeypatch, reconfigured):
    manager, calls = manager_with_fake_lake(tmp_path / "shared", monkeypatch)
    original_run = manager._run
    attempts = []

    def run(command, project, **options):
        if "translate-config" in command:
            if any(option.endswith("/packages/mathlib") for option in command):
                raise PipelineError("error: configuration file is missing a `package` declaration")
            return ""
        if "cache" in command:
            attempts.append(command)
            if len(attempts) == 1 or not reconfigured:
                raise PipelineError("error: configuration file is missing a `package` declaration")
            return "cache fetched"
        return original_run(command, project, **options)

    monkeypatch.setattr(manager, "_run", run)
    source = write_project(tmp_path / "source")
    if reconfigured:
        environment = manager.prepare(source, tmp_path / "job")
        assert environment.mathlib_cache_warning is None
        assert count_calls(calls, ["build"]) == 1
    else:
        with pytest.raises(PipelineError, match=r"packages/mathlib/lakefile.toml"):
            manager.prepare(source, tmp_path / "job")
        assert count_calls(calls, ["build"]) == 0

    assert len(attempts) == 2
    first, second = attempts
    assert second == [first[0], "-R", *first[1:]]


@pytest.mark.parametrize("from_legacy_environment", [False, True])
def test_git_sources_reused_across_different_manifests(tmp_path, monkeypatch, from_legacy_environment):
    manager, calls = manager_with_fake_lake(tmp_path / "shared", monkeypatch)
    first = manager.prepare(write_project(tmp_path / "first"), tmp_path / "job-a")
    if from_legacy_environment:
        for cache in manager.package_sources_dir.iterdir():
            manager._remove_tree(cache)

    source = write_project(tmp_path / "second")
    lockfile = source / "lake-manifest.json"
    manifest = json.loads(lockfile.read_text())
    manifest["packages"].append({
        "name": "Other", "type": "git", "url": "https://example.invalid/other.git", "rev": REV_A,
    })
    lockfile.write_text(json.dumps(manifest), encoding="utf-8")
    second = manager.prepare(source, tmp_path / "job-b")

    assert first.fingerprint != second.fingerprint
    assert second.manifest == manifest
    fetches = [cmd for cmd in calls if "fetch" in cmd]
    assert len(fetches) == 2
    assert Path(fetches[-1][2]).name == "Other"
    assert manager._git_head(second.root / "packages" / "mathlib") == REV_A
    assert manager._git_head(second.root / "packages" / "Other") == REV_A


def test_different_toolchains_create_distinct_environments(tmp_path, monkeypatch):
    manager, _calls = manager_with_fake_lake(tmp_path / "shared", monkeypatch)
    first = manager.prepare(write_project(tmp_path / "src-a"), tmp_path / "job-a")
    second = manager.prepare(
        write_project(tmp_path / "src-b", toolchain="leanprover/lean4:v4.36.0"),
        tmp_path / "job-b",
    )
    assert first.fingerprint != second.fingerprint


def test_concurrent_equal_requests_only_prepare_once(tmp_path, monkeypatch):
    manager, calls = manager_with_fake_lake(tmp_path / "shared", monkeypatch)
    source_a = write_project(tmp_path / "src-a", project_name="alpha")
    source_b = write_project(tmp_path / "src-b", project_name="beta")

    with ThreadPoolExecutor(max_workers=2) as pool:
        results = list(pool.map(
            lambda args: manager.prepare(*args),
            [(source_a, tmp_path / "job-a"), (source_b, tmp_path / "job-b")],
        ))

    assert results[0].fingerprint == results[1].fingerprint
    assert count_calls(calls, ["exe", "cache", "get", "Mathlib.Data.Nat.Basic"]) == 1
    assert count_calls(calls, ["build"]) == 1
    assert count_calls(calls, ["fetch", "--depth", "1", "origin", REV_A]) == 1


def test_environment_survives_manager_restart_and_workspace_removal(tmp_path, monkeypatch):
    first_manager, calls = manager_with_fake_lake(tmp_path / "shared", monkeypatch)
    source = write_project(tmp_path / "src")
    first = first_manager.prepare(source, tmp_path / "job")
    shutil.rmtree(tmp_path / "job")

    restarted, _ = manager_with_fake_lake(tmp_path / "shared", monkeypatch)
    second = restarted.prepare(source, tmp_path / "job-after-restart")

    assert second.root == first.root
    assert second.root.is_dir()
    assert count_calls(calls, ["exe", "cache", "get", "Mathlib.Data.Nat.Basic"]) == 1


def test_failed_build_does_not_publish_partial_environment(tmp_path, monkeypatch):
    manager, _calls = manager_with_fake_lake(
        tmp_path / "shared", monkeypatch, fail_build=True
    )
    source = write_project(tmp_path / "src")

    with pytest.raises(PipelineError, match="simulated build failure"):
        manager.prepare(source, tmp_path / "job")

    assert not list(manager.environments_dir.glob("*"))
    assert len(list(manager.package_sources_dir.iterdir())) == 1


def test_gc_preserves_active_environment_then_removes_expired_one(tmp_path, monkeypatch):
    manager, _calls = manager_with_fake_lake(tmp_path / "shared", monkeypatch)
    environment = manager.prepare(
        write_project(tmp_path / "src"), tmp_path / "job"
    )
    (environment.root / ".last_used").touch()
    old_time = time.time() - 3 * 86400
    (environment.root / ".last_used").touch()
    os.utime(environment.root / ".last_used", (old_time, old_time))

    with manager.lease(environment):
        assert manager.collect_garbage(1) == []
        assert environment.root.is_dir()

    os.utime(environment.root / ".last_used", (old_time, old_time))
    assert manager.collect_garbage(1) == [environment.fingerprint]
    assert not environment.root.exists()


def test_invalid_environment_is_rebuilt_from_locked_dependencies(tmp_path, monkeypatch):
    manager, calls = manager_with_fake_lake(tmp_path / "shared", monkeypatch)
    source = write_project(tmp_path / "src")
    prepared = manager.prepare(source, tmp_path / "job-a")
    manager._make_writable(prepared.root / "packages")
    shutil.rmtree(prepared.root / "packages" / "mathlib")

    repaired = manager.prepare(source, tmp_path / "job-b")

    assert repaired.root == prepared.root
    assert (repaired.root / "packages" / "mathlib").is_dir()
    assert count_calls(calls, ["exe", "cache", "get", "Mathlib.Data.Nat.Basic"]) == 2
    assert count_calls(calls, ["build"]) == 2


def test_standalone_mathlib_uses_configured_pinned_revision(tmp_path, monkeypatch):
    import app.services.lean_environment_manager as module

    monkeypatch.setattr(module.settings, "standalone_mathlib_revision", "v4.34.1")
    manager, _calls = manager_with_fake_lake(tmp_path / "shared", monkeypatch)
    lean_file = tmp_path / "Standalone.lean"
    lean_file.write_text("import Mathlib.Data.Nat.Basic\n", encoding="utf-8")

    prepared = manager.prepare(lean_file, tmp_path / "standalone-job")
    lakefile = (prepared.project_dir / "lakefile.lean").read_text(encoding="utf-8")
    assert '  @ "v4.34.1"' in lakefile
    assert prepared.mathlib_revision == REV_C
