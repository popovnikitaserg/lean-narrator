from __future__ import annotations

import json
import subprocess
from contextlib import nullcontext
from pathlib import Path
from types import SimpleNamespace

import pytest

from app.core.config import settings
from app.core.exceptions import PipelineError
from app.services.lean_analyzer import LeanAnalyzerAdapter


def _adapter_with_fake_reader(monkeypatch, tmp_path: Path, status: str, build_log: str):
    out = tmp_path / "graphs"
    run_dir = out / "project-test"
    reports = run_dir / "reports"
    reports.mkdir(parents=True)
    (run_dir / "run_manifest.json").write_text(
        json.dumps({"status": status}), encoding="utf-8"
    )
    (reports / "build.log").write_text(build_log, encoding="utf-8")

    environment = SimpleNamespace(
        project_dir=tmp_path / "prepared-project",
        fingerprint="fingerprint",
        toolchain="leanprover/lean4:v4.34.1",
        mathlib_revision="revision",
        mathlib_cache_warning=None,
    )
    adapter = object.__new__(LeanAnalyzerAdapter)
    adapter.environments = SimpleNamespace(
        prepare=lambda *_args, **_kwargs: environment,
        lease=lambda _environment: nullcontext(),
        runtime_env=lambda: {},
    )
    commands = []
    timeouts = []

    def fake_run(command, **_kwargs):
        commands.append(command)
        timeouts.append(_kwargs["timeout"])
        return SimpleNamespace(returncode=0, stdout="", stderr="")

    monkeypatch.setattr("app.services.lean_analyzer.subprocess.run", fake_run)
    return adapter, out, commands, timeouts


def test_analyze_project_reports_build_status_and_build_log(monkeypatch, tmp_path):
    adapter, out, _commands, _timeouts = _adapter_with_fake_reader(
        monkeypatch, tmp_path, "build_failed", "timeout after 300s\nexit_code=124"
    )

    with pytest.raises(PipelineError) as error:
        adapter.analyze_project(tmp_path / "source", out)

    assert "status: build_failed" in str(error.value)
    assert "timeout after 300s" in str(error.value)


def test_analyze_project_accepts_successful_build(monkeypatch, tmp_path):
    monkeypatch.setattr(settings, "job_timeout", 1200)
    monkeypatch.setattr(settings, "lean_reader_timeout", 7200)
    adapter, out, commands, timeouts = _adapter_with_fake_reader(
        monkeypatch, tmp_path, "built", ""
    )

    result = adapter.analyze_project(tmp_path / "source", out)

    assert result["manifest"]["status"] == "built"
    assert result["run_dir"] == out / "project-test"
    assert commands[0][commands[0].index("--timeout-module") + 1] == "1200"
    assert timeouts == [7200]


def test_analyze_project_reports_total_reader_timeout(monkeypatch, tmp_path):
    monkeypatch.setattr(settings, "job_timeout", 1200)
    monkeypatch.setattr(settings, "lean_reader_timeout", 7200)
    adapter, out, _commands, _timeouts = _adapter_with_fake_reader(
        monkeypatch, tmp_path, "built", ""
    )

    def timeout_run(command, **kwargs):
        raise subprocess.TimeoutExpired(command, timeout=kwargs["timeout"])

    monkeypatch.setattr("app.services.lean_analyzer.subprocess.run", timeout_run)

    with pytest.raises(PipelineError, match="7200 с"):
        adapter.analyze_project(tmp_path / "source", out)
