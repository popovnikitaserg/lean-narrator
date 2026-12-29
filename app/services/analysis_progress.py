from __future__ import annotations

import os
import re
import signal
import subprocess
from dataclasses import dataclass
from pathlib import Path
from typing import Callable, Sequence


LOG_NAME = "commands.log"
TAIL_BYTES = 16 * 1024
_ANSI_ESCAPE = re.compile(r"\x1b\[[0-?]*[ -/]*[@-~]")
_URL_USERINFO = re.compile(r"(?i)((?:https?|ssh)://)[^/\s@]+@")


def read_log_tail(path: Path, *, start: int = 0) -> str:
    try:
        with path.open("rb") as file:
            end = file.seek(0, os.SEEK_END)
            file.seek(min(end, max(start, end - TAIL_BYTES)))
            text = file.read(end - file.tell()).decode("utf-8", errors="replace")
    except FileNotFoundError:
        return ""
    text = _ANSI_ESCAPE.sub("", text)
    return _URL_USERINFO.sub(r"\1", text).replace("\r\n", "\n").replace("\r", "\n")


@dataclass(frozen=True)
class AnalysisProgress:
    path: Path
    on_stage: Callable[[str, str], None]

    def note(self, message: str) -> None:
        with self.path.open("ab") as log:
            log.write(f"\n--- {message} ---\n".encode("utf-8"))

    def stage(self, stage: str, message: str) -> None:
        self.note(message)
        self.on_stage(stage, message)

    def run(
        self, command: Sequence[str], *, cwd: Path, env: dict[str, str], timeout: int,
    ) -> subprocess.CompletedProcess:
        with self.path.open("ab", buffering=0) as log:
            offset = log.tell()
            with subprocess.Popen(
                command, cwd=cwd, env={**env, "PYTHONUNBUFFERED": "1"},
                stdout=log, stderr=subprocess.STDOUT, start_new_session=True,
            ) as process:
                try:
                    returncode = process.wait(timeout=timeout)
                except BaseException:
                    try:
                        os.killpg(process.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    raise
        return subprocess.CompletedProcess(
            command, returncode, read_log_tail(self.path, start=offset), "",
        )
