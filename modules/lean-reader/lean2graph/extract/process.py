import os
import signal
import subprocess
from pathlib import Path
from typing import BinaryIO
from time import monotonic

from lean2graph.logging_utils import log_event


def run_exporter(
    command: list[str], *, cwd: Path, stdout: BinaryIO, stderr: BinaryIO, timeout: int
) -> subprocess.CompletedProcess:
    start = monotonic()
    with subprocess.Popen(
        command, cwd=cwd, stdout=stdout, stderr=stderr, start_new_session=True
    ) as process:
        try:
            returncode = process.wait(timeout=timeout)
        except BaseException:
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            raise
    stderr.seek(0, os.SEEK_END)
    stderr.seek(max(0, stderr.tell() - 4096))
    timing = [
        line.removeprefix("lean2graph timing: ")
        for line in stderr.read().decode("utf-8", errors="replace").splitlines()
        if line.startswith("lean2graph timing: ")
    ]
    log_event(
        "lean_exporter_process_complete",
        project_id=command[-3], module=command[-2], exporter=Path(command[-4]).stem,
        returncode=returncode, elapsed_ms=round((monotonic() - start) * 1000),
        phases=timing[-1] if timing else None,
    )
    return subprocess.CompletedProcess(command, returncode)
