import os
import sys
import time
from concurrent.futures import ThreadPoolExecutor

from app.services.analysis_progress import AnalysisProgress, read_log_tail


def test_command_output_is_visible_before_exit(tmp_path):
    log = tmp_path / "commands.log"
    release = tmp_path / "release"
    progress = AnalysisProgress(log, lambda *_: None)
    child = (
        "import pathlib, sys, time\n"
        "print('downloading')\n"
        "print('stderr progress', file=sys.stderr)\n"
        "while not pathlib.Path(sys.argv[1]).exists(): time.sleep(0.01)\n"
        "print('done')\n"
    )
    with ThreadPoolExecutor() as pool:
        running = pool.submit(
            progress.run, [sys.executable, "-c", child, str(release)],
            cwd=tmp_path, env=os.environ.copy(), timeout=10,
        )
        try:
            deadline = time.monotonic() + 5
            while "stderr progress" not in read_log_tail(log) and time.monotonic() < deadline:
                time.sleep(0.02)
            assert "downloading\nstderr progress" in read_log_tail(log)
            assert not running.done()
        finally:
            release.touch()
        result = running.result(timeout=3)
    assert result.returncode == 0
    assert result.stdout.endswith("done\n")


def test_log_tail_is_bounded_and_removes_terminal_control_codes(tmp_path):
    log = tmp_path / "commands.log"
    log.write_bytes(b"old\n" * 10000 + b"\x1b[31mhttps://user:token@example.org/repo\x1b[0m\r100%\n")
    output = read_log_tail(log)
    assert len(output) <= 16 * 1024
    assert output.endswith("https://example.org/repo\n100%\n")
    assert "\x1b" not in output
