import signal
import subprocess
from unittest.mock import Mock, patch

import pytest

from lean2graph.extract.process import run_exporter


def test_timeout_kills_exporter_process_group(tmp_path):
    command = ["lake", "env", "lean", "--run", "PassB.lean", "project", "Main", "Main.lean"]
    process = Mock(pid=321)
    process.wait.side_effect = subprocess.TimeoutExpired(command, 1)
    with (
        (tmp_path / "out").open("w+b") as out,
        (tmp_path / "err").open("w+b") as err,
        patch("lean2graph.extract.process.subprocess.Popen") as popen,
        patch("lean2graph.extract.process.os.killpg") as killpg,
    ):
        popen.return_value.__enter__.return_value = process
        with pytest.raises(subprocess.TimeoutExpired):
            run_exporter(command, cwd=tmp_path, stdout=out, stderr=err, timeout=1)
    assert popen.call_args.kwargs["start_new_session"]
    killpg.assert_called_once_with(321, signal.SIGKILL)
    popen.return_value.__exit__.assert_called_once()
