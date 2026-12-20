#!/usr/bin/env -S python3 -I
"""Controls of runs.py's failure lines (host text only; no run is dispatched, read or stopped).

A log line reports a failure when a failure word stands outside the counts that read zero: every FIELD_LAP line prints
next_refused=0, and the watch flagged each lap line of the P8 laps (November 11) until counts at zero were set aside.
A count above zero, an error, a panic, a kill, a traceback and a busy lock still read as failures.
"""
import os
import sys
import fcntl
from types import SimpleNamespace
from unittest.mock import patch

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import runs  # noqa: E402

CASES = {
    "FIELD_LAP lap=1 section=12 own=1.72 next_refused=0 halvings=0 ms=3401": False,
    "FIELD_SECTION refused=00 next_refused=0": False,
    "refused=0 error_count=0.000 panics=0": False,
    "FIELD_LAP lap=1 section=12 next_refused=3": True,
    "next_refused=0.5": True,
    "error: the card refused the field: a sum outgrew its 128-bit carrier": True,
    "thread 'main' panicked at src/lib.rs": True,
    "Killed": True,
    "Traceback (most recent call last):": True,
    "LOCK_BUSY .local/gpu.lock": True,
    "RUN_STOPPED the card's share 38% under half past 300 s 2026-12-15T01:00:00Z": True,
}


def reservations():
    runs.save(dict(name="free",unit="retired",backend="local",cpus=[4]))
    runs.save(dict(name="other",unit="holding",backend="local",cpus=[1,3]))
    with patch.object(runs.subprocess, "check_output", return_value=b'[{"unit":"holding.service"}]') as snapshot:
        assert runs.held_cpus() == {1,3}
        snapshot.assert_called_once()
    opts = SimpleNamespace(gate=True,seconds=1,arms=1,name="next",cores=None,surface="both")
    def contested():
        with (runs.REG/"start.lock").open("a") as other:
            try:
                fcntl.flock(other, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                return {1,3}
        raise AssertionError("selection outside the publication lock")
    with patch.object(os,"sched_getaffinity",return_value={1,3}), patch.object(runs,"held_cpus",contested):
        try:
            runs.cmd_start(opts)
        except SystemExit as e:
            assert e.code == os.EX_TEMPFAIL
        else:
            raise AssertionError("occupied cores assigned")
    assert not list(runs.REG.glob("next.*"))


def main():
    wrong = [(text, want) for text, want in CASES.items() if runs.failure(text) != want]
    assert not wrong, wrong
    # Arms get cores no running arm holds; none when too few are free.
    assert runs.free_cpus(4, {0, 1, 5}, range(12)) == [2, 3, 4, 6]
    assert runs.free_cpus(4, set(range(10)), range(12)) is None
    # A run the sampler stops says so in its output and its log, and its exit file keeps the time where `status` reads it.
    import tempfile
    from pathlib import Path
    with tempfile.TemporaryDirectory() as d:
        runs.REG = Path(d)
        reservations()
        e = {"name": "control", "out": f"{d}/control.out", "log": f"{d}/control.log", "started_epoch": 0, "backend": "local"}
        runs.stopped(e, "the card's share 38% under half past 300 s")
        for path in (e["out"], e["log"]):
            text = Path(path).read_text()
            assert text.startswith("RUN_STOPPED the card's share 38%") and runs.failure(text), text
        ext = (Path(d) / "control.exit").read_text().strip()
        assert ext.startswith("143 ") and "stopped:" in ext and runs.line(e, ("exited", ext, None, [])).startswith("control [local] exited")
    print(f"runs failure lines: {len(CASES)} lines, the controls hold; cores are dealt apart; a stopped run says so")


if __name__ == "__main__":
    main()
