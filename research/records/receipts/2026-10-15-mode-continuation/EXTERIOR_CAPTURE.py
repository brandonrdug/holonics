"""Exterior custody for the native mode-current test. Does not launch a job.

The sole compiler runner launches its source-bound binary with stdin/stdout
pipes, --ignored --exact --nocapture --test-threads=1, and its own immutable
resource/deadline guards. Call collect(child, capture_dir, raw_log). All file
operations stay outside HNN. The returned bytes always come from a synced file.
"""
from pathlib import Path
import hashlib
import json
import os
import re


BEGIN = re.compile(rb"mode_state_begin unit=(\d+) label=([a-z]+) bytes=(\d+) residue=(\d+)\n$")


def residue(payload):
    # Same exact native text_residue law, not a new checksum or float chart.
    p = (1 << 127) - 1
    r = 0
    for byte in payload:
        r = (r * 256 + byte) % p
    return r


def sync_replace(destination, payload):
    temporary = destination.with_suffix(destination.suffix + ".pending")
    with temporary.open("xb") as handle:
        handle.write(payload)
        handle.flush()
        os.fsync(handle.fileno())
    os.replace(temporary, destination)
    directory = os.open(destination.parent, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(directory)
    finally:
        os.close(directory)


def collect(child, capture_dir, raw_log):
    """Read until child EOF; exterior timeout belongs to the launching runner.

    Each accepted frame is synced, reread and hashed before its native ACK
    response. A partial frame never gets an ACK. All raw output remains private.
    The caller records exit/deadline/RSS/source/binary and does not infer a pass
    from frames alone. No process, source, or numerical parameters are changed.
    """
    directory = Path(capture_dir)
    directory.mkdir(exist_ok=True)
    assert not any(directory.iterdir()), "fresh compiler-owned capture directory"
    parent = os.open(directory.parent, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(parent)
    finally:
        os.close(parent)
    frames = []
    observations = []
    with Path(raw_log).open("xb") as log:
        while True:
            line = child.stdout.readline()
            if not line:
                break
            log.write(line)
            marker = line.find(b"mode_state_begin ")
            match = BEGIN.fullmatch(line[marker:]) if marker >= 0 else None
            if match:
                unit, label, size, check = match.groups()
                unit, size, check = int(unit), int(size), int(check)
                label = label.decode("ascii")
                assert label in {"prebirth", "ordinary", "born"}
                payload = child.stdout.read(size)
                ending = child.stdout.readline()
                log.write(payload)
                log.write(ending)
                log.flush()
                assert len(payload) == size, "incomplete native current frame"
                assert payload.endswith(b"\n"), "native codec ends at its exact LF"
                assert ending == f"mode_state_end unit={unit} label={label}\n".encode()
                assert residue(payload) == check
                path = directory / f"{label}-unit-{unit:02d}.current"
                assert not path.exists(), "one custody occurrence per actual publication"
                sync_replace(path, payload)
                saved = path.read_bytes()
                assert saved == payload and residue(saved) == check
                frames.append({"unit": unit, "label": label, "path": str(path),
                               "bytes": len(saved), "sha256": hashlib.sha256(saved).hexdigest(),
                               "file_sync": True, "rename": True, "directory_sync": True,
                               "readback_before_ACK": True})
                sync_replace(directory / "CUSTODY.json",
                             (json.dumps({"frames": frames}, indent=2) + "\n").encode())
                child.stdin.write(f"mode_saved unit={unit} label={label} bytes={size} residue={check}\n".encode())
                child.stdin.write(saved)
                child.stdin.flush()
                continue
            text = line.decode("utf-8", "replace")
            at = text.find("mode_continuation ")
            if at >= 0:
                observation = text[at:].rstrip("\n")
                observations.append(observation)
                if observation.startswith(("mode_continuation publication ",
                                           "mode_continuation birth ",
                                           "mode_continuation terminal ")):
                    print(observation, flush=True)
            elif any(term in text for term in ("error", "panic", "Killed", "test result:")):
                print(text.rstrip("\n"), flush=True)
        log.flush()
    return {"frames": frames, "observations": observations,
            "whole_native_frames_private": True,
            "dynamics_or_source_parameters_changed": False}
