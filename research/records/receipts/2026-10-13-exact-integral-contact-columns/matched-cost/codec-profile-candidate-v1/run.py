#!/usr/bin/env python3
"""Parent-lane-only, one-shot execution. Never record the private input path."""
from pathlib import Path
import hashlib
import json
import subprocess
import sys
import time

here = Path(__file__).resolve().parent
if len(sys.argv) != 4:
    raise SystemExit("usage: run.py RAW_S16_PATH FRAGMENT_OFFSET_SAMPLES THREADS")
source = json.loads((here / "SOURCE.json").read_text())
for name, expected in source["files_sha256"].items():
    if hashlib.sha256((here / name).read_bytes()).hexdigest() != expected:
        raise SystemExit("error private harness changed after its source declaration")
snapshot = here.parent / "integral-codec-v20"
manifest_bytes = (snapshot / "PIN.json").read_bytes()
if hashlib.sha256(manifest_bytes).hexdigest() != source["library_source_manifest_sha256"]:
    raise SystemExit("error accepted source manifest changed")
manifest = json.loads(manifest_bytes)
for rel, expected in manifest["source"].items():
    if rel.startswith("crates/holonics/src/") or rel in ("Cargo.toml", "Cargo.lock", "crates/holonics/Cargo.toml"):
        if hashlib.sha256((snapshot / "source" / rel).read_bytes()).hexdigest() != expected:
            raise SystemExit("error accepted library source changed")
binary = Path("<producer-worktree>/.local/target-release/release/codec-profile-candidate")
if not binary.is_file():
    raise SystemExit("error parent must build the declared release binary first")
log = here / "CALIBRATION.log"
result_file = here / "RESULT.json"
if log.exists() or result_file.exists():
    raise SystemExit("error previous receipt exists; preserve it and declare another source/workload loop")
offset = int(sys.argv[2])
threads = int(sys.argv[3])
if offset < 0 or threads <= 0:
    raise SystemExit("error declared input offset/thread budget invalid")
start = time.monotonic_ns()
with log.open("xb") as output:
    process = subprocess.run(
        ["timeout", "--signal=TERM", "--kill-after=5s", "300s", str(binary), sys.argv[1], str(offset), str(threads)],
        stdout=output, stderr=subprocess.STDOUT, check=False, env={**__import__("os").environ,"HOLONICS_EQUALITY_FILE":str(here/"EQUALITY.private.bin")},
    )
wall = time.monotonic_ns() - start
result = {
    "source_pin": source["source_pin"],
    "accepted_library_manifest_sha256": source["library_source_manifest_sha256"],
    "harness_source_sha256": source["files_sha256"]["profile.rs"],
    "binary_sha256": hashlib.sha256(binary.read_bytes()).hexdigest(),
    "cargo_lock_sha256": hashlib.sha256((here / "Cargo.lock").read_bytes()).hexdigest(),
    "deadline_ms": 300000, "reservation_bytes": 8589934592,
    "reservation_scope": "Parent must reserve/enforce in the shared native lane; this wrapper does not create a cgroup.",
    "allocation_model_extra_bytes": 307606528,
    "samples_requested": 64, "fragment_offset_samples": offset, "threads": threads,
    "exit": process.returncode, "wall_ns": wall,
    "status": "complete" if process.returncode == 0 else "incomplete" if process.returncode in (2,124,137,143) else "refused_or_failed",
    "log_sha256": hashlib.sha256(log.read_bytes()).hexdigest(),
    "scope": "Finite blind apparatus cost; no observed counterpart, comparison, material publication, or useful-learning claim.",
}
result_file.write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, sort_keys=True))
raise SystemExit(process.returncode)
