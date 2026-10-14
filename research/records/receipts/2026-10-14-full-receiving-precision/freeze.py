"""Shared source-freeze fixture admission; Gate owns the declared dependency list."""
from pathlib import Path
import hashlib
import subprocess


def admit_gate_fixtures(repository: Path, source: Path, revision: str):
    tool = repository / "tools/gate.sh"
    names = subprocess.check_output(["bash", str(tool), "fixture-paths"], cwd=repository, text=True).splitlines()
    bound = {}
    for name in names:
        relative = Path(name)
        if relative.is_absolute() or ".." in relative.parts:
            raise ValueError("a declared Gate fixture stays inside its source root")
        data = subprocess.check_output(["git", "show", revision + ":" + name], cwd=repository)
        destination = source / relative
        if destination.exists() and destination.read_bytes() != data:
            raise ValueError("a Gate fixture already has foreign bytes: " + name)
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(data)
        bound[name] = {"sha256": hashlib.sha256(data).hexdigest(), "size": len(data), "revision": revision}
    # The corrected preflight is an explicitly owned tooling overlay, separate
    # from the byte-identical Rust source. Subsequent freezes invoke this helper
    # before CONFIG hashes or any compilation, with no native re-execution.
    (source / "tools/gate.sh").write_bytes(tool.read_bytes())
    subprocess.run(["bash", "tools/gate.sh", "fixture-preflight"], cwd=source, check=True)
    return bound
