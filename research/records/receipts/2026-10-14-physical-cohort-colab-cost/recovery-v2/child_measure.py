#!/usr/bin/env python3
"""Measure one direct Linux child, using only the Python standard library."""
import argparse
import json
from pathlib import Path
import resource
import subprocess
import sys
import time


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--telemetry', type=Path, required=True)
    parser.add_argument('command', nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.command[1:] if args.command[:1] == ['--'] else args.command
    assert sys.platform.startswith('linux'), 'ru_maxrss is interpreted in Linux KiB'
    assert command, 'one benchmark command is required'
    start = time.monotonic_ns()
    # This fresh wrapper launches and waits for exactly one direct child. Its
    # RUSAGE_CHILDREN maximum therefore does not mix earlier benchmark cases.
    result = subprocess.run(command)
    wall_ns = time.monotonic_ns() - start
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    receipt = {
        'method': 'fresh Python wrapper; exactly one waited direct benchmark child; Linux RUSAGE_CHILDREN.ru_maxrss',
        'command': command,
        'exit': result.returncode,
        'wall_ns': wall_ns,
        'peak_child_RSS_KiB': int(usage.ru_maxrss),
        'peak_child_RSS_bytes': int(usage.ru_maxrss) * 1024,
        'scope': 'whole benchmark child including endpoint formatting; separate from its preformat VmHWM/VmRSS and complete native consumer clocks',
    }
    args.telemetry.write_text(json.dumps(receipt, indent=2) + '\n')
    return result.returncode


if __name__ == '__main__':
    raise SystemExit(main())
