#!/usr/bin/env bash
# Launch one enclosed job (S6). The slice's aggregate cap and swap cap are set and READ BACK before anything enters
# it; then the controller (enclosed.py) runs as its own service inside the slice, admits itself, and launches the job
# service in the same slice, which admits itself before native work (admit.py).
# Usage: enclose.sh <name> <job cap bytes> <deadline s> <log path> -- <command...>
set -euo pipefail
SLICE=holonics-dev-opus.slice
AGGREGATE=8589934592
systemctl --user set-property --runtime "$SLICE" MemoryMax=$AGGREGATE MemorySwapMax=0
props=$(systemctl --user show "$SLICE" -p MemoryMax -p MemorySwapMax)
echo "$props" | grep -qx "MemoryMax=$AGGREGATE" || { echo "slice cap not established before launch: $props"; exit 96; }
echo "$props" | grep -qx "MemorySwapMax=0" || { echo "slice swap cap not established before launch: $props"; exit 96; }
name=$1
log=$4
here=$(dirname "$(readlink -f "$0")")
systemd-run --user --quiet --wait --collect --unit="holonics-opus-ctrl-$name-$$" --slice="$SLICE" \
  -p MemoryMax=268435456 -p MemorySwapMax=0 -p WorkingDirectory="$PWD" \
  -p StandardOutput=file:"$log.controller" -p StandardError=file:"$log.controller" \
  /usr/bin/python3 "$here/enclosed.py" "$@"
cat "$log.controller"
