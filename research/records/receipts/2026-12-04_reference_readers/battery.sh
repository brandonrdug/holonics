#!/bin/bash
# The reference readers (the lead, December 4, 16:25 UTC; a ruler, never a part of the machine): byte-level readers of her size (about
# 1.9 M entries; hers 2.26 M) trained on the store's training slices at the line's shares and read on store600, where her control codes
# 1.3364 nats a place at step 44. Five readers, one change each from the first: full reach, 4 layers with their own charts, a per-place
# nonlinearity; then her near field (window 6); one chart iterated four times; no per-place nonlinearity; all three of hers at once.
# 16,000 steps of 64 x 256 bytes each (268 M bytes). Projection from the smoke read (40 steps a second): about 7 min a reader, 35 min.
P=${HOLONICS:-.}/.local/venv-protein/bin/python; D=${HOLONICS:-.}/.local/wt/lead/.local/run/sat
echo "BATTERY_START $(date -u +%H:%M:%S)"
for v in "base" "near6 --window 6" "tied --tied" "nomlp --no-mlp" "hers --window 6 --tied --no-mlp"; do
  set -- $v; tag=$1; shift
  ( flock -w 3600 9 || exit 75; timeout 1500 $P -I $D/ruler_lm.py $tag --steps 16000 --eval-every 2000 "$@" 2>&1 | grep -E 'RULER_LM|Error|error|Traceback' ) 9>${HOLONICS:-.}/.local/gpu.lock
done
echo "BATTERY_DONE $(date -u +%H:%M:%S)"
