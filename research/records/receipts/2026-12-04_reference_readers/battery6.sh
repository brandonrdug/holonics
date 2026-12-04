#!/bin/bash
# Her pass's regime on a reader (the lead, December 4, 18:40 UTC; a ruler): each slice reads one current document (or eight) from its
# start to its end, a finished one replaced by a document drawn anywhere in the slice, at a constant rate and with a rate that cools; beside
# dconst (shuffled windows, constant rate, 1.3415) and dseqconst (each slice in file order, 1.5363). About 2 min each.
P=${HOLONICS:-${HOLONICS:-.}}/.local/venv-protein/bin/python; D=${HOLONICS:-${HOLONICS:-.}}/.local/wt/lead/.local/run/sat
for v in "ddoc1const --docs 1 --const-lr" "ddoc8const --docs 8 --const-lr" "ddoc1 --docs 1"; do
  set -- $v; tag=$1; shift
  ( flock -w 7200 9 || exit 75; timeout 1800 $P -I $D/ruler_lm.py $tag --diet --steps 16000 --eval-every 4000 "$@" 2>&1 | grep -E 'RULER_LM|Error|Traceback' ) 9>${HOLONICS:-${HOLONICS:-.}}/.local/gpu.lock
done
echo "BATTERY6_DONE $(date -u +%H:%M:%S)"
