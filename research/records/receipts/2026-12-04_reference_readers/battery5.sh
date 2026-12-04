#!/bin/bash
# What her pass's order and her constant rate cost a reader (the lead, December 4, 18:20 UTC; a ruler): the first reader on her text diet
# (dbase16: shuffled windows, a rate that cools, 1.2598) with each slice read once in order as her pass reads it, with a constant rate, and
# with both. Waits for arm Y; about 2 min each.
P=${HOLONICS:-${HOLONICS:-.}}/.local/venv-protein/bin/python; D=${HOLONICS:-${HOLONICS:-.}}/.local/wt/lead/.local/run/sat
until grep -qE 'ARMY_DONE|ARMY STOP|RUN_EXIT' $D/../armY/armY.out 2>/dev/null; do sleep 20; done
for v in "dseq --seq" "dconst --const-lr" "dseqconst --seq --const-lr"; do
  set -- $v; tag=$1; shift
  ( flock -w 7200 9 || exit 75; timeout 1800 $P -I $D/ruler_lm.py $tag --diet --steps 16000 --eval-every 4000 "$@" 2>&1 | grep -E 'RULER_LM|Error|Traceback' ) 9>${HOLONICS:-${HOLONICS:-.}}/.local/gpu.lock
done
echo "BATTERY5_DONE $(date -u +%H:%M:%S)"
