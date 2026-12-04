#!/bin/bash
# What size buys a plain reader on her diet (the lead, December 4, 16:10 UTC; a ruler): 4 layers at width 384 (about 7 M entries) and
# 8 layers at width 384 (about 14 M), 16,000 steps each (262 M bytes), beside dbase16 (1.9 M). Waits for battery2. Projection: 5 + 9 min.
P=${HOLONICS:-.}/.local/venv-protein/bin/python; D=${HOLONICS:-.}/.local/wt/lead/.local/run/sat
until grep -q BATTERY2_DONE $D/ruler-battery2.out 2>/dev/null; do sleep 15; done
echo "BATTERY3_START $(date -u +%H:%M:%S)"
for v in "d384 --d 384 --heads 6" "d384l8 --d 384 --heads 6 --layers 8"; do
  set -- $v; tag=$1; shift
  ( flock -w 3600 9 || exit 75; timeout 1800 $P -I $D/ruler_lm.py $tag --diet --steps 16000 --eval-every 4000 "$@" 2>&1 | grep -E 'RULER_LM|Error|error|Traceback' ) 9>${HOLONICS:-.}/.local/gpu.lock
done
echo "BATTERY3_DONE $(date -u +%H:%M:%S)"
