#!/bin/bash
# The reference readers on her own text diet (the lead, December 4, 16:10 UTC; a ruler): the slices at the regions' shares of her control's
# step 44 (code 30.6, web 15.2, science 14.5, books 8.9, wikidata 5.8, theory 11.2, logic 16.6). The first reader run four times as long
# (1.05 G bytes) to read where it rests; then one chart iterated and no per-place nonlinearity each widened to her size, so depth and the
# nonlinearity are read apart from size. Projection: about 9 + 3 + 3 min.
P=${HOLONICS:-.}/.local/venv-protein/bin/python; D=${HOLONICS:-.}/.local/wt/lead/.local/run/sat
echo "BATTERY2_START $(date -u +%H:%M:%S)"
for v in "dbase --steps 64000 --eval-every 8000" "dtied384 --steps 16000 --eval-every 4000 --tied --d 384" "dnomlp336 --steps 16000 --eval-every 4000 --no-mlp --d 336" "dbase16 --steps 16000 --eval-every 4000"; do
  set -- $v; tag=$1; shift
  ( flock -w 3600 9 || exit 75; timeout 1800 $P -I $D/ruler_lm.py $tag --diet "$@" 2>&1 | grep -E 'RULER_LM|Error|error|Traceback' ) 9>${HOLONICS:-.}/.local/gpu.lock
done
echo "BATTERY2_DONE $(date -u +%H:%M:%S)"
