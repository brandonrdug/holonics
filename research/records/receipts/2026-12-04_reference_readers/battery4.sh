#!/bin/bash
# Which per-place form carries what the reader's nonlinearity carries (the lead, December 4, 16:45 UTC; a ruler): at the first reader's
# count of entries, its MLP replaced by a lock with one leg and its key (a ⊙ relu(g)), a pair at the place (a ⊙ b), a crossing triad with
# its key (a ⊙ b ⊙ relu(g)) and without it (a ⊙ b ⊙ g); on her diet, 16,000 steps, beside dbase16 (1.2598) and dnomlp336 (1.4554).
P=${HOLONICS:-.}/.local/venv-protein/bin/python; D=${HOLONICS:-.}/.local/wt/lead/.local/run/sat
echo "BATTERY4_START $(date -u +%H:%M:%S)"
for f in lock pair triad triad0; do
  ( flock -w 3600 9 || exit 75; timeout 1800 $P -I $D/ruler_lm.py f_$f --diet --ffn $f --steps 16000 --eval-every 8000 2>&1 | grep -E 'RULER_LM|Error|error|Traceback' ) 9>${HOLONICS:-.}/.local/gpu.lock
done
echo "BATTERY4_DONE $(date -u +%H:%M:%S)"
