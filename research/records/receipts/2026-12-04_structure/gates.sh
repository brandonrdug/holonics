#!/bin/bash
# Her carry circles' gates at every site of the 48 worked chains of more than one place (unfold/panel_worked.tsv, the reference text read
# whole), at the control's step-54 mean and line L's step-74 mean (the lead, December 4, 21:00 UTC). The gates dump exists only in the CPU
# reader (read-strand-states), so it runs there under the memory lock, 48 rows, seconds.
ROOT=${HOLONICS:-.}; W=$ROOT/.local/wt/lead/.local/run; B=$W/widths/e5x7/athena
U0=$ROOT/.local/wt/section-edge/.local/run/gsm8k/UNITS0; K=$ROOT/.local/wt/field-card/.local/run/KEYS8; C=$W/wave/CODEC_M; T=$W/geo/chains48w.tsv
sha() { sha256sum "$1" | cut -c1-64; }
for s in "P54 $W/armX/step_P_54/MEAN.100" "L74 $W/lineL/step_74/MEAN.100"; do
  set -- $s; rm -rf $W/geo/gates_$1
  ( flock -w 600 8 || exit 76; env -i HOME=$HOME RAYON_NUM_THREADS=12 timeout 900 $B host complete-language read-strand-states $U0 $(sha $U0) $K $(sha $K) $C $(sha $C) $T $(sha $T) $2 $(sha $2) $W/geo/gates_$1 2>&1 | tail -1 ) 8>$ROOT/.local/host.lock
done
