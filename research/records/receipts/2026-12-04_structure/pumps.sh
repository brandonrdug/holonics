#!/bin/bash
# Her carry circles' gates and pump terms (e5x8's reader writes η beside γ), on the 48 worked chains and the 96 held sums, at line L's step 74
# (the dwell's start), the dwell's pass 125 and the control's step 54. CPU reader under the memory lock; seconds a read.
ROOT=${HOLONICS:-.}; W=$ROOT/.local/wt/lead/.local/run; B=$W/widths/e5x8/athena
U=$ROOT/.local/wt/section-edge/.local/run/gsm8k/UNITS0; K=$ROOT/.local/wt/field-card/.local/run/KEYS8; C=$W/wave/CODEC_M
sha() { sha256sum "$1" | cut -c1-64; }
read1() { local out="$W/geo/pump_$1"; rm -rf "$out"
  ( flock -w 600 8 || exit 76; env -i HOME=$HOME RAYON_NUM_THREADS=12 timeout 900 $B host complete-language read-strand-states $U $(sha $U) $K $(sha $K) $C $(sha $C) "$2" $(sha "$2") "$3" $(sha "$3") "$out" 2>&1 | tail -1 ) 8>$ROOT/.local/host.lock; }
read1 L74_sums "$W/dwell/held96w.tsv" "$W/lineL/step_74/STATE.100"
read1 D125_sums "$W/dwell/held96w.tsv" "$W/dwell/STATE.dw.p125"
read1 P54_chains "$W/geo/chains48w.tsv" "$W/armX/step_P_54/MEAN.100"
