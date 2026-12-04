#!/bin/bash
# The dwell with a junction of three legs at every place (the lead, December 4, 21:35 UTC): line L's step-74 end state with 224 crossing
# triads grown on it (no key, legs drawn, return at zero), then the same try-passes as dwell/ (150 passes over the 3,923 sums, read every
# 25 passes on the strictly held sums, saved every 25). Its question: does the junction learn the composition of two operand digits and a
# carry under the dwell (the tens digit of a three-place sum), where at the line's rate on the whole diet it learned products alone?
# Beside dwell/ (the same without the junctions). Projection: dwell/ took 12 min; with the junctions about 1.4x, about 17 min. Deadline 3600 s.
ROOT=${HOLONICS:-.}; W=$ROOT/.local/wt/lead/.local/run; D=$W/dwellJ; B=$W/widths/e5x8/athena
U=$ROOT/.local/wt/section-edge/.local/run/gsm8k/UNITS0; K=$ROOT/.local/wt/field-card/.local/run/KEYS8; C=$W/wave/CODEC_M
T=$W/temper/ext_fit.tsv; R=$W/temper/read_table.tsv; S=$W/lineL/step_74/STATE.100
sha() { sha256sum "$1" | cut -c1-64; }
echo "DWELLJ_START $(date -u +%H:%M:%S)"
( flock -w 3600 9 || exit 75
  rm -f "$D/J74"; env -i HOME=$HOME PATH=/opt/cuda/bin:$PATH $B train complete-language grow-crossings $S $(sha $S) $K $(sha $K) 224 "$D/J74" 2>&1 | grep -h 'GROW_CROSSINGS\|rror'
  env -i HOME=$HOME PATH=/opt/cuda/bin:$PATH timeout 3600 $B train complete-language try-passes $U $(sha $U) $K $(sha $K) $C $(sha $C) $T $(sha $T) "$D/J74" $(sha "$D/J74") 150 100 "$D/STATE.dw" $R $(sha $R) 25 25 > "$D/dwell.log" 2>&1
) 9>$ROOT/.local/gpu.lock
echo "DWELLJ_PASSES $(date -u +%H:%M:%S) $(grep -E 'TRIAL_DONE|rror|refus|panic' "$D/dwell.log" | head -2 | cut -c1-200)"
grep 'TRIAL_READ.*strict' "$D/dwell.log" | cut -c1-200
echo "DWELLJ_DONE $(date -u +%H:%M:%S)"
