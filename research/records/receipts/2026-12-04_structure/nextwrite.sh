#!/bin/bash
# The 96 held sums written by write-next (the writer every panel of the line uses) at the dwell's start (line L's step 74) and its pass 125,
# beside write-forms's writes: whether the dwell's 0 -> 63 is a change of her or of the regime the writer reads her in.
ROOT=${HOLONICS:-.}; W=$ROOT/.local/wt/lead/.local/run; D=$W/dwell; B=$W/widths/e5x8/athena
U=$ROOT/.local/wt/section-edge/.local/run/gsm8k/UNITS0; K=$ROOT/.local/wt/field-card/.local/run/KEYS8; C=$W/wave/CODEC_M; P=$W/temper/held96.tsv
sha() { sha256sum "$1" | cut -c1-64; }
for pair in "p0:$W/lineL/step_74/STATE.100" "p125:$D/STATE.dw.p125"; do tag="${pair%%:*}"; S="${pair#*:}"; o="$D/wnext_$tag"; rm -rf "$o"
  ( flock -w 1800 9 || exit 75; env -i HOME=$HOME PATH=/opt/cuda/bin:$PATH timeout 900 $B train complete-language write-next $U $(sha $U) $K $(sha $K) $C $(sha $C) $P $(sha $P) 8 "$o" "$S" $(sha "$S") 2>&1 | grep -E 'NEXT_WRITE_DONE|rror' | cut -c1-120 ) 9>$ROOT/.local/gpu.lock
done
