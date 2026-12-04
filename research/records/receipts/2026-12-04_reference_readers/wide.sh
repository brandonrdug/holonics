#!/bin/bash
# The long panel (front/wide/panel_wide.tsv: 20 held prompts of five slices drawn 8 times each, 96 places) written from the control's and
# arm Z's step-54 means, and scored by front/wide/score_long.py (words in the slice's lexicon, loops). Waits for arm Z; about 4 min.
ROOT=${HOLONICS:-.}; W=$ROOT/.local/wt/lead/.local/run; D=$W/armZ; B=$W/widths/e5x7/athena
K=$ROOT/.local/wt/field-card/.local/run/KEYS8; U0=$ROOT/.local/wt/section-edge/.local/run/gsm8k/UNITS0; C=$W/wave/CODEC_M; P=$W/front/wide/panel_wide.tsv
sha() { sha256sum "$1" | cut -c1-64; }
card() { env -i HOME=$HOME PATH=/opt/cuda/bin:$PATH "$@"; }
until grep -qE 'ARMZ_DONE|ARMZ STOP|RUN_EXIT' $D/armZ.out 2>/dev/null; do sleep 20; done
for s in "P $W/armX/step_P_54/MEAN.100" "Z $D/step_Z_54/MEAN.100"; do set -- $s; o=$D/wide_$1_54; rm -rf $o
  ( flock -w 7200 9 || exit 75; card timeout 900 $B train complete-language write-next $U0 $(sha $U0) $K $(sha $K) $C $(sha $C) $P $(sha $P) 96 $o $2 $(sha $2) > $o.log 2>&1 ) 9>$ROOT/.local/gpu.lock
  echo "WIDE $1 $(cd $W/front/wide && python3 -I score_long.py $1=$o/forms.written | tr '\n' ' ' | cut -c1-400)"
done
echo "WIDE_DONE $(date -u +%H:%M:%S)"
