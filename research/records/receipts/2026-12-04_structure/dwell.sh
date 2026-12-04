#!/bin/bash
# The November 17 dwell repeated on line L's step-74 end state (the lead, December 4, 21:40 UTC): try-passes over the same 3,923 short sums
# (temper/ext_fit.tsv), 100 records a section, 40 sections a pass, 150 passes, read every 25 passes on temper/read_table.tsv (486 strictly
# held sums), the state saved every 25 passes. Its question: when she takes the sums, which of her pathways changes (the gated circles' hold
# at the answer's places, the contact shares from each answer digit onto the operands' digits), read on the saved states after it.
# Projection: November 17's transition took about 4 minutes of card for 50 passes on a state of 1.86 M entries; here 2.54 M, about 20 minutes
# for 150 passes. Deadline 3600 s. Card lock.
ROOT=${HOLONICS:-.}; W=$ROOT/.local/wt/lead/.local/run; D=$W/dwell; B=$W/widths/e5x7/athena
U=$ROOT/.local/wt/section-edge/.local/run/gsm8k/UNITS0; K=$ROOT/.local/wt/field-card/.local/run/KEYS8; C=$W/wave/CODEC_M
T=$W/temper/ext_fit.tsv; R=$W/temper/read_table.tsv; S=$W/lineL/step_74/STATE.100
sha() { sha256sum "$1" | cut -c1-64; }
echo "DWELL_START $(date -u +%H:%M:%S) state=$(sha $S | cut -c1-16)"
rm -f $D/STATE.dw $D/STATE.dw.p*
( flock -w 3600 9 || exit 75
  env -i HOME=$HOME PATH=/opt/cuda/bin:$PATH timeout 3600 $B train complete-language try-passes $U $(sha $U) $K $(sha $K) $C $(sha $C) $T $(sha $T) $S $(sha $S) 150 100 $D/STATE.dw $R $(sha $R) 25 25 > $D/dwell.log 2>&1
) 9>$ROOT/.local/gpu.lock
echo "DWELL_PASSES $(date -u +%H:%M:%S) $(grep -E 'TRIAL_DONE|rror|refus|panic' $D/dwell.log | head -2 | cut -c1-200)"
grep TRIAL_READ $D/dwell.log | cut -c1-220
ls $D/STATE.dw* 2>/dev/null
echo "DWELL_DONE $(date -u +%H:%M:%S)"
