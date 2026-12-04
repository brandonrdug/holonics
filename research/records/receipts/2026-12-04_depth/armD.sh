#!/bin/bash
# Arm D (the lead, December 4; guess depth/GUESS): line L's step-74 state with its constitution applied 6 times (ticks 6), steps 75 to
# 84, beside line L continuing at 4 ticks, steps 78 to 84. Each step: train (100 sections of the store, as line L), then the plain panel
# written by write-next and the store600 code. Saves each step's state. Deadlines: 1200 s a step's training, 600 s a write.
ROOT=${HOLONICS:-.}; L=$ROOT/.local/wt/lead; W=$L/.local/run; D=$W/depth; LL=$W/lineL
K=$ROOT/.local/wt/field-card/.local/run/KEYS8; U0=$ROOT/.local/wt/section-edge/.local/run/gsm8k/UNITS0; H=$ROOT/.local/data/python-codes-25k/passage/HELD128.txt
C=$W/wave/CODEC_M; SC=$C; LOCK=$ROOT/.local/gpu.lock; B=$W/widths/e5x7/athena; ST=$(cat $W/facets/g1/STORE)
sha() { sha256sum "$1" | cut -c1-64; }
card() { env -i HOME=$HOME PATH=/opt/cuda/bin:$PATH "$@"; }
step1() { # step1 DIR TAG STEP PREV -> trains DIR/step_TAG_STEP from PREV, writes the plain panel, reads store600
  local o=$1/step_$2_$3
  ( flock -w 3600 9 || exit 75
    if [ ! -f $o/STATE.100 ] || [ ! -f $o/MEAN.100 ]; then rm -rf $o; local t0=$(date +%s)
      card timeout 1200 $B train complete-language train-store $U0 $(sha $U0) $ST $(sha $ST/STORE.tsv) prefix $K $(sha $K) $SC $(sha $SC) $H $(sha $H) 100 100 840000 $o $4 $(sha $4) > $o.log 2>&1
      echo "ARMD_STEP $2 $3 trained $(date -u +%H:%M:%S) s=$(( $(date +%s) - t0 )) sections=$(grep -c '^STORE_SECTION ' $o.log) $(grep -hE 'rror|panic|efused' $o.log | head -1 | cut -c1-120)"
    fi
    [ -f $o/MEAN.100 ] || exit 0
    local w=$1/w_$2_$3; rm -rf $w
    card timeout 600 $B train complete-language write-next $U0 $(sha $U0) $K $(sha $K) $C $(sha $C) $W/probe/X/panel_x_w.tsv $(sha $W/probe/X/panel_x_w.tsv) 32 $w $o/MEAN.100 $(sha $o/MEAN.100) > $w.log 2>&1 || echo "ARMD_WRITE $2 $3 exit=$? $(grep -hE 'rror|panic|efused' $w.log | head -1 | cut -c1-120)"
    local s=$1/store_$2_$3; rm -rf $s
    card timeout 900 $B train complete-language read-strand-tension $U0 $(sha $U0) $SC $(sha $SC) $W/tens/store600.tsv $(sha $W/tens/store600.tsv) $o/MEAN.100 $(sha $o/MEAN.100) $s > $s.log 2>&1 || echo "ARMD_READ $2 $3 exit=$?"
    python3 $W/tens/slices.py $s | sed "s/^SLICES/ARMD_STORE $2 $3/" | cut -c1-160; rm -f $s/lambda.i64 $s/read.i32
    echo "ARMD_PLACES $2 $3 $(python3 $D/depth.py $w | grep -E 'product-w3 |product-w5 |sum ' | grep -v wrong | sed 's/right by place from the units://; s/right length//' | tr -s ' ' | tr '\n' '|')"
  ) 9>$LOCK || { echo "ARMD STOP $2 $3: the lock was not taken"; exit 1; }
}
A0=$D/A74; awk 'NR==2{ $8=6 } {print}' $LL/step_74/STATE.100 > $A0
[ "$(sed -n 2p $A0 | cut -d' ' -f8)" = 6 ] || { echo "ARMD STOP: ticks not set"; exit 1; }
echo "ARMD_START $(date -u +%H:%M:%S) arm=$(sha $A0 | cut -c1-16) control=$(sha $LL/step_77/STATE.100 | cut -c1-16) build=$(sha $B | cut -c1-16)"
pa=$A0; pc=$LL/step_77/STATE.100
for step in $(seq 75 84); do
  step1 $D A $step $pa; [ -f $D/step_A_$step/STATE.100 ] || { echo "ARMD STOP arm $step left no state"; exit 1; }; pa=$D/step_A_$step/STATE.100
  if [ $step -ge 78 ]; then step1 $D C $step $pc; [ -f $D/step_C_$step/STATE.100 ] || { echo "ARMD STOP control $step left no state"; exit 1; }; pc=$D/step_C_$step/STATE.100; fi
done
echo "ARMD_DONE $(date -u +%H:%M:%S)"
