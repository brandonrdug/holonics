#!/bin/bash
# The line L (the lead, December 4, 19:40 UTC): both changes that held taken together, December 2's terrain (arm W, held on the plain
# panel) and the pass that hops (arm Z, held on the held text): arm W's step-54 end state with `set-hop` (lineL/L54), steps 55 to 74 on
# e5x7, no arm beside it. Each step: 100 sections; store600 and the six streams on the card; the plain panel, the chains panel and the lined
# moves written whole; steps 59, 64, 69 and 74 also the prose panel and the long panel (160 writes, scored by front/wide/score_long.py).
# Projection: about 2.6 min a step and 2 min a long panel, about 60 min. Deadlines 1200 s a step's training, 2400 s a write.
ROOT=${HOLONICS:-.}; L=$ROOT/.local/wt/lead; W=$L/.local/run; D=$W/lineL
K=$ROOT/.local/wt/field-card/.local/run/KEYS8; U0=$ROOT/.local/wt/section-edge/.local/run/gsm8k/UNITS0; H=$ROOT/.local/data/python-codes-25k/passage/HELD128.txt
C=$W/wave/CODEC_M; SC=$C; LOCK=$ROOT/.local/gpu.lock; B=$W/widths/e5x7/athena; ST=$(cat $W/facets/g1/STORE)
KP=$L/research/records/receipts/2026-12-04_reference_readers/plain_panel.py
sha() { sha256sum "$1" | cut -c1-64; }
card() { env -i HOME=$HOME PATH=/opt/cuda/bin:$PATH "$@"; }
w1() { local o=$D/w_$1_$2; rm -rf $o
  card timeout 2400 $B train complete-language write-next $U0 $(sha $U0) $K $(sha $K) $C $(sha $C) $4 $(sha $4) $5 $o $3 $(sha $3) ${6:-} > $o.log 2>&1
  local e=$?; [ $e = 0 ] || echo "LINEL_WRITE $1 $2 exit=$e $(grep -hE 'rror|panic|efused' $o.log | head -1 | cut -c1-120)"; }
strand() { local o=$D/$1; rm -rf $o
  card timeout 900 $B train complete-language read-strand-tension $U0 $(sha $U0) $SC $(sha $SC) $W/tens/$2.tsv $(sha $W/tens/$2.tsv) $3 $(sha $3) $o > $o.log 2>&1 || echo "LINEL_READ $1 exit=$? $(grep -hE 'rror|efused|panic' $o.log | head -1)"
  python3 $W/tens/slices.py $o; rm -f $o/lambda.i64 $o/read.i32; }
echo "LINEL_START $(date -u +%H:%M:%S) state=$(sha $D/L54 | cut -c1-16) build=$(sha $B | cut -c1-16)"
prev=$D/L54
for step in $(seq 55 74); do
  ( flock -w 14400 9 || exit 75
    o=$D/step_$step
    if [ ! -f $o/STATE.100 ] || [ ! -f $o/MEAN.100 ]; then rm -rf $o
      card timeout 1200 $B train complete-language train-store $U0 $(sha $U0) $ST $(sha $ST/STORE.tsv) prefix $K $(sha $K) $SC $(sha $SC) $H $(sha $H) 100 100 840000 $o $prev $(sha $prev) > $o.log 2>&1
      echo "LINEL_STEP $step trained $(date -u +%H:%M:%S) sections=$(grep -c '^STORE_SECTION ' $o.log) ms=$(grep '^STORE_SECTION' $o.log | grep -o ' ms=[0-9]*' | awk -F= '{s+=$2;n++} END{if(n) printf "%.0f", s/n}') $(grep -hE 'rror|panic|efused' $o.log | head -1 | cut -c1-120)"
    fi
    [ -f $o/MEAN.100 ] || exit 0
    M=$o/MEAN.100
    strand store_$step store600 $M | sed "s/^SLICES/LINEL_STORE $step/"
    strand streams_$step streams $M | sed "s/^SLICES/LINEL_STREAMS $step/" | cut -c1-200
    w1 cross $step $M $W/probe/X/panel_x_w.tsv 32
    w1 chains $step $M $W/unfold/panel_worked.tsv 300 departs
    w1 lcross $step $M $W/probe/X/panel_x_w_lined.tsv 32
    case $step in 59|64|69|74) w1 prose $step $M $W/facets/f1/panel_prose.tsv 200; w1 wide $step $M $W/front/wide/panel_wide.tsv 96;; esac
  ) 9>$LOCK || { echo "LINEL STOP step $step: the lock was not taken"; exit 1; }
  [ -f $D/step_$step/STATE.100 ] || { echo "LINEL STOP step $step left no state"; exit 1; }
  prev=$D/step_$step/STATE.100
  echo "LINEL $step chains_whole $(awk -F'\t' '$3==$4' $D/w_chains_$step/forms.written | wc -l)/56 | $(python3 $KP $D/w_cross_$step | tail -1 | cut -c35-120)"
  [ -d $D/w_wide_$step ] && echo "LINEL_WIDE $step $(cd $W/front/wide && python3 -I score_long.py L$step=$D/w_wide_$step/forms.written | tr '\n' ' ' | cut -c1-200)"
done
echo "LINEL_DONE $(date -u +%H:%M:%S)"
