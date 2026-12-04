#!/bin/bash
# Arm Y (the lead, December 4; guess armY/GUESS): arm X's founding (224 crossing triads on the control's step-44 end state, no key,
# return at zero) with the triads' entries at their own rate 2^(-9) (armY/Y44; every other entry at 2^(-12)), steps 45 to 54 on e5x6. Its
# control and arm X are already run (armX/). Each step: 100 sections; her code on store600 and the six streams on the card; the chains panel,
# the lined and plain moves written whole; her face at the product answers; steps 50 and 54 the prose panel. At the end, step 54 read with
# the triads' return zeroed. Projection: about 3.1 min a step, about 33 min. Deadlines 1200 s a step's training, 2400 s a write.
ROOT=${HOLONICS:-.}; L=$ROOT/.local/wt/lead; W=$L/.local/run; D=$W/armY
GEO=$L/research/records/receipts/2026-12-03_geometry
K=$ROOT/.local/wt/field-card/.local/run/KEYS8; U0=$ROOT/.local/wt/section-edge/.local/run/gsm8k/UNITS0; H=$ROOT/.local/data/python-codes-25k/passage/HELD128.txt
SC=$W/wave/CODEC_M; C=$SC; LOCK=$ROOT/.local/gpu.lock; B=$W/widths/e5x6/athena
ST=$(cat $W/facets/g1/STORE); TH=$W/prod/held_worked400.tsv
sha() { sha256sum "$1" | cut -c1-64; }
card() { env -i HOME=$HOME PATH=/opt/cuda/bin:$PATH "$@"; }
echo "ARMY_START $(date -u +%H:%M:%S) control=$(sha $W/armH/step_P_44/STATE.100 | cut -c1-16) arm=$(sha $D/Y44 | cut -c1-16) build=$(sha $B | cut -c1-16)"
w1() { # w1 TAG STEP STATE PANEL RUN [departs]
  local o=$D/w_$1_$2; rm -rf $o
  card timeout 2400 $B train complete-language write-next $U0 $(sha $U0) $K $(sha $K) $C $(sha $C) $4 $(sha $4) $5 $o $3 $(sha $3) ${6:-} > $o.log 2>&1
  local e=$?; [ $e = 0 ] || echo "ARMY_WRITE $1 $2 exit=$e $(grep -hE 'rror|panic|efused' $o.log | head -1 | cut -c1-120)"
}
strand() { # strand TAG TABLE STATE
  local o=$D/$1; rm -rf $o
  card timeout 900 $B train complete-language read-strand-tension $U0 $(sha $U0) $SC $(sha $SC) $W/tens/$2.tsv $(sha $W/tens/$2.tsv) $3 $(sha $3) $o > $o.log 2>&1 || echo "ARMY_READ $1 exit=$? $(grep -hE 'rror|efused|panic' $o.log | head -1)"
  python3 $W/tens/slices.py $o; rm -f $o/lambda.i64 $o/read.i32
}
kind() { python3 $W/facets/wholes.py $1 x=$2 2>/dev/null | awk -F'\t' -v k=$3 '$2==k{print $4}'; }
( flock -w 3600 9 || exit 75
  for s in "Y $D/Y44"; do set -- $s; strand store_$1_44 store600 $2 | sed "s/^SLICES/ARMY_STORE $1 44/"; done
) 9>$LOCK
SP=$W/armH/step_P_44/STATE.100; SX=$D/Y44
for step in 45 46 47 48 49 50 51 52 53 54; do
  for side in Y; do
    prev=$SX
    ( flock -w 14400 9 || exit 75
      o=$D/step_${side}_$step
      if [ ! -f $o/STATE.100 ] || [ ! -f $o/MEAN.100 ]; then
        rm -rf $o
        card timeout 1200 $B train complete-language train-store $U0 $(sha $U0) $ST $(sha $ST/STORE.tsv) prefix $K $(sha $K) $SC $(sha $SC) $H $(sha $H) 100 100 840000 $o $prev $(sha $prev) > $o.log 2>&1
        echo "ARMY_STEP $side $step trained $(date -u +%H:%M:%S) sections=$(grep -c '^STORE_SECTION ' $o.log) ms=$(grep '^STORE_SECTION' $o.log | grep -o ' ms=[0-9]*' | awk -F= '{s+=$2;n++} END{if(n) printf "%.0f", s/n}') $(grep -hE 'rror|panic|efused' $o.log | head -1 | cut -c1-120)"
      fi
      [ -f $o/MEAN.100 ] || exit 0
      M=$o/MEAN.100
      strand store_${side}_$step store600 $M | sed "s/^SLICES/ARMY_STORE $side $step/"
      strand streams_${side}_$step streams $M | sed "s/^SLICES/ARMY_STREAMS $side $step/" | cut -c1-200
      w1 chains$side $step $M $W/unfold/panel_worked.tsv 300 departs
      w1 lcross$side $step $M $W/probe/X/panel_x_w_lined.tsv 32
      w1 cross$side $step $M $W/probe/X/panel_x_w.tsv 32
      case $step in 50|54) w1 prose$side $step $M $W/facets/f1/panel_prose.tsv 200;; esac
      f=$D/faces_${side}s$step.tsv; rm -f $f
      card $B train complete-language read-ring-parts $U0 $(sha $U0) $SC $(sha $SC) $TH $(sha $TH) $M $(sha $M) $f > $f.log 2>&1 || echo "ARMY_FACE $side $step exit=$?"
    ) 9>$LOCK || { echo "ARMY STOP $side step $step: the lock was not taken"; exit 1; }
    [ -f $D/step_${side}_$step/STATE.100 ] || { echo "ARMY STOP $side step $step left no state"; exit 1; }
    SX=$D/step_Y_$step/STATE.100
    python3 $GEO/chain_breaks.py $D/w_chains${side}_$step/forms.written > $D/breaks_${side}_$step.txt 2>&1
    fa=$(python3 $W/prod/face_at_answer.py $D/faces_${side}s$step.tsv 2>/dev/null | awk '/one-digit/{print "one-digit", $8} /every product/{print "all", $9}' | tr '\n' ' ')
    echo "ARMY $side $step rows_whole $(awk -F'\t' '$3==$4' $D/w_chains${side}_$step/forms.written | wc -l)/56 copy-brackets $(kind cross $D/w_cross${side}_$step copy-brackets) reversals $(kind lcross $D/w_lcross${side}_$step reverse-lowercase) | face $fa"
  done
done
echo "ARMY_DONE $(date -u +%H:%M:%S)"
( flock -w 3600 9 || exit 75
  rm -f $D/Y54z; card $B train complete-language zero-triad-return $D/step_Y_54/MEAN.100 $(sha $D/step_Y_54/MEAN.100) $D/Y54z | grep ZERO_TRIAD
  strand z_store store600 $D/Y54z | sed "s/^SLICES/ARMY_ZERO store/"
  strand z_streams streams $D/Y54z | sed "s/^SLICES/ARMY_ZERO streams/" | cut -c1-200
) 9>$LOCK
