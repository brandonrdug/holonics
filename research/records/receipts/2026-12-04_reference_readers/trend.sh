#!/bin/bash
# Is the line saturated? (the lead, December 4, 16:20 UTC): her code on the store's held text (store600: seven slices, 604 records) and on
# the six streams (streams.tsv) at the control line's step means 5 to 44, read on the card by read-strand-tension (e5x6). Nothing trained.
# Projection: about 10 s a read, 24 reads, about 5 min. Deadline 900 s a read.
ROOT=${HOLONICS:-.}; W=$ROOT/.local/wt/lead/.local/run; B=$W/widths/e5x6/athena
U0=$ROOT/.local/wt/section-edge/.local/run/gsm8k/UNITS0; SC=$W/wave/CODEC_M; D=$W/sat
sha() { sha256sum "$1" | cut -c1-64; }
echo "SAT_START $(date -u +%H:%M:%S)"
for s in 5 10 15 20 25 30 36 40 41 42 43 44; do
  case $s in 4[34]) M=$W/armH/step_P_$s/MEAN.100;; 4[012]) M=$W/armG/step_P_$s/MEAN.100;; *) M=$W/r1c/step_P_$s/MEAN.100;; esac
  for t in store600 streams; do
    O=$D/${t}_P$s; rm -rf $O
    ( flock -w 3600 9 || exit 75; env -i HOME=$HOME PATH=/opt/cuda/bin:$PATH timeout 900 $B train complete-language read-strand-tension $U0 $(sha $U0) $SC $(sha $SC) $W/tens/$t.tsv $(sha $W/tens/$t.tsv) $M $(sha $M) $O > $O.log 2>&1 || echo "SAT_FAIL $t $s exit=$? $(grep -hE 'rror|efused|panic' $O.log | head -1)" ) 9>$ROOT/.local/gpu.lock
    python3 $W/tens/slices.py $O | sed "s/^SLICES/SAT $t P$s/"
    rm -f $O/lambda.i64 $O/read.i32
  done
done
echo "SAT_DONE $(date -u +%H:%M:%S)"
