#!/bin/bash
# What arm X's junctions carry at step 54 (the lead, December 4, 17:55 UTC): X's step-54 mean read on the store's held rows and on the six
# streams as it stands and with the triads' return W_T at zero (a ruler's state, never trained from). Build e5x6, under the card's lock.
ROOT=${HOLONICS:-.}; W=$ROOT/.local/wt/lead/.local/run; D=$W/armX; B=$W/widths/e5x6/athena
U0=$ROOT/.local/wt/section-edge/.local/run/gsm8k/UNITS0; SC=$W/wave/CODEC_M; M=$D/step_X_54/MEAN.100
sha() { sha256sum "$1" | cut -c1-64; }
card() { env -i HOME=$HOME PATH=/opt/cuda/bin:$PATH "$@"; }
( flock -w 3600 9 || exit 75
  rm -f $D/X54z; card $B train complete-language zero-triad-return $M $(sha $M) $D/X54z | grep ZERO_TRIAD
  for t in store600 streams; do o=$D/z_$t; rm -rf $o
    card timeout 900 $B train complete-language read-strand-tension $U0 $(sha $U0) $SC $(sha $SC) $W/tens/$t.tsv $(sha $W/tens/$t.tsv) $D/X54z $(sha $D/X54z) $o > $o.log 2>&1
    python3 $W/tens/slices.py $o | cut -c1-260; rm -f $o/lambda.i64 $o/read.i32; done
) 9>$ROOT/.local/gpu.lock
