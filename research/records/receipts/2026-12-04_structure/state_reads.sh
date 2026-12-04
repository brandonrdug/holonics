#!/bin/bash
# Her read after every tick at every place of the 3,923 fitted sums written whole (read-strand-states, its default dump), at the dwell's
# start (line L's step 74) and its pass 125, for a ruler of what her state holds at the answer's first place. CPU reader (the only one
# that writes these reads) under the memory lock; about a minute a state.
ROOT=${HOLONICS:-.}; W=$ROOT/.local/wt/lead/.local/run; B=$W/widths/e5x8/athena
U=$ROOT/.local/wt/section-edge/.local/run/gsm8k/UNITS0; K=$ROOT/.local/wt/field-card/.local/run/KEYS8; C=$W/wave/CODEC_M; T=$W/dwell/fit_sums.tsv
sha() { sha256sum "$1" | cut -c1-64; }
for pair in "p0:$W/lineL/step_74/STATE.100" "p125:$W/dwell/STATE.dw.p125"; do
  tag="${pair%%:*}"; S="${pair#*:}"; out="$W/dwell/sread_$tag"; rm -rf "$out"
  ( flock -w 600 8 || exit 76; env -i HOME=$HOME RAYON_NUM_THREADS=12 timeout 1200 $B host complete-language read-strand-states $U $(sha $U) $K $(sha $K) $C $(sha $C) "$T" $(sha "$T") "$S" $(sha "$S") "$out" 2>&1 | tail -1 ) 8>$ROOT/.local/host.lock
done
