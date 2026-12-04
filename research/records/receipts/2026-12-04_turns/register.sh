#!/bin/bash
# Her read after every tick at every place of the store's 604 held rows (tens/store600.tsv, seven slices), at line L's step 74, by the
# CPU reader (the only one that writes reads at every place), under the memory lock: for a ruler of how long her state holds the register
# (the slice) a row is written in, by the place's distance from the row's start.
ROOT=${HOLONICS:-.}; W=$ROOT/.local/wt/lead/.local/run; B=$W/widths/e5x8/athena
U=$ROOT/.local/wt/section-edge/.local/run/gsm8k/UNITS0; K=$ROOT/.local/wt/field-card/.local/run/KEYS8; C=$W/wave/CODEC_M; T=$W/prose/store600w.tsv; S=$W/lineL/step_74/MEAN.100
sha() { sha256sum "$1" | cut -c1-64; }
out="$W/prose/sread_L74"; rm -rf "$out"
( flock -w 600 8 || exit 76; env -i HOME=$HOME RAYON_NUM_THREADS=12 timeout 1800 $B host complete-language read-strand-states $U $(sha $U) $K $(sha $K) $C $(sha $C) "$T" $(sha "$T") "$S" $(sha "$S") "$out" 2>&1 | tail -1 ) 8>$ROOT/.local/host.lock
