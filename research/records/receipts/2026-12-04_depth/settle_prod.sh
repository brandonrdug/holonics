#!/bin/bash
# Does settling name the middle digits (the lead, December 4): her read after each of 8 applications of line L step 74 on 3,000 products (prod3000.tsv).
# on the 96 held sums, by the CPU reader (the only one that writes reads after every tick), under the memory lock. Read by settle.py.
ROOT=${HOLONICS:-.}; W=$ROOT/.local/wt/lead/.local/run; B=$W/widths/e5x7/athena
U0=$ROOT/.local/wt/section-edge/.local/run/gsm8k/UNITS0; K=$ROOT/.local/wt/field-card/.local/run/KEYS8; C=$W/wave/CODEC_M; T=$W/depth/prod_places.tsv
sha() { sha256sum "$1" | cut -c1-64; }
st=$W/depth/L74_t8; o=$W/depth/states_places; rm -rf "$o"
( flock -w 600 8 || exit 76; env -i HOME=$HOME RAYON_NUM_THREADS=12 timeout 900 $B host complete-language read-strand-states $U0 $(sha $U0) $K $(sha $K) $C $(sha $C) $T $(sha $T) "$st" $(sha "$st") "$o" 2>&1 | tail -1 ) 8>$ROOT/.local/host.lock
