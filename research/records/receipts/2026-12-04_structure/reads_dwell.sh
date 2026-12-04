#!/bin/bash
# Pathway reads on a state (the lead, December 4): on the 96 held sums written whole, each answer digit's contact rows by tick and head
# (read-strand-states rows) and the carry circles' gates (read-strand-states), on the CPU reader (the only one that writes these rows;
# 96 rows of about 13 places, seconds), under the memory lock. usage: reads.sh TAG STATE
ROOT=${HOLONICS:-.}; W=$ROOT/.local/wt/lead/.local/run; D=$W/dwell; B=$W/widths/e5x7/athena
U=$ROOT/.local/wt/section-edge/.local/run/gsm8k/UNITS0; K=$ROOT/.local/wt/field-card/.local/run/KEYS8; C=$W/wave/CODEC_M; T=$D/held96w.tsv
sha() { sha256sum "$1" | cut -c1-64; }
case "$1" in *" "*|"") echo "reads.sh: a tag with a space"; exit 2;; esac; rm -rf "$D/rows_$1" "$D/gates_$1"
( flock -w 600 8 || exit 76
  env -i HOME=$HOME RAYON_NUM_THREADS=12 timeout 900 $B host complete-language read-strand-states $U $(sha $U) $K $(sha $K) $C $(sha $C) $T $(sha $T) $2 $(sha $2) $D/rows_$1 rows | tail -1
  env -i HOME=$HOME RAYON_NUM_THREADS=12 timeout 900 $B host complete-language read-strand-states $U $(sha $U) $K $(sha $K) $C $(sha $C) $T $(sha $T) $2 $(sha $2) $D/gates_$1 | tail -1
) 8>$ROOT/.local/host.lock
