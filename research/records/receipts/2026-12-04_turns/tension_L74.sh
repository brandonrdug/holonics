#!/bin/bash
# Her code at every place of the store's 604 held rows (store600w.tsv) at line L's step 74, by the card's reader: the comparator for a
# premise read of what a word held whole would give her face (word_premise.py).
ROOT=${HOLONICS:-.}; W=$ROOT/.local/wt/lead/.local/run; B=$W/widths/e5x8/athena
U=$ROOT/.local/wt/section-edge/.local/run/gsm8k/UNITS0; C=$W/wave/CODEC_M; T=$W/prose/store600w.tsv; S=$W/lineL/step_74/MEAN.100
sha() { sha256sum "$1" | cut -c1-64; }
out="$W/prose/tens_L74"; rm -rf "$out"
( flock -w 1800 9 || exit 75; env -i HOME=$HOME PATH=/opt/cuda/bin:$PATH timeout 900 $B train complete-language read-strand-tension $U $(sha $U) $C $(sha $C) "$T" $(sha "$T") "$S" $(sha "$S") "$out" 2>&1 | grep -E 'STRAND_TENSION_DONE|rror' | cut -c1-160 ) 9>$ROOT/.local/gpu.lock
