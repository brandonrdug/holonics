#!/bin/bash
# The observatory's read (the lead, December 5): her read after each tick and her circles' gates at every place of panel.tsv (every kind
# she reads, images and sound included, and her own prose writes beside the references), at line L's step-74 mean, by the CPU reader
# (the only one that writes every place's read and gates), under the memory lock.
ROOT=${HOLONICS:-.}; W=$ROOT/.local/wt/lead/.local/run; B=$W/widths/e5x8/athena
U0=$ROOT/.local/wt/section-edge/.local/run/gsm8k/UNITS0; K=$ROOT/.local/wt/field-card/.local/run/KEYS8; C=$W/wave/CODEC_M; T=$W/obs/panel.tsv
S=$W/lineL/step_74/MEAN.100
sha() { sha256sum "$1" | cut -c1-64; }
o=$W/obs/L74; rm -rf "$o"
( flock -w 600 8 || exit 76; env -i HOME=$HOME RAYON_NUM_THREADS=16 timeout 1800 $B host complete-language read-strand-states $U0 $(sha $U0) $K $(sha $K) $C $(sha $C) $T $(sha $T) $S $(sha $S) "$o" 2>&1 | tail -1 ) 8>$ROOT/.local/host.lock
