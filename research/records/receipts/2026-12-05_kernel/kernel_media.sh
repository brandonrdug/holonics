#!/bin/bash
# The composed kernel (the lead, December 5): for one written place at a time (a row's at=P), the covector her reverse returns from that
# place's comparison alone to every site of the passage at every tick (read-strand-tension known, on the card): how far, and through
# which ticks, what she writes at a place reaches back into the passage. Her own quantities, integers on 2^-24.
ROOT=${HOLONICS:-.}; W=$ROOT/.local/wt/lead/.local/run; B=$W/widths/e5x9/athena
U0=$ROOT/.local/wt/section-edge/.local/run/gsm8k/UNITS0; C=$W/wave/CODEC_M; T=$W/kernel/targets_media.tsv; S=$W/lineL/step_74/MEAN.100
sha() { sha256sum "$1" | cut -c1-64; }
o=$W/kernel/M74; rm -rf "$o"
( flock -w 1800 9 || exit 75; env -i HOME=$HOME PATH=/opt/cuda/bin:$PATH timeout 1800 $B train complete-language read-strand-tension $U0 $(sha $U0) $C $(sha $C) $T $(sha $T) $S $(sha $S) "$o" known 2>&1 | grep -E 'DONE|rror|efused|panic' | cut -c1-160 ) 9>$ROOT/.local/gpu.lock
