#!/bin/bash
# Her writer continues every row of persist.tsv 256 places (write-next, line L's step-74 mean, on the card): whether she keeps writing the
# kind she was given (text of a register, an image, a sound) and how far from the prompt she leaves it.
ROOT=${HOLONICS:-.}; W=$ROOT/.local/wt/lead/.local/run; B=$W/widths/e5x8/athena
U0=$ROOT/.local/wt/section-edge/.local/run/gsm8k/UNITS0; K=$ROOT/.local/wt/field-card/.local/run/KEYS8; C=$W/wave/CODEC_M; P=$W/obs/persist.tsv
S=$W/lineL/step_74/MEAN.100
sha() { sha256sum "$1" | cut -c1-64; }
o=$W/obs/w_persist; rm -rf "$o"
( flock -w 1800 9 || exit 75; env -i HOME=$HOME PATH=/opt/cuda/bin:$PATH timeout 1800 $B train complete-language write-next $U0 $(sha $U0) $K $(sha $K) $C $(sha $C) $P $(sha $P) 256 "$o" "$S" $(sha "$S") 2>&1 | grep -E 'NEXT_WRITE_DONE|rror|efused|panic' | cut -c1-160 ) 9>$ROOT/.local/gpu.lock
