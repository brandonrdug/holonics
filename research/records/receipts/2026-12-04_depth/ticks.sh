#!/bin/bash
# Depth read (the lead, December 4): line L's step-74 mean with its one constitution applied 4, 6 and 8 times (the declaration's ticks; a
# tick's contacts reach five places, so 4 ticks reach 20), no training; the plain panel (64 sums, 32 products of each width 1 to 5) written
# by write-next, each answer read place by place from the units (depth.py). Its question: are her middle digits, which wait on a carry
# chain two or more places deep, bounded by how many times her constitution is applied before she writes? About a minute a write.
ROOT=${HOLONICS:-.}; W=$ROOT/.local/wt/lead/.local/run; D=$W/depth; B=$W/widths/e5x7/athena
K=$ROOT/.local/wt/field-card/.local/run/KEYS8; U0=$ROOT/.local/wt/section-edge/.local/run/gsm8k/UNITS0; C=$W/wave/CODEC_M; P=$W/probe/X/panel_x_w.tsv
S=$W/lineL/step_74/MEAN.100
sha() { sha256sum "$1" | cut -c1-64; }
for T in 4 6 8; do
  st=$D/L74_t$T; awk -v T=$T 'NR==2{ $8=T } {print}' "$S" > "$st"
  [ "$(sed -n 2p "$st" | cut -d' ' -f8)" = "$T" ] || { echo "TICKS_BAD $T"; exit 1; }
  o=$D/w_t$T; rm -rf "$o"
  ( flock -w 1800 9 || exit 75; env -i HOME=$HOME PATH=/opt/cuda/bin:$PATH timeout 1200 $B train complete-language write-next $U0 $(sha $U0) $K $(sha $K) $C $(sha $C) $P $(sha $P) 32 "$o" "$st" $(sha "$st") > "$o.log" 2>&1; echo "TICKS $T exit=$? $(grep -hE 'NEXT_WRITE_DONE|rror|efused|panic' $o.log | head -1 | cut -c1-140)" ) 9>$ROOT/.local/gpu.lock
done
