#!/bin/bash
# Arm of the dwell with junctions, read at pass 125 and its end: the 96 held sums written (card), the junctions' return zeroed and written
# again, and her reads at every place of the fitted sums (CPU reader, memory lock) for the presence ruler.
ROOT=${HOLONICS:-.}; W=$ROOT/.local/wt/lead/.local/run; D=$W/dwellJ; B=$W/widths/e5x8/athena
U=$ROOT/.local/wt/section-edge/.local/run/gsm8k/UNITS0; K=$ROOT/.local/wt/field-card/.local/run/KEYS8; C=$W/wave/CODEC_M; P=$W/temper/held96.tsv
sha() { sha256sum "$1" | cut -c1-64; }
card() { env -i HOME=$HOME PATH=/opt/cuda/bin:$PATH "$@"; }
( flock -w 1800 9 || exit 75
  rm -f "$D/STATE.dw.z"; card $B train complete-language zero-triad-return "$D/STATE.dw" $(sha "$D/STATE.dw") "$D/STATE.dw.z" | grep ZERO
  for pair in "p125:$D/STATE.dw.p125" "p150:$D/STATE.dw" "p150z:$D/STATE.dw.z"; do tag="${pair%%:*}"; S="${pair#*:}"; rm -rf "$D/w_$tag"
    card timeout 900 $B train complete-language write-forms $U $(sha $U) $K $(sha $K) $C $(sha $C) $P $(sha $P) 8 "$D/w_$tag" "$S" $(sha "$S") 2>&1 | grep -E 'FORMS_WRITE_DONE|rror' | cut -c1-120
  done
) 9>$ROOT/.local/gpu.lock
T=$W/dwell/fit_sums.tsv
for pair in "p150:$D/STATE.dw" "p150z:$D/STATE.dw.z"; do tag="${pair%%:*}"; S="${pair#*:}"; out="$D/sread_$tag"; rm -rf "$out"
  ( flock -w 600 8 || exit 76; env -i HOME=$HOME RAYON_NUM_THREADS=12 timeout 1200 $B host complete-language read-strand-states $U $(sha $U) $K $(sha $K) $C $(sha $C) "$T" $(sha "$T") "$S" $(sha "$S") "$out" 2>&1 | tail -1 ) 8>$ROOT/.local/host.lock
done
