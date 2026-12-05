#!/bin/bash
# The observatory (the lead, December 5): one read of everything she does on a saved state, every kind she reads together (nine text
# slices, images, sound) and her own writing read as the same activity. usage: observatory.sh STATE TAG
#  1. persistence: her writer continues 160 prompts of ten kinds 256 places (card, about 3 min); each window named by kind (persist.py);
#  2. geometry and motion: her read and circles at every place of the panel (CPU reader, about 4 min); geometry.py;
#  3. organs: every head's contact row at every tick and place of the small panel (CPU reader, under a minute); organs.awk, organs_table.py.
# The panels (panel.tsv, panel_small.tsv, persist.tsv) are built once from the store's held documents and the prose writes (build.py,
# build_persist.py); they are private and stay on the PC.
set -o pipefail
ROOT=${HOLONICS:-.}; W=$ROOT/.local/wt/lead/.local/run; O=$W/obs; B=$W/widths/e5x8/athena
U0=$ROOT/.local/wt/section-edge/.local/run/gsm8k/UNITS0; K=$ROOT/.local/wt/field-card/.local/run/KEYS8; C=$W/wave/CODEC_M
ST=$(cat $W/facets/g1/STORE); S=$1; T=$2; D=$O/$T; mkdir -p $D
sha() { sha256sum "$1" | cut -c1-64; }
( flock -w 1800 9 || exit 75; env -i HOME=$HOME PATH=/opt/cuda/bin:$PATH timeout 1800 $B train complete-language write-next $U0 $(sha $U0) $K $(sha $K) $C $(sha $C) $O/persist.tsv $(sha $O/persist.tsv) 256 $D/w_persist $S $(sha $S) > $D/w_persist.log 2>&1 ) 9>$ROOT/.local/gpu.lock || echo "OBS $T write failed"
(cd $O && python3 persist.py $ST $D/w_persist/forms.written > $D/persist.out)
( flock -w 1800 8 || exit 76
  env -i HOME=$HOME RAYON_NUM_THREADS=16 timeout 1800 $B host complete-language read-strand-states $U0 $(sha $U0) $K $(sha $K) $C $(sha $C) $O/panel.tsv $(sha $O/panel.tsv) $S $(sha $S) $D/states > $D/states.log 2>&1
  env -i HOME=$HOME RAYON_NUM_THREADS=16 timeout 1800 $B host complete-language read-strand-states $U0 $(sha $U0) $K $(sha $K) $C $(sha $C) $O/panel_small.tsv $(sha $O/panel_small.tsv) $S $(sha $S) $D/rows rows > $D/rows.log 2>&1 ) 8>$ROOT/.local/host.lock || echo "OBS $T read failed"
(cd $O && python3 geometry.py $D/states > $D/geometry.out)
(cd $D && awk -F'\t' '{split($2,a,":"); k=(a[1]=="write"||a[1]=="ref")?a[1]:a[2]; print $1"\t"k}' rows/rows.tsv | sort -u -n > rows_kind.tsv && awk -f $O/organs.awk rows/shares.tsv | sort > organs.tsv && python3 $O/organs_table.py organs.tsv > organs.out)
rm -f $D/states/gates_0.i64 $D/states/gates_1.i64 $D/states/gates_2.i64 $D/rows/shares.tsv
echo "OBS $T done $(date -u +%H:%M:%S)"
