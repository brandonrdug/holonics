#!/bin/bash
# The ring join on the card against the host (parity-field, exact62's sampled read: 3 sections, 8 withheld problems, one write
# of 8 sweeps; D 32, H 4, n 8, still 2, f 32, now K 4, paces drawn): every face, covector entry (the resonators' four families
# among them), learner, row, share, current and near field read against the host. Projection: exact62's read 300 s at K 2,
# its host part about doubled at K 4: 600 s; deadline 900 s. RTX 4080 SUPER under .local/gpu.lock; host 8 threads.
set -u
ROOT=/home/b/Workspaces/holonics; G=$ROOT/.local/wt/section-edge/.local/run/gsm8k
K=$ROOT/.local/wt/field-card/.local/run/KEYS8; O=$ROOT/.claude/worktrees/agent-a13ec5bd2223f5beb/.local/ring-join; BIN=/home/b/Workspaces/holonics/.local/wt/qgchgu-sampler/.local/run/2026-11-09-todays-binary-on-nov6-state/field_pass
M="python3 -I $ROOT/.local/wt/field-card/.local/run/dispersing/measure.py"
sha() { sha256sum "$1" | cut -c1-64; }
export RAYON_NUM_THREADS=8
exec 9>$ROOT/.local/gpu.lock
flock -w 3600 9 || { echo "PARITY LOCK_BUSY"; exit 75; }
echo "# binary sha $(sha $BIN) lock taken $(date -u +%H:%M:%S)"
T="$G/UNITS0 $(sha $G/UNITS0) $G/TRAIN.txt $(sha $G/TRAIN.txt) $G/HELD128.txt $(sha $G/HELD128.txt) $K $(sha $K)"
cd $O
FIELD_PARITY_PACE=8 $M parity timeout 600 $BIN parity complete-language parity-field $T 32 4 8 2 32 4 16 1 8 1 1 8 8 > $O/parity_base.log 2>&1
grep -E 'FIELD_PARITY_DONE|FIELD_PARITY_WRITES|FIELD_PARITY section|MEASURE|refused|rror|panic' $O/parity_base.log | sed -E 's/ (rows|reads|first|deposited|halvings|next|pace_nonzero|kappa)=[^ ]*//g' | cut -c1-300
echo "PARITY exit $(date -u +%H:%M:%S)"
