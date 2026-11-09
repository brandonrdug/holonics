#!/bin/bash
# The ring join with the carried walk and the walk's heat, on the card against the host: parity-field as parity.sh (K 4,
# three sections, eight withheld problems, one write of eight sweeps), now also the writer as one passage (bands carried across
# every read, two refine passes) through both. Projection: parity.sh read 632 s; the carried write's host part about the
# plain write's (103 s): 750 s, deadline 1,100 s. Then the writers' timing on lap 24's state (long114 seg10 STATE.1, opened at
# rest), held problems 0-31 given held's lengths, one refine pass, each walk: projection 50 s (the plain) and 100 s (the
# carried), deadline 300 s each. RTX 4080 SUPER under .local/gpu.lock; host 8 threads.
set -u
ROOT=/home/b/Workspaces/holonics; G=$ROOT/.local/wt/section-edge/.local/run/gsm8k
K=$ROOT/.local/wt/field-card/.local/run/KEYS8; O=$ROOT/.claude/worktrees/agent-a13ec5bd2223f5beb/.local/ring-join; BIN=$O/field_pass
R=$ROOT/.local/wt/qgchgu-sampler/.local/run; P=$ROOT/.local/data/python-codes-25k/passage; F84=$R/2026-11-05-code84
U0=$ROOT/.local/wt/section-edge/.local/run/gsm8k/UNITS0
M="python3 -I $ROOT/.local/wt/field-card/.local/run/dispersing/measure.py"
sha() { sha256sum "$1" | cut -c1-64; }
export RAYON_NUM_THREADS=8
exec 9>$ROOT/.local/gpu.lock
flock -w 3600 9 || { echo "PARITY LOCK_BUSY"; exit 75; }
echo "# binary sha $(sha $BIN) lock taken $(date -u +%H:%M:%S)"
T="$G/UNITS0 $(sha $G/UNITS0) $G/TRAIN.txt $(sha $G/TRAIN.txt) $G/HELD128.txt $(sha $G/HELD128.txt) $K $(sha $K)"
cd $O
FIELD_PARITY_PACE=8 $M parity2 timeout 1100 $BIN parity complete-language parity-field $T 32 4 8 2 32 4 16 3 8 1 1 8 8 > $O/parity2.log 2>&1
grep -E 'FIELD_PARITY_DONE|FIELD_PARITY_WRITE|FIELD_PARITY_CARRIED|FIELD_PARITY section|MEASURE|refused|rror|panic' $O/parity2.log | sed -E 's/ (rows|reads|first|deposited|halvings|next|pace_nonzero|kappa)=[^ ]*//g' | cut -c1-300
echo "PARITY exit $(date -u +%H:%M:%S)"
S=$R/2026-11-06-long114/seg10/STATE.1; CODEC=$F84/dev/CODEC; E=$R/2026-11-06-long114/HELD_ENDS.tsv; U="$U0 $(sha $U0)"
export FIELD_CLOCK_BARE=1
for walk in length carried; do
  rm -rf $O/time_$walk
  FIELD_WRITER_LENGTHS=$E FIELD_WRITER_RUN_BITS=1 $M time_$walk timeout 300 $BIN train complete-language $walk-field $S $(sha $S) $CODEC $(sha $CODEC) $U $P/HELD128.txt $(sha $P/HELD128.txt) 32 2062 1 3000000 $O/time_$walk > $O/time_$walk.log 2>&1
  echo "== $walk"; grep -E '^FIELD_LENGTH|^FIELD_WALK|^FIELD_HEAT |^MEASURE|rror|panic|refused' $O/time_$walk.log | cut -c1-220
done
echo "TIMING exit $(date -u +%H:%M:%S)"
