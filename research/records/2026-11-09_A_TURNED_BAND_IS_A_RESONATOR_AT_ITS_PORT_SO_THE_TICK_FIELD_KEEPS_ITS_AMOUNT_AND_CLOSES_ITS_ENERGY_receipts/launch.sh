#!/bin/bash
# The ring join's acceptance lap (theory, November 9 18:05; branch claude/ring-join, the commit in BUILD): each turned band of the
# November 6 face field (hnn-field-v14, long114/seg10/STATE.1, lap 24) becomes a resonator at its port (hnn::ring's parametron:
# storage diag(K, C), one Cayley tick a field tick, a standing pump on the shells' in-phase axis, D, the port), the current y its
# arriving wave, its emission beta - (2/Y) omega what the site passes on and what the readout reads in place of the accumulated
# face (x = base + O s' + b_o); still heads pass their current through. The v14 state opens with the bands at rest and their
# material at its founding (C = 1/2, K = 2, D = p = 0), every learned family as saved.
#   1. train-field from STATE.1 for one segment (laps 25-26) with long114's laws and arguments (the join retires none of them:
#      no switch chooses the old accumulation). FIELD_BALANCE prints, per band at lap -1 (the opened state) and after each lap,
#      on the held regions: work = sum over ticks of (pump + port - dissipation) against change = E_Q(K) - E_Q(0), the chart
#      terms (their difference) and the summed certified bound, on 2^-57 and in real units. Every tick of every read (training's
#      too) is checked on the card to close within its bound, or the read is refused.
#   2. The writers given held's lengths on held problems 0-31 (as orders115/refine2.sh), judged: keyed, refine10 and refine40,
#      each through the release as it was and as one passage (the bands carried across its reads), with the walk's heat.
# Projection: long114's seg10 read 1,634 s for two laps (807 s its lap 0); the bands add one kernel a tick and its return
# (agent-inferred: a few percent), and three balance reads of the 128 held regions (forward only): about 1,750 s; the
# segment's own bound 2 x 1,074,568 ms + 300 s, outer 2,509 s. The writer: orders115's refine10 ran under its 900 s deadline,
# kept. Memory: long114's peak resident set (seg10.log's MEASURE line) on the host; the bands' buffers on the card are counted
# by the batch budget (read_octets). RTX 4080 SUPER under .local/gpu.lock (flock -w 3600); host threads as long114 ran.
set -u
ROOT=/home/b/Workspaces/holonics; W=$ROOT/.local/wt/qgchgu-sampler; P=$ROOT/.local/data/python-codes-25k/passage
K=$ROOT/.local/wt/field-card/.local/run/KEYS8; R=$W/.local/run; O=$R/2026-11-09-ring-join; BIN=$O/field_pass; F84=$R/2026-11-05-code84
U0=$ROOT/.local/wt/section-edge/.local/run/gsm8k/UNITS0
J=$R/2026-11-06-orders115
M="python3 -I $ROOT/.local/wt/field-card/.local/run/dispersing/measure.py"
sha() { sha256sum "$1" | cut -c1-64; }
T="$U0 $(sha $U0) $P/TRAIN.txt $(sha $P/TRAIN.txt) $P/HELD128.txt $(sha $P/HELD128.txt) $K $(sha $K)"
U="$U0 $(sha $U0)"; CODEC=$F84/dev/CODEC; E=$R/2026-11-06-long114/HELD_ENDS.tsv
FROM=$R/2026-11-06-long114/seg10/STATE.1
[ -x $BIN ] || { echo "MAIN no binary at $BIN"; exit 1; }
echo "# BUILD $(cat $O/BUILD 2>/dev/null) binary $(sha $BIN) from $(sha $FROM): $(sed -n 2p $FROM | cut -c1-60)"
# long114's laws (its launch.sh): the paths, the cut room, the held step, the bare clock; on the segment, the held growth and
# the step's transfer.
export FIELD_PATH_FAR_KEYED=1 FIELD_PATH_OPENING=1 FIELD_PATH_WRITER=1 FIELD_ROOM_CUT=1 FIELD_STEP_HELD=1 FIELD_CLOCK_BARE=1
exec 9>$ROOT/.local/gpu.lock; flock -w 3600 9 || { echo "MAIN LOCK_BUSY"; exit 75; }
echo "# lock taken $(date -u +%H:%M:%S)"
judge_write() { # DIR NAME
  grep -E '^FIELD_LENGTH|^MEASURE|rror|panic|refused' $1/$2.log | cut -c1-200
  python3 -I $J/collapse.py $P/HELD128.txt $1/$2/SAMPLE.tsv | head -1
  python3 -I $J/code_reading.py $P/HELD128.txt $1/$2/SAMPLE.tsv | sed -n 2p
  python3 -I $J/code_closure.py $P/HELD128.txt $1/$2/SAMPLE.tsv
}
L=1074568; SEG=$((2 * L + 300000)); OUTER=$((SEG / 1000 + 60))
echo "# lap bound $L ms, a segment $SEG ms, outer $OUTER s; seg started $(date -u +%H:%M:%S)"
rm -rf $O/seg
FIELD_GROWTH_HELD=1 FIELD_STEP_TRANSFER=1 $M seg timeout $OUTER $BIN train complete-language train-field $T 32 4 8 2 32 4 16 60 8 $L $L $SEG $O/seg $FROM $(sha $FROM) > $O/seg.log 2>&1
echo "seg rc $? $(date -u +%H:%M:%S)"
grep -E '^FIELD_(LAPS_HELD|STOPPED)|^FIELD_LAP |^FIELD_HELD|^FIELD_UNSEEN|^MEASURE|rror|panic|refused' $O/seg.log | sed -E 's/ sites=[0-9]+//' | cut -c1-240
echo "== the bands' balance (per band and lap: work = pump + port - dissipation against change = E_Q(K) - E_Q(0), on 2^-57)"
grep -E '^FIELD_BALANCE' $O/seg.log | sed -E 's/ (before|after|pump|port|dissipation)=-?[0-9]+//g'
grep -E '^FIELD_SECTION' $O/seg.log | sed -E 's/.* ms=([0-9]+)$/\1/' | awk '{n++; s+=$1} END {if (n) printf "sections mean ms %.0f over %d\n", s/n, n}'
S=$(ls -t $O/seg/STATE.* 2>/dev/null | grep -v stopped | head -1)
[ -n "$S" ] || { echo "MAIN no state"; exit 1; }
echo "# writers from $(basename $S) $(sha $S) started $(date -u +%H:%M:%S)"
# The writers on held problems 0-31 given held's lengths (as orders115/refine2.sh): the keyed sweeps alone, then 10 and 40
# refine passes; each through the release as it was (length-field, every read's bands at rest) and as one passage
# (carried-field, every read's bands carried from the last). FIELD_HEAT: the walk's Landauer heat a refine pass and a problem.
# Projection (orders115 and the November 9 resume, the old walk): the sweeps 36 s, a refine pass 10.5 s: keyed 40 s, refine10
# 145 s, refine40 460 s; the carried walk moves each read's bands to and from the card (about 70 MB a read each way), measured
# in CARRIED_TIMING below. Deadlines: 300 s, 900 s and 1,800 s, the carried walk's twice those.
for walk in length carried; do
  for rf in 0 10 40; do
    case $rf in 0) D=300;; 10) D=900;; *) D=1800;; esac
    [ $walk = carried ] && D=$((2 * D))
    N=${walk}_r$rf
    rm -rf $O/$N
    FIELD_WRITER_LENGTHS=$E FIELD_WRITER_RUN_BITS=1 $M $N timeout $D $BIN train complete-language $walk-field $S $(sha $S) $CODEC $(sha $CODEC) $U $P/HELD128.txt $(sha $P/HELD128.txt) 32 2062 $rf 3000000 $O/$N > $O/$N.log 2>&1
    echo "== $walk walk, refine $rf (keyed, held's lengths, held problems 0-31)"; judge_write $O $N
    grep -E '^FIELD_HEAT ' $O/$N.log | cut -c1-160
    grep -E '^FIELD_HEAT_TOTAL' $O/$N.log | awk '{print $2, $4, $6}' | tr '\n' ' '; echo
  done
done
echo "MAIN exit $(date -u +%H:%M:%S)"
