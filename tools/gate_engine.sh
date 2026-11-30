#!/usr/bin/env bash
# Gate 3 for the engine (docs/plans/THE_CONSOLIDATION.md §8 and C2, #603): parity and reproduction against the line that trains.
#
#   bash tools/gate_engine.sh LINE BIN OUT
#
# LINE is a private file of shell assignments (under `.local/`, never committed) naming the store line's inputs as its chain names them:
#   U0 S K C C2 H   the units, the store directory, the keys, the read's codec, the training codec and the held passage;
#   FROM            the saved state a lap of the line trained from, and LAP_LOG that lap's log;
#   MEAN READ_OUT   a lap's mean state and the directory its own read-cavity wrote (its cavity.tsv);
#   PLACES          the read's places (the line's read script's count);
#   REF_PLACES REF_OUT  optional: a smaller count of places and a directory for the gate's own reference read (step 3, below);
#   TRAINS          the state the line trains now (its last lap's end, or the state its running arm trained from);
#   PARITY_FROM     optional: the state the parity reads, carrying every part of TRAINS (default FROM), with PARITY_S and PARITY_C2
#                   its store and training codec (default S and C2) and PARITY_LAP_LOG the log of a lap that trained from it;
#   PARITY_THREADS  optional: the host threads of the parity's reference (RAYON_NUM_THREADS; default every hardware thread).
# BIN is the athena build under test (release, the card's). OUT is a new scratch directory.
#
# Beside whatever else the card runs (Brandon, November 15 16:20: only a timing hold takes the card alone; a gate checks bits, which
# every sum of the engine, met at one grain and released once, makes the same on any schedule, and each run sizes its batches from the card memory free when it opens):
#   0. PARITY_FROM carries every part TRAINS does (tools/state_families.py: the carry, the opening, the mark, the fades, the level, its
#      units and the rest of the declaration's words), or the gate fails before the card runs;
#   1. parity-store on 3 of the line's sections from PARITY_FROM: every read asked of the card and of the host and compared whole
#      (STORE_PARITY_DONE ... EQUAL), and the run's STORE_SECTION lines equal to the lap's own (tools/reproduction.py) where a lap trained
#      from that state (FROM's, or PARITY_LAP_LOG); otherwise the 24 sections of step 2 are the reproduction;
#   2. train-store on 24 of the line's sections from FROM, the card alone: the lines equal to the lap's;
#   3. read-cavity on MEAN: its cavity.tsv equal byte for byte to the lap's own read. Where LINE names REF_PLACES and REF_OUT, a gate that
#      ends EQUAL writes its build's read of REF_PLACES places from MEAN into REF_OUT (once, where REF_OUT does not stand), and from
#      then on step 3 reads REF_PLACES places and compares them with that reference. A gate that reads the reference says so
#      (GATE_READ_AT). The reference stands for the inputs it was read from (its count, the units, the store, the keys, the codec
#      and MEAN, by their digests in REF_OUT/OF): under any other the gate reads the lap's own read again, and removing REF_OUT lets
#      the next gate that ends EQUAL write it anew.
# Why a reference of fewer places (November 30): the gate asks whether a build's read gives the bits the line's read gave, and never
# what the line's level is. On e5sm's gate of that day the read took about 20 of the gate's 28 minutes (11 slices of 20,000 places,
# about 115 s each, beside 8.4 minutes of parity and 0.4 of reproduction), and the lead gated three builds in one evening. A slice's
# read is cut afresh from stretch 1, whole stretches until its count of places (`held_stretches`), and every kind of read runs on
# every slice (the open place, the whole masks, the frontier, the strand, the copy, the later start), so a read of 2,000 places is the
# first tenth of each slice's stretches through the same code, about 12 s a slice. The chain of equality is the gate's own: the lap's
# read, a build equal to it at the line's count, and the reference that build wrote. What the short read cannot see is a difference
# that only a stretch past its count meets; the line's own read after each lap, at its full count, is where that would show.
# Why the parity reads its own state (November 28, the fade's parity): from November 24 the line trained the rings' fades while gate 3's
# parity read LINE_W109's state, whose declaration held none, so no gate compared the card's fade covector with the host's; on W134's
# state it read about 2.5% under the host's (the opening's comparison's share of it entered the card's covector once where each of a
# marked field's two reads returns it). A reproduction needs a lap that trained from its state, and a parity needs every part the line
# trains, so the two may read two states.
# Prints GATE_ENGINE EQUAL or DIFFERS; exits 0 or 1. Parity alone cannot see a change of law made on both realizations, and the
# reproduction alone cannot see a realization that agrees with the line by luck of the sections it read, so both are run.
# Projection (November 14): parity about 70 s a section on the host's side, the training 20 s, the read 310 s; about 9 minutes, and the
# deadline 30 minutes a step. On W134's state (November 28) the parity's host side took 272 s a section, 14 minutes for its 3; on
# W135c's end at every hardware thread it took 423 s and 310 s for its first two sections, held 14.2 GB resident and 17.4 GB of swap
# beside the lead's runs, and the kernel killed it in its third (16:43 UTC), so a LINE whose parity reads such a state names
# PARITY_THREADS: each thread folds its own covector over the material and holds its region's pass, so the resident set falls with
# the threads. Read on that state: 31.6 GB at 24 threads and about 17 GB at 10 (20:11 UTC, 847 s for the 3 sections), so about
# 6.6 GB beside about 1 GB a thread.
set -u -o pipefail
[ $# -eq 3 ] || { echo "usage: bash tools/gate_engine.sh LINE BIN OUT"; exit 2; }
LINE=$1; BIN=$2; OUT=$3
# shellcheck disable=SC1090
. "$LINE"
ROOT=$(cd "$(dirname "$0")/.." && pwd)
M="python3 -I $ROOT/tools/measure.py"
sha() { sha256sum "$1" | cut -c1-64; }
PARITY_FROM=${PARITY_FROM:-$FROM}; PARITY_S=${PARITY_S:-$S}; PARITY_C2=${PARITY_C2:-$C2}
if [ "$PARITY_FROM" = "$FROM" ]; then PARITY_LAP_LOG=${PARITY_LAP_LOG:-$LAP_LOG}; else PARITY_LAP_LOG=${PARITY_LAP_LOG:-}; fi
[ -n "${TRAINS:-}" ] || { echo "GATE_PARITY_FAMILIES refused: the LINE names no TRAINS (the state the line trains now)"; echo "GATE_ENGINE DIFFERS"; exit 1; }
python3 -I "$ROOT/tools/state_families.py" --covers "$PARITY_FROM" "$TRAINS" || { echo "GATE_ENGINE DIFFERS"; exit 1; }
mkdir "$OUT" || exit 2
status=0
# Step 3's count and what it is compared with: the lap's own read, or the reference a gate that ended EQUAL wrote.
AGAINST=lap
# A reference stands for the inputs it was read from (REF_OUT/OF: the count and the digests of the units, the store, the keys, the codec and MEAN).
of() { echo "$REF_PLACES $(sha "$U0") $(sha "$S/STORE.tsv") $(sha "$K") $(sha "$C") $(sha "$MEAN")"; }
if [ -n "${REF_PLACES:-}" ] && [ -n "${REF_OUT:-}" ] && [ -s "$REF_OUT/cavity.tsv" ] && [ "$(cat "$REF_OUT/OF" 2>/dev/null)" = "$(of)" ]; then AGAINST=reference; PLACES=$REF_PLACES; READ_OUT=$REF_OUT; fi
read_cavity() { env -i HOME="$HOME" PATH="$PATH" $M "$1" timeout 1800 "$BIN" train complete-language read-cavity "$U0" "$(sha "$U0")" "$S" "$(sha "$S/STORE.tsv")" "$K" "$(sha "$K")" "$C" "$(sha "$C")" "$2" "$MEAN" "$(sha "$MEAN")" "$3"; }
(
  echo "# gate begun $(date -u +%H:%M:%S)"
  echo "# parity: host threads ${PARITY_THREADS:-all}"
  env -i HOME="$HOME" PATH="$PATH" ${PARITY_THREADS:+RAYON_NUM_THREADS=$PARITY_THREADS} $M parity timeout 1800 "$BIN" parity complete-language parity-store "$U0" "$(sha "$U0")" "$PARITY_S" "$(sha "$PARITY_S/STORE.tsv")" prefix "$K" "$(sha "$K")" "$PARITY_C2" "$(sha "$PARITY_C2")" "$H" "$(sha "$H")" 3 3 1800000 "$OUT/parity" "$PARITY_FROM" "$(sha "$PARITY_FROM")" > "$OUT/parity.log" 2>&1
  echo "# parity: exit $? $(date -u +%H:%M:%S)"
  env -i HOME="$HOME" PATH="$PATH" $M repro timeout 1800 "$BIN" train complete-language train-store "$U0" "$(sha "$U0")" "$S" "$(sha "$S/STORE.tsv")" prefix "$K" "$(sha "$K")" "$C2" "$(sha "$C2")" "$H" "$(sha "$H")" 24 24 1800000 "$OUT/repro" "$FROM" "$(sha "$FROM")" > "$OUT/repro.log" 2>&1
  echo "# repro: exit $? $(date -u +%H:%M:%S)"
  read_cavity read "$PLACES" "$OUT/read" > "$OUT/read.log" 2>&1
  echo "# read: exit $? $(date -u +%H:%M:%S)"
)
grep -h "^STORE_PARITY" "$OUT/parity.log"
grep -q "^STORE_PARITY_DONE .* EQUAL$" "$OUT/parity.log" || status=1
if [ -n "$PARITY_LAP_LOG" ]; then
  python3 -I "$ROOT/tools/reproduction.py" "$OUT/parity.log" "$PARITY_LAP_LOG" 3 --no-save || status=1
else
  echo "GATE_PARITY_SECTIONS unread: no lap trained from the parity's state (the 24 sections below are the reproduction)"
fi
python3 -I "$ROOT/tools/reproduction.py" "$OUT/repro.log" "$LAP_LOG" 24 --no-save || status=1
echo "GATE_READ_AT places=$PLACES against=$AGAINST"
if cmp "$OUT/read/cavity.tsv" "$READ_OUT/cavity.tsv"; then echo "GATE_READ cavity.tsv EQUAL"; else echo "GATE_READ cavity.tsv DIFFERS"; status=1; fi
if [ $status -eq 0 ] && [ $AGAINST = lap ] && [ -n "${REF_PLACES:-}" ] && [ -n "${REF_OUT:-}" ]; then
  if [ -e "$REF_OUT" ]; then
    echo "GATE_REFERENCE unwritten: $(basename "$REF_OUT") stands for other inputs or without a read (remove it and the next gate that ends EQUAL writes it)"
  elif read_cavity reference "$REF_PLACES" "$REF_OUT" > "$OUT/reference.log" 2>&1 && [ -s "$REF_OUT/cavity.tsv" ]; then
    of > "$REF_OUT/OF"
    echo "GATE_REFERENCE written places=$REF_PLACES"
  else
    echo "GATE_REFERENCE unwritten: the read of $REF_PLACES places failed (reference.log)"
  fi
fi
# [the lead, November 30, the run-time thread's ask of 11:56 UTC] The writer on both realizations, where LINE names WRITER_FROM (a state whose
# forward has a term the training parity reads only on the training pass, as the heard rows' shares were) and WRITER_PANEL (a forms table,
# its codec WRITER_C, its units and keys the line's): `write-next` on the card and on the host, their `forms.written` equal byte for byte.
# Why: on November 30 the card's writer read the heard tick's scores as shares (the writer's forward stores no shares) while the training
# parity on the same block was EQUAL; the host's writer and the card's then agreed on 76 of 168 rows.
if [ -n "${WRITER_FROM:-}" ] && [ -n "${WRITER_PANEL:-}" ]; then
  WC=${WRITER_C:-$C}
  write_next() { env -i HOME="$HOME" PATH="$PATH" ${WRITER_THREADS:+RAYON_NUM_THREADS=$WRITER_THREADS} $M "writer_$1" timeout 1800 "$BIN" "$1" complete-language write-next "$U0" "$(sha "$U0")" "$K" "$(sha "$K")" "$WC" "$(sha "$WC")" "$WRITER_PANEL" "$(sha "$WRITER_PANEL")" 32 "$OUT/writer_$1" "$WRITER_FROM" "$(sha "$WRITER_FROM")" > "$OUT/writer_$1.log" 2>&1; }
  write_next train
  write_next host
  if cmp -s "$OUT/writer_train/forms.written" "$OUT/writer_host/forms.written"; then echo "GATE_WRITER forms.written EQUAL"; else echo "GATE_WRITER forms.written DIFFERS"; status=1; fi
fi
grep -h "^MEASURE" "$OUT"/*.log
echo "GATE_ENGINE $([ $status -eq 0 ] && echo EQUAL || echo DIFFERS)"
exit $status
