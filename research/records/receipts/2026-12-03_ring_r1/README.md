# R1, the ring: its law, its card path and its parity

The lead, December 3. The order and its guess are the Opus lead's (`formal/r1/ORDER.md`, fixed at 19:36 UTC and amended at 19:58 and
20:22 UTC, before any of R1 trained). The law stands in `crates/engine/src/field/ring.rs` and in THE_ENGINE's pipeline section. The
paths below that start with `.local/` are under the worktree and are not tracked.

## What was built

- **The host law** (`field/ring.rs`). A figure is a maximal run of places off the chart's ground inside a unit.
  - On each ring `q = 7, 9, 11, 13` the figure carries a density over `ℤ/q`, reset at a ground or a mark.
  - At every other place the density steps by a permutation through the stride's face, then the written symbol's located kernel.
  - Each unit keeps its last four closed figures as stores.
  - Three addresses over the stores (Gibbs weights from her read, read with the stride at the figure's first place) mix two operands
    and an operator. The operator's last class indexes a density over four slots, and `Q = Σ_o w_o T_o(A, B)` predicts the closing
    residue.
  - At every compared place her face is joined by the closure against its foil, `z = log₂(1 − g + g 2^L)`, where
    `L = Σ_q (log₂ q⟨P_a, Q⟩ − log₂ ΣP_a ΣQ)` is taken in integers.
  - Founded at zero the joined face is hers, bit for bit.
- **The field.**
  - `Constitution::ring` is laid last in the material, with its families and fan-ins.
  - The strand pass joins it, and the reverse substitutes its residual in the plain, switched and met branches. It is refused beside
    the vote, the heard second face, a level's join or a unit bank.
  - The switch's rows read the joined face.
  - `Learner::with_ring` and the words `found-ring` and `read-ring-parts`.
  - `DENSITY_BITS` (identity, `MOVE_BITS`) has its row in WIDTHS.tsv.
- **The card.** Once her faces stand, her faces and her reads are fetched. Each strand passage is scanned on the host beside the card,
  the regions in parallel and the rows read once a batch. The joined faces are written back over hers, so every later reader reads the
  joined face, and the return is kept for the run's end.

## Controls (gate 2)

Eighteen ring tests pass in `holonics-engine`, among them:

- Founded at zero, the joined face is hers at every compared place, and the strand's covector before the ring is the field's, bit for
  bit.
- A planted ring (each digit's kernel at its value, stride ten, operands S4·S2 through `*`'s table) makes a flat face pick the true last
  digit of 345 × 6.
- The ring's return matches the code's central difference on every block sampled: kernels, operators, tables, slopes and biases. This
  holds in the module and in the strand pass.

## The card's parity

`parity-store` on 3 of the line's sections ran from F2's step-6 end state, with a ring whose every block is drawn
(`.local/run/r1/rows_planted.txt`).

1. **First run** (e5wl at 106812e0d): DIFFERS on 7,262 sites. The card joined the law's regions that are not read by two streams, which
   the host reads with no ring.
2. **Second run** (75108e64c): faces, covector and codes are EQUAL. `switch_rows` still differed, because the host's rows for the key's
   gain read her switched face where the return read the joined one.
3. **Third run** (e5wl at 99d850fc2), 21:09 to 21:17 UTC:

       STORE_PARITY method=read_and_return_opening calls=3 unequal=0 card_ms=6827 host_ms=435111
       STORE_PARITY method=switch_rows calls=3 unequal=0 card_ms=0 host_ms=4150
       STORE_PARITY_DONE calls=6 unequal=0 unequal_sites=0 unequal_entries=0 first=- EQUAL

**Time.** The ring's scan beside the card took about 1.3 s a section (6,827 ms for three, against 2,814 ms without the ring). The
projection was 0.2 to 0.3 s. The first card path formed the rows' densities at every place and figure, about 17 s a section, before
they were read once a batch.

## Gate 1

On 99d850fc2: `GATE1_EXIT 0`, 43 of 43, at 21:19:42 UTC. The engine's host tests passed (245) with 14 ignored. The width census holds
at 127 literal shifts in the engine; the ring's shifts are named from their widths.

## Gate 3

`bash tools/gate_engine.sh` against `LINE_W109R_SHARES` with e5wl and every new part off. It ran 21:29 to 21:40 UTC under the card's and
the host's locks, between the arm's step-0 writes and its first step:

    GATE_PARITY_FAMILIES covered
    GATE_REPRO sections=24 line_lines=24 equal=24 EQUAL
    GATE_READ_AT places=2000 against=reference
    GATE_READ cavity.tsv EQUAL
    GATE_WRITER forms.written EQUAL
    GATE_ENGINE EQUAL

## The arm

The arm and its control run from F2's step-6 mean, both with `binary` in their terrain. The arm's ring is founded from the Opus lead's
fitted line (`.local/run/r1/rows_fit.txt`, sha `ec68ffda…`). The run is `.local/run/r1/r1arm.sh`, and it is scored at its third step by
the order's guess.

**Scored at step 3** (December 4, 00:17 UTC), against the control at its step-3 mean. A's cavity and loudness at step 3 and the ring dump
were cut by the Opus lead at 23:51 UTC, since R1 leaves the line however they read.

- (a) misses: first departures at any answer digit of the 48 longer chains are C 14, A 13 (they were C 18, 18 and A 15, 12 at steps 1 and
  2; at step 0, before training, C 11 and A 14).
- (b) misses: whole chains of two places or more, 2 of 48 on each side.
- (c) misses: binary records written whole, C 0 and A 2 of 143, A's two the plain one-place products.
- (e) misses: the lined panel's difference fell from 53 to 46, close-digits from 31 to 27, close-capitals from 15 to 11; the code panel
  from 226 to 221.
- The lowercase reversals at step 3: C 25 of 32, A 24.

## R1b, the ring founded at place value

The Opus lead's order (`formal/r1/ORDER_R1b.md`, fixed at 23:46 UTC before any card read of R1b): R1's arm with one change, the
founding line `.local/run/r1/rows_r1b.txt` (sha `1cc2b4dc…`), the Bombe's menu solved as a linear system on each ring. It ran on e5wl
from R1's control state with that line founded (`.local/run/r1/r1b.sh`, 00:17:37 to 00:56:54 UTC), steps 0 to 2 writing the worked
chains and the lined moves, step 3 every panel; R1's control is its control.

| step | first departures at an answer digit (R1b / R1's arm / control) | whole chains of 56 (R1b / A / C) | lowercase reversals of 32 (R1b / C) |
|---|---|---|---|
| 0 | 10 / 14 / 11 | 7 / 3 / 3 | 22 / 20 |
| 1 | 11 / 15 / 18 | 4 / 2 / 1 | 22 / 20 |
| 2 | 9 / 12 / 18 | 5 / 8 / 5 | 22 / 23 |
| 3 | 12 / 13 / 14 | 9 / 8 / 8 | 27 / 25 |

At step 3: (a) misses (12 against a bar of 7), (b) misses (3 whole chains of two places or more against the control's 2, a bar of 5),
(c) misses (1 of 143), (e) misses on the one-move kinds (the plain panel's product-w1 18 to 10, the lined panel's difference 53 to 49),
the code panel holds (227 against 226). Deposition moved R1b's kernels by 41% of their founded magnitude (40 nonzero entries to 9,632),
R1's by 0.42%. R1b does not enter the line.

## The faster scan and return (a4285460b)

A uniform kernel's term is read as zero without its logs (its ratio is one), each place's sums are taken once, and the kernel's return
runs with no allocation. Build e5wm. The hold (`.local/run/r1/speed.sh`) ran 00:57 to 01:07 UTC on December 4, under the card's and the
host's locks with the card's process list empty.

- **Bits.** e5wm trained R1 arm step 1 whole from its founded state: `GATE_REPRO sections=100 line_lines=100 equal=100 EQUAL`, the
  save at k = 100 EQUAL, and its STATE.100 and MEAN.100 equal step 1's byte for byte.
- **Time.** After a declared warm-up, eight runs of 20 sections from the founded state in the order control, build, build, control,
  control, build, build, control; each run's median section over sections 1 to 19:

      control (e5wl)  2,225  2,230  2,230  2,277 ms
      build   (e5wm)  1,888  1,910  1,895  1,927 ms

  The control's spread is 52 ms and the build's 39 ms; the build saves about 330 ms a section (0.85 of the control). The guess fixed
  before the read (G-S1, 23:25 UTC: about 1.6 s against 2.3 s) missed. The shortcut pays only while a kernel is flat, and deposition fills
  the founding's zero kernels within the first sections (2,920 nonzero entries at the founding, 9,396 at step 1), so the gain is mostly
  the place's sums and the return (`agent-inferred`).
- **Gate 1** on the branch with main merged (a9afbd42b): `GATE1_EXIT 0` at 01:11:18 UTC on December 4, 43 gates of 43; the engine's host
  tests 245 passed with 15 ignored; the width census holds at 127 literal shifts in the engine. No kernel changed and the bits run above
  is the ring's own reproduction, so gate 3 was not run again (the line's state carries no ring, so its reproduction does not reach the
  scan; `agent-inferred`).

## R2: the check one place ahead (the build)

The Opus lead's order (`formal/r2/ORDER_R2.md`, fixed 02:43 UTC on December 4). Where the ring's rows carry `located` (the symbols the
menu found a pivot for) and `ahead` (a head over her read), each compared place also weighs a figure that closes one place after the
candidate: `P_ac = K_c ⋆ perm(P_a)`, `L(ac) = Σ_q log₂ q⟨P_ac, Q⟩`, `r1(a) = log₂ mean_c 2^L(ac)`, `(open, g0, g1) = softmax₂(0, h0, h1)`
and `z(a) = log₂(open + g0 2^L(a) + g1 2^r1(a))` (`field/ring.rs`: `ahead_read`, `ahead_closure`, the forward in `scan_with` and the
chain back in `returned`). Where `g1` reads zero at a place the place takes R1d's join and return unchanged. Rows without the two lines
are R1d's in their material and their text. The card path is unchanged: it calls the host's scan and return. Build e5wn (with
`write-cross-rows … shown|rules`).

- **Controls (gate 2).** Three new tests in `holonics-engine`:
  - a shut ahead head is the join without it, bit for bit, in the scan, the codes and the return, and the rows' text with the two lines
    reads back;
  - planted rows with the gate shut and the ahead head open make the joined face favour `4`, the true leading digit of `8 * 6 = 48`, at
    its first place, by more than 64 times every other digit;
  - the return matches the code's central difference on every entry of the ahead head and a sample of every block.
- **The ruler's time** (350 places of the line's alphabet, the ahead head weighing all 349 compared places): the scan 52 ms against 37
  without it, the return 68 ms against 40.
- **R1d's law reproduced.** R1d's rows with `located 20 … 29` and the ahead head's bias at the floor, founded on P1c's state, trained 30
  sections: `GATE_REPRO sections=30 line_lines=30 equal=30 EQUAL` against R1d's step 1 (03:17:55 UTC).
- **The card's parity**, P1's step-6 mean with planted R2 rows (every block drawn, the ahead head weighing every place), 3 sections,
  03:25 UTC: `read_and_return_opening unequal=0`, `switch_rows unequal=0`, `STORE_PARITY_DONE … EQUAL` (card 8,858 ms, host 421,801 ms).
- **Gate 1.** `GATE1_EXIT 0` at 03:28:28 UTC; the engine's host tests 248 passed with 15 ignored.
- **Gate 3 was not run.** The line's state carries no ring, so its reproduction does not reach the change; the reproduction of R1d above
  is the ring's own (`agent-inferred`).

## The writer that ends at a departure (December 4)

`write-next … departs` ends a row at its first place that departs from its reference, or once it has written the reference whole, and
drops the ended rows from the batch. From P1c's step-3 mean (build e5wp) against P1c's own full writes: the rules panel 524.6 s → 25.7 s,
binary 171.5 s → 4.8 s, chains 34.4 s → 5.2 s; all 344 rows agree with the full write up to and including their first departure, and the
rows written whole are equal (13, 1 and 4). The panels shown whole (prose, lined, plain) are written whole.

## The write-back: the ring written into the medium (arms A, A2, A3)

The Opus thread's orders of December 4 (04:09, 04:46 and 05:13 UTC). Where the ring's rows carry a `write` line (two encodings `E_w` and
`E_q`, `[Σq][D]` each on `2^(−24)`), the ring joins no face: each figure opens on the medium at the place before its first place (read as
her read is), its closed densities go into the medium through `E_w` at the place where it closes (known and open site), and its prediction
through `E_q` at each of its places (open site), before the ticks; her field deposits from her own face, and the ring takes the medium's
covector at its sources (`field/ring.rs`: `scan_written`, `returned_written`; on the card in `resident.rs` and `adjoint.rs`, in the host's
strand pass in `contact.rs`). `news` writes each density's news over its flat part, `q (P − P₀)` a ring; `held` keeps the ring's own rows
at their founding so only the encodings deposit.

- **Controls.** Founded at zero the write-back writes nothing and each figure reads the medium at the place before it; its return matches
  the central difference of a reading of its sources on 81 of 81 sampled entries; writing news, a flat ring writes exactly zero and the
  return matches on 11 of 11; a held ring's covector is zero on every entry but the encodings'.
- **E = 0.** Arm A's and A2's first section equal P1c's step 1 (`GATE_REPRO … equal=1`); the encodings first move in its deposit.
- **Gate 1.** `GATE1_EXIT 0` at 05:23:45 UTC; the engine's host tests 253 passed with 15 ignored (the width census at 127 literal shifts).
- **The host's return** (05:31 UTC). The host's adjoint now returns the medium's covector at the write-back's sources as the card does
  (`adjoint.rs`: `strand_returned_opening` writes `dx` and calls `returned_written`), so the host is the write-back's reference.
- **The card's parity**, A3's step-1 state with the write-back founded (`news held`, build e5wu), 3 sections, 05:36 UTC:
  `read_and_return_opening unequal=0`, `switch_rows unequal=0`, `STORE_PARITY_DONE … EQUAL` (card 3,580 ms, host 423,436 ms).
- **A reader of the ring's closures** (`read-ring-covectors`, `ruler::ring_closure_covectors`): at each closing site, the medium's
  covector at the place the ring writes, with her own comparison withheld, beside the ring's closed news (`ring::closed_news`). It leaves
  the state's bytes as they were.
- **Gate 1 of the host's return and the reader.** `GATE1_EXIT 0` at 05:56:53 UTC; the engine's host tests 253 passed with 15 ignored.
