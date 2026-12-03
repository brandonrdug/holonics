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
