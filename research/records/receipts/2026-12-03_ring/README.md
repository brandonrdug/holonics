# Receipts: R1's founding, the ring over every place (December 3)

R1 is the ring of the attention record of December 3 (§4, "What follows for the ring arm") and of the geometry record's §9 and §10.
It is a closure on rings 7, 9, 11 and 13, coprime to the radix, read over every place of every region. Its law is
`crates/engine/src/field/ring.rs` on the lead's branch. Its guess, its amendments and its founding are in the unfolding guesses
([`GUESSES.md`](../2026-12-02_unfolding/GUESSES.md), "R1"). Every read here is a ruler: floats on the host, on the lead's
`read-ring-parts` and `read-kind-parts` rows at F2's step-6 mean (`MEAN.100`, sha `7a571edf…`). The rows, the states and the
codec are private, stay under `.local/` on the PC, and nothing here holds them.

**The founding**, in the order the work ran (21:01 UTC). The line's sha256 is `ec68ffda0eb83e14…`. Its blocks are 10,280
kernels, 1,028 operators, 18,400 tables, 10,528 slopes and 47 biases.

1. [`r1_fit.py`](r1_fit.py), [`r1_fit.out`](r1_fit.out): the structure.
   - The model is `ring.rs`'s figure densities, stores and prediction, line for line, in floats.
   - It is fitted by the closure's contrast: each record's answer against the other answers in its batch (InfoNCE), weighed
     under the closed and the open hypothesis. Records are a compared figure after a `=` figure.
   - Rows: the worked and binary train halves. Decay is `1e-2` on the read slopes and `1e-3` on the tables.
   - The held half's gain stood at 1.7 bits a record (worked) and 2.0 (binary) from step 200 to step 800.
   - Without the table decay the worked records memorized: held went below zero while the fitted half rose past 5 bits.
2. [`r1_bombe.py`](r1_bombe.py), [`r1_bombe.out`](r1_bombe.out): the structure by loop closure over the records, one ring at a
   time.
   - It searches by coordinate ascent from 20 starts for the digits' pivots, the strides and the three addresses.
   - It scores the information, left one out, that the operands' residues give about the answer's residue.
   - On these rows it prefers maps that lump the digits 2 to 9 into one pivot. Those maps close the many records whose
     answers are made of 0s and 1s, and the decimal tables are too sparse for the radix to win.
   - The output shown is from that score. A second score, each answer against its one-digit near misses (`CONTRAST=1`, the
     default now), still put a lumped map above the radix. Neither result was founded.
3. [`r1_join.py`](r1_join.py), [`r1_join_gate.out`](r1_join_gate.out): the ring read through the join on her own face, place by
   place.
   - It is `RingRows::scan`'s figures, phantoms and stores, rebuilt from each row's prompt and reference.
   - The join is the amended one: `z(a) = log₂(1 − g + g·2^L(a))`.
   - The gate is fitted alone, from shut (−6 bits), on her joined code over the worked, binary and prose train halves.
   - The read is tagged by place: a record answer's last symbol, its earlier symbols, the close after it, and every other place.
4. [`r1_found.py`](r1_found.py): the rows' line (`line`), and the rows from a search's result (`build`, used only for the
   ruler's read below). The 184 symbols that never stood in a figure have their kernels and operators at zero.
5. [`r1_join_panels.out`](r1_join_panels.out): the founding read on the held panels, her code then the joined code, in bits.

| panel | a record's answer, last symbol | earlier symbols | the close | every other place |
|---|---|---|---|---|
| worked (56 chains) | 88.3 → 75.4 (440 places) | 41.8 → 42.5 | 0.0 → 0.0 | 4,203.2 → 4,206.5 (7,115) |
| binary (143 rows) | 5,364.2 → 3,467.5 (1,854) | 1,160.6 → 1,186.2 | 12.7 → 6.6 | 67,273.6 → 66,250.5 (33,864) |
| prose (200 held lines) | — | — | — | 42,433.8 → 42,434.0 (20,598; gate 0.00) |

**Read beside it, as a ruler and never as a founding.** [`r1_read.py`](r1_read.py) prints a fitted ring's pivots, strides,
addresses and closure term by place. The digits' pivots scatter, so the ring starts from a table and not from the radix. A ring
handed the digit values (pivot `d mod q`, stride `10 mod q` and `2 mod q`, tables counted from the records, the gate fitted the
same way) closes the train rows' held half further than the founding does:

| last symbols of answers | her code | the founding | the digit values handed in |
|---|---|---|---|
| worked, 242 places | 41.3 | 32.9 (−20%) | 16.1 (−61%) |
| binary, 1,079 places | 2,458.9 | 1,527.8 (−38%) | 395.0 (−84%) |

That gap is the room deposition has, where the arm's descent can move the pivots toward the radix.

**What the join was before.** As first built, the join was `z = g·L`. Under it the closure term at an answer's earlier digits
read −2.0 bits on the mean after 100 structure steps, and −12 to −25 bits once the kernels sharpened (`r1_read.py`, the
closure term by distance from the close). That reading is why the join was amended before anything of R1 trained.
