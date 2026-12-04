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

## R1b: the founding at place value, by the Bombe's menu (23:46 UTC)

**Why R1's pivots cannot move, read before the next arm was designed.** [`r1_cov.py`](r1_cov.py) takes the covector of her joined
code on the worked and binary fitted halves at the founded digit kernels. It reads the covector's size and, along the descent, the
change in mass at each digit's present pivot and at the radix's pivots `u·d mod q`.
- On R1's founding ([`r1_cov_found.out`](r1_cov_found.out)), at the founded sharpness and scaled to 0.6, 0.4 and 0.25 of it, the
  descent lowers the radix's mass on all four rings (−0.5 to −1.4 bits a bit of step) and sharpens the table's own pivots.
- The plant: the state handed the digit values ([`r1_cov_value.out`](r1_cov_value.out)) reads toward the radix on every ring at every
  softness.
- The cause: a free `[q][q][q]` table closes any map it has met, and a check is a homomorphism. The lead's dump at step 2 shows the
  kernels moved 0.37%.
- [`r1_bombe_ops.py`](r1_bombe_ops.py), [`r1_bombe_ops.out`](r1_bombe_ops.out) puts the ring's own moves in the table's place (a
  turn, its reverse, a scaling) and scores each answer's closure against its near misses. The radix closes 0.85 to 0.91 of the held
  worked records. Coordinate ascent stopped at maps that close 0.51 to 0.70.

**The menu.** [`r1_menu.py`](r1_menu.py) solves the closure of a record whose operator figure is `+` or `−`. Each fold is linear in
the pivots, so that closure is a linear system on `Z/q`. Each move, stride and pair of operand addresses is tried, and the null
spaces of 12-equation subsets are scored by the fitted records they close. No digit's value enters.
- On all four rings it locates the stride `10 mod q` and the pivots `u·d` (`r1_menu_plus.out`, `r1_menu_minus.out`).
- It closes 82 of 82 fitted and 98 of 98 held sum records, and 24 of 24 difference records under the reverse move.
- Read with the same pivots under the ring's scaling, the 143 product records all close. The solve never used them.
- [`r1_menu_found.py`](r1_menu_found.py) ([`r1_menu_found.out`](r1_menu_found.out)) writes the structure for `r1_found.py build`.
  The binary stride, 2, is located by the 727 fitted binary sums, which all close.
- [`r1_sharp.py`](r1_sharp.py) ([`r1_sharp.out`](r1_sharp.out)) locates the gate and one kernel sharpness per ring together on the
  worked, binary and prose train halves. The state with the lowest held code is kept, at 9.7 to 9.9 bits.

The line's sha256 is `1cc2b4dc295a3088…`. Read on the held panels ([`r1b_panels.out`](r1b_panels.out)), in bits, as her code →
R1's founding → R1b's founding:

| panel | a record's answer, last symbol | earlier symbols | the close | every other place |
|---|---|---|---|---|
| worked | 88.3 → 75.4 → 28.7 (440 places) | 41.8 → 42.5 → 42.0 | 0.0 → 0.0 → 0.0 | 4,203.2 → 4,206.5 → 4,213.4 (7,115) |
| binary | 5,364.2 → 3,467.5 → 1,013.2 (1,854) | 1,160.6 → 1,186.2 → 1,440.5 | 12.7 → 6.6 → 0.3 | 67,273.6 → 66,250.5 → 67,250.6 (33,864) |
| prose | — | — | — | 42,433.8 → 42,434.0 → 42,435.6 (20,598; gate 0.32) |

The rise at binary answers' earlier symbols (+280 bits over 834 places) is the gate's foil at a partial residue. It stands under its
bound, `log₂ 1/(1 − g)` a place. R1b's guess is in the unfolding guesses
([`GUESSES.md`](../2026-12-02_unfolding/GUESSES.md), "R1b").

**R1 at its third step** (scored in the unfolding guesses, "R1"). The writes are the lead's. The prose reads were made on the
lead's `read-kind-parts` rows of the held prose panel at both s3 means:
- [`r1_s3_prose_read_control.out`](r1_s3_prose_read_control.out) and [`r1_s3_prose_read_arm.out`](r1_s3_prose_read_arm.out), from
  the geometry receipts' `prose_read.py`, score R1's (d);
- [`r1_s3_open_chain_control.out`](r1_s3_open_chain_control.out) and [`r1_s3_open_chain_arm.out`](r1_s3_open_chain_arm.out), from
  the open-systems receipts' `open_chain.py`, score G-O1 and G-G1;
- [`r1_founding_ring_reach.out`](r1_founding_ring_reach.out), from `ring_reach.py` on the founded digit kernels, scores G-O2.

**R1b at its third step** (scored in the unfolding guesses, "R1b"). [`r1b_pivots.out`](r1b_pivots.out) reads the lead's ring dumps
at the founding and at the s3 mean: every digit's pivot stays at place value, and that scores (f).
[`r1b_s3_prose_read.out`](r1b_s3_prose_read.out) scores (d); [`r1b_s3_open_chain.out`](r1b_s3_open_chain.out) stands beside it.

## R1c: the same ring on P1's line (01:30 UTC, December 4)

The founding is R1b's menu structure and counted tables, refitted to her read at P1 s6's mean: `r1_found.py build` with the lead's
`p1cparts` rows, then [`r1_sharp.py`](r1_sharp.py) ([`r1c_sharp.out`](r1c_sharp.out)). The state with the lowest held code is kept,
at step 250. The line's sha256 is `cbf56a4006a52ec1…`. Read on the held panels at P1 s6 ([`r1c_panels.out`](r1c_panels.out)):
- worked answers' last symbols cost 101.0 → 28.1 bits;
- binary answers' last symbols cost 5,170.3 → 905.1, with the close 15.4 → 0.1 and earlier symbols 1,066.3 → 1,342.6.

The guess is in the unfolding guesses, "R1c".

## R1c's stop and R1d: the tables from the ring's own moves (02:29 UTC, December 4)

R1c stopped at s1 by its rule (whole chains of two places or more 1, P1c 1). At s0 it stood at 2 against P1 s6's 1, with one-place
products written whole 5 of 8 against 0. Its first departures at s1: product answers' leading digit 13, last digit 7.

**Why its tables could not carry the check.** `r1_found.py build` counts a table's rows from the training records and leaves a cell
flat where the records never reach it. Read against the ring's moves ([`r1d_tables.py`](r1d_tables.py), [`r1d_tables.out`](r1d_tables.out)),
R1c's product slot on ring 13 peaks over one half at 14 of 169 cells and agrees with the scaling at 80. At `7 * 8 =` rings 9, 11
and 13 predict a flat residue. A pair the records never met is closed by nothing: the check was a count of the pairs it had met.
R1c's s1 ring rows ([`r1d_ring_dump_read.py`](r1d_ring_dump_read.py), [`r1c_ring_s1.out`](r1c_ring_s1.out)) keep every pivot on
`u·d`, every digit kernel at its founded peak and every other symbol's kernel flat. One step of deposition moved the tables a little
toward the moves (ring 13: the turn's argmax 96 → 105 cells, the scaling's 80 → 87). The ring did not wear; it was never closed.

**R1d's founding** ([`r1d_moves.py`](r1d_moves.py)): R1c's, with each table set to the move the menu located, sharp. Slot `+` is the
turn, slot `-` the reverse as the addresses read it (`y − x`), slot `*` the scaling `x y u⁻¹`, with `u` read from the digit kernels
(4, 8, 5, 3 on rings 7, 9, 11, 13). The gate, the kernels' sharpness and the tables' sharpness are then located together on the
train halves ([`r1d_sharp.py`](r1d_sharp.py), [`r1d_sharp.out`](r1d_sharp.out)), kept at step 250. The line's sha256 is
`6388517075bb67be…`. Read on the panels at P1 s6 ([`r1d_panels.out`](r1d_panels.out)), her code → R1c's → R1d's:
- worked answers' last symbols: 101.0 → 28.1 → 5.0 bits; on the held half, 54.9 → 19.2 → 3.3;
- worked answers' earlier symbols: 40.4 → 40.9 → 40.6;
- binary answers' last symbols: 5,170.3 → 905.1 → 734.3, with every other place 68,250.8 → 68,235.9 → 68,190.3.

**The leading digit.** At an answer's earlier places the check reads the figure as if it closed there (the foil), so neither founding
serves the leading digit. [`r1d_ahead.py`](r1d_ahead.py) reads each digit hypothesis instead by the sum over the figure's completions
of the closure on all four rings at once. On the worked panel's held half, with the moves at 9 bits under R1c's gate and completions
of up to three places weighted alike, earlier symbols cost 24.3 → 6.7 bits (21.1 with the counted tables, whose `7 * 8` predicts
nothing). That is R2's subject. The guess for R1d is in the unfolding guesses, "R1d".

## R2: the check one place ahead (02:43 UTC)

The rings tell apart every value under 9,009, so at the leading place of a two-place answer exactly one hypothesis has a next digit
with which the figure closes on all four rings at once (`8 * 6 = 4` closes with `8`, and no other first digit closes with any).
R2's join weighs each hypothesis by that, with a second head beside the gate ([`r2_join.py`](r2_join.py), `joined2`):

```text
L(ac) = sum_q log2 q <P_ac, Q_q>,   r1(a) = log2 mean_{c in S} 2^L(ac)   (S: the ten symbols the menu located; 0 elsewhere)
(open, g0, g1) = softmax2(0, h0, h1),   z(a) = log2(open + g0 2^L0(a) + g1 2^r1(a))
```

With `h1` shut it is R1d's join. The heads were located together on the train halves from R1d's founding
([`r2_fit.out`](r2_fit.out), kept at step 100). Drawing the next symbol from her own face at the place in place of alike over `S` was
tried first and left the head shut: her face at a leading place is sharp on her own guess, so the closing digit carries almost no
weight. Read on the held panels at P1 s6 ([`r2_panels.out`](r2_panels.out)), R1d's founding → R2's: worked answers' earlier symbols
24.5 → 7.8 bits and last symbols 3.3 → 8.1 (the term's alias at one-digit answers, where `0` and then the answer closes as the answer
does); binary earlier symbols 546.9 → 401.1 and last symbols 307.5 → 164.7. The guess is in the unfolding guesses, "R2".

## R1d's score, the ring as a reader, and rows_r1e (03:30 UTC)

R1d's third step did not enter (the unfolding guesses, "R1d scored at s3"). Two of its misses point to the joint training, not to
the ring's founding. The narrow count rose 1, 3, 5, 5 from s0. Copy-brackets fell from 31 to 22, five under the lowest of fourteen
reads of that kind on this line (27 to 32). In at least 6 of the 9 rows it lost, R1d answers a copy with its mirror's closers
(`copy { { { { =` → `} } } }`). The ring's kernels are flat on brackets, so the ring acts on no place of those rows. The fall came
through three steps of deposition: where the ring is sharp, the field's covector is the joined face's, `p′ − q`, and the ring
carries what she would otherwise learn. The next read founds R1d's rows on P1c's third step and trains nothing. The field there
learned on its own comparison, and the ring reads beside it.

The lead's founding reads on the train tables of the other kinds the diet draws (shown, code, rules; 03:11 to 03:15 UTC) show that
R1d's founding costs the rules region 979 bits on the held half. The rule lines fix each record's radix, and in 167 of the 200
records it lies between 3 and 9. The ring's stride head was located on decimal and binary records alone. Located again on all six
kinds, the gate alone ([`r1e_refit_gate.out`](r1e_refit_gate.out)) brings that to +192. The gate with the stride heads
([`r1e_refit.py`](r1e_refit.py), [`r1e_refit.out`](r1e_refit.out), step 200, written as rows_r1e) brings it to +205, and it takes
shown's answers' last digits from 666 to 185 bits. The stride heads read no record's radix from her read. A radix the record states in
its own rule lines is a closure the menu solves per record on each ring, as the Bombe's menu located the place value. That is the
ring's next founding term.

## R3: the radix a record states, read from its own closed lines (03:45 UTC)

A ring's stride is the radix a figure is counted in, taken modulo the ring. Until now the stride was a head over her read, located on
decimal and binary records. The rules records state their radix in their own lines: `3 + 1 = 10` holds only in radix 4. Every line
`x op y = z` that has closed is a loop on each ring, and it closes under a stride `b` when `val_b(z) ≡ val_b(x) op val_b(y) (mod q)`,
with `val_b(d_k … d_0) = Σ d_i b^i`. This is the Bombe's menu again, solved per record and over every residue of `ℤ/q`
([`r3_radix_menu.py`](r3_radix_menu.py), [`r3_radix_menu.out`](r3_radix_menu.out)). On the 200 rules train records, the prompt's
own lines leave a single stride on 761 of the 800 ring–record pairs, and the record's radix taken modulo the ring is among the
survivors every time. Half the pairs need two lines or fewer. A radix that shares a factor with a ring (radix 3, 6 or 9 on ring 9)
is a stride that is no unit, a step that merges residues; the menu singles it out just as well (73 of 78).

What it buys ([`r3_radix_join.py`](r3_radix_join.py), [`r3_radix_join.out`](r3_radix_join.out); rows_r1e on the held half of rules
at P1 s6). The record's stride replaces the stride heads on the rings coprime to its radix, and the other rings are dropped from
the check. The total goes from 4,924 bits (+205 over her own face) to 4,536 (−183). The answers' last digits go from 572 to 203 bits
(her own 423), and the closure at the written last digit from 2.9 to 11.6 bits. With the gate located again on rules, the last digits
cost 92 bits and the total is 4,425. The answers' earlier digits stay over her own (623 against 591); that is the one-ahead term's
part (R2).

The law: the stride is a store of the unit, one density per ring over all of `ℤ/q`. It opens at the unit's mark as the heads' face
over her read (the heads now over every residue of `ℤ/q`, units and the rest), the stride the passage has taught her to expect. Each
closed line then multiplies in the Gibbs weight of its closure under each stride, and the store is read at every figure's first
place in place of the heads alone. This is attention as the weight of a loop's closure, on the passage's own loops. A record that
opens with no closed line is read with the heads' stride, as now. A record whose lines state another radix moves to it within a line
or two. A stride that is no unit steps by pushing the density forward, which merges the fibres it cannot tell apart. One law reads
every radix, ten and two included.
