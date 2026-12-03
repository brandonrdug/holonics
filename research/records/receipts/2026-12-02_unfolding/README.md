# Receipts: the unfolded world, December 2

The record is
[An evaluation unfolds as a head walking a strand…](../../2026-12-02_AN_EVALUATION_UNFOLDS_AS_A_HEAD_WALKING_A_STRAND_EVERY_STEP_IS_ONE_DIVISION_WITH_REMAINDER_A_QUOTIENT_IS_THE_PRODUCTS_CHAIN_READ_UPWARD_AND_A_WRITTEN_SYMBOL_IS_THE_LOCK_HER_STORES_LACK.md).
No card was used and no state of the machine was read. The two reads of her writes are host reads of the lead's panels of
December 2 (Z5 and Z6, written on the card by the lead's line); the writes themselves are not in the tree, and each script takes
their file as its argument.

- `GUESSES.md`: U1, fixed at 18:25 UTC before any build and scored on the lead's read (held at width 4, missed at 6 and 7; b and
  c missed); E1 (19:20 UTC, scored: a miss); U2 and the guess on the carry's route (19:25 UTC); A1, the assisted read, and U3, the
  worked arm (20:20 UTC, before any read or build of the lead's; A1 scored on the lead's read of 20:42 UTC: a miss in all three
  parts); A2, which line behind a record bends her answer (20:51 UTC), A3, the chain's opening (20:59 UTC) and A4, her own world's
  region with the ask set deep (21:04 UTC) and A5, which line puts her leading digit out (21:10 UTC), each fixed before its read
  and scored on the lead's host read minutes later.
- `misses.py`, `misses.out`: her writes on Z6 that differ from the reference, by panel and kind, classed by how they differ (one
  digit by one, one digit by more, several digits, another length; for code, the difference of the two numbers).
  `python3 misses.py Z6_writes.md`.
- `carry_places.py`, `carry_places.out`: every distinct sum in her writes on Z5 and Z6, the panels' and those she posed herself,
  read place by place against the place's kind (generate, propagate, kill) and the kinds of the two places below it.
  `python3 carry_places.py Z5_writes.md Z6_writes.md`.
- `near_ten.py`, `near_ten.out`: the same sums' interior places against the total of the column below (guess E1, a miss), and
  against the place's own total. `python3 near_ten.py Z5_writes.md Z6_writes.md`.
- `own_wrap.py`, `own_wrap.out`: the places by position, by whether both operands hold a digit there, by the pair's size and by
  the carry in, with the direction of each difference. A description; no guess stood before it.
- `by_depth.py`, `by_depth.out`: the places by the count of places, and of two-digit columns, still unwritten below them when
  she writes them. A description; no guess stood before it.
- `sketch.out`: the reference's records for `8393 * 3`, `25179 / 3`, `12345678 * 7`, `774 + 399`, `774 - 399`, `1234 + 56` and
  `100 - 99`, each with its census of lags (`python3 tools/unfold_world.py "8393 * 3"`).
- `lengths.py`, `lengths.out`: the places an unfolded product's record takes over its plain record's, by width.
- `controls.out`: the reference's controls (`python3 tools/test_unfold_world.py`, run by gate 1).

The first arm's read (the record §11). The lead's file of her writes on the first unfolded arm and its control (U1, written on the
card by the lead's line) is not in the tree; each script takes it as its argument and prints counts.

- `u1_step.py`, `u1_step.out`: the teacher-forced next lines, by width: the strand, the multiplier and the settled digits behind
  against the world's line, and the head's two results, parted by the multiplier and by the carry in.
- `u1_which.py`, `u1_which.out`: her two results against seven relations of the symbols above (the consumed digit by the
  multiplier, the next digit by the multiplier, the old carry kept, and others). None accounts for them.
- `u1_plain.py`, `u1_plain.out`: the control's plain products on the panel's questions, by width, and the arm's first chain line
  on the same questions: one function of the same two symbols, read at a plain record's place and at the head's.
- `u1_own.py`, `u1_own.out`: the plain products she posed herself in the control's and the arm's free writes, by the operand's
  width. `u1_ownsum.py`, `u1_ownsum.out`: her own sums and differences by the operands' widths.
- `u1_heldpairs.py`, `u1_heldpairs.out`: the one-place products the world holds out (`7 * 3` and `8 * 7`), and how many of the
  worked chain's records on the panel's questions are held expressions.
- `reader_on_chains.py`, `reader_on_chains.out`, `reader_by_column.py`, `reader_by_column.out`: the built reader's held lags,
  unconfined, on the reference's own chains (no state of hers): by kind of place, and by column of a line. A ruler on the
  reference: a digit's code is taken as log2 10 bits and another symbol's as a quarter of a bit.
- `worked.out`: the worked chain of `7583 * 5` with its places by kind (`python3 tools/unfold_world.py --worked "7583 * 5"`).
- `reader_units.py`, `reader_units.out`: on the reference's worked chains, by the form's kind of place: whether the built reader's
  held lag of most evidence reads the reference, whether a run begun at a unit's first place stands and reads it, and where none
  stands whether a unit's first place reads it (the record §11.7). A ruler on the reference, as `reader_on_chains.py`.
- `a1_steps.py`, `a1_steps.out`: the assisted read's rows (A1; the lead's `write-next` output on the worked chains' asks, not in
  the tree) by width, by step of the chain, by the carry in the state above, by which digit of a product differs, and the chains
  whose every answer agrees (the record §11.8). The counts were printed on the PC from the lead's file.
- `a2_panel.py`: writes A2's panel from the lead's panel of asks: each ask past a chain's first step with a part of what stands
  behind it. The panel and her writes on it are not in the tree.
- `a2_parts.py`, `a2_parts.out`, `a3_parts.out`, `a4_parts.out`, `a5_parts.out`: her answers on A2's to A5's panels by the part
  that stands behind the ask, by width and by step. `a3_panel.py`, `a4_panel.py` and `a5_panel.py` write those panels from the
  lead's panel of asks (the chain's opening changed; plain product records of her world's kind alone; a region of those and then
  the sum record, the state, or both).
- `places_asks.py`, `places_control.out`: the lead's place read (`read-place-shares`) on the control's mean at the records'
  answers: the share of the written symbol in the joined face and in her own, by kind of record, step and place of the answer.
- `depth.py`, `depth.out`: the product asks of A1 to A3 pooled by the lines and the places behind the ask.
- `leading.py`, `leading.out`: the two-digit products that differ, over the four reads: the last digit, and her leading digit
  less the reference's.
- `answered_chain.py`, `answered_chain.out`: her free chains (the worked panel's bare questions, 300 places each) read line by
  line against the world's step from her own lines above (`tools/unfold_world.py` `worked_next`, the record §11.9) and against
  the reference chain's line; a record is read as its expression (her moves) and its answer against the world's answer to her
  own expression (her meeting). Its control: on twelve chains with planted lines (a state's carry one high and the chain
  followed from it; a product's answer ten high and followed; the reference chain with a carry changed and nothing following)
  it reads the six carries and the two answers as each chain's first differing line, every line under a followed slip as the
  world's step, and the two unfollowed chains' sum records as moves that differ.
- `u3_steps.py`, `u3_steps.out`: the worked arm's panels by step, one row a step: the asks with the chain given, by step of the
  chain; A4's plain deep panel; her world's lined panel by kind. `u3_places.py`, `u3_places.out`: the lead's place read on each
  step's mean by kind of place (a near move, a far move, a table's answer, a carry, the form) and width, the records' answers
  teacher-forced, and the winding written before its turn (a product record's leading digit) and after it (a state's carry).
- `u3_fields.py`, `u3_fields.out`: her own share of the written symbol by the field of a chain's line, a run's first places
  apart, at the control and after 200, 400 and 600 sections of the worked arm (the record §11.10). `u3_bits.py`, `u3_bits.out`:
  the same places as her code in bits, by part (the form, a record's answer, a single digit carried, a carried run's first
  place, its second place and its inside, the answer line): a place, a step and a chain, the joined write's beside her own
  face's, and the reader's share where the lead's rows hold it; on a rules panel also by radix.
  `e1_fields.py`: the same fields with the joined write's share, her own face's and the reader's side by side, for the reads
  of an arm whose reader moves the write.
- `v1_rules.py`, `v1_rules_plant.out`: the rules panel's asks (`python3 tools/unfold_world.py --rules-panel OUT ASKS`: 145 held
  products of radices 3 to 10 and their 963 asks) scored as the table's answer, base ten's, or neither, by radix (ten, the held
  radix seven, the rest), by kind of record and by whether the table's answer is base ten's. Its control, in the `.out`: a
  planted writer of the table's answers reads "table" on all 963 asks, and a planted writer of base ten's reads "ten" on the
  345 asks that differ (100 of radix seven's). `answered_chain.py` reads a rules row in its own radix (the name's `rB`); on the
  panel's 132 chains a planted writer of the reference reads whole on every chain, and a planted writer who steps the chain
  from her own lines and answers each record as base ten does reads 137 of her 565 records' answers as differing from the
  world's answer to her own expression, every state as following, and 110 chains as differing. The panels and what she writes
  on them are not in the tree.
- `v1_parts.py`, `v1_parts_6.out`: the rules arm's bare asks at step 6 by part, the arm's line (A) and the control's (C): over
  the asks whose table answer differs from base ten's, her answer as the table's, base ten's or neither, by kind of record, by
  how many lines back the table's line stands, by how many lines open with the ask's first symbol, and what a neither answer
  shares with another line. `v1_forced.py`, `v1_forced_5.out`, `v1_forced_6.out` (the arm, a blank line, the control): the
  same asks' two places read twice at one state, the joined face's top with the reference chain given
  (`read-place-shares`) beside the symbol she wrote from the bare prompt (`write-next`), and her second place by whether her
  first was the table's. Counts and means only; the lead's rows and her writes are not in the tree.
- `v1g_asks.py`, `v1g_asks_A_6.out` (the arm), `v1g_asks_C_6.out` (the control): the same asks read in their own act (the
  prompt an ask, her act begun on the answer; guess V1g): at the answer's two places, where the switch stands (under 0.5, 0.5
  to 0.8, 0.8 or more), how often the joined face's top is the table's symbol in each band, the key's share and her own
  face's, each split by whether the symbol she wrote from the bare prompt was the table's. Counts and means only.
  `v1p_rows.py`: the rows for the fit of the switch read at each place on the key's line (guess V1p), rules-world asks drawn as
  a section's records are, whose act begins inside a unit; it writes the rows and prints their count by radix (176 records:
  1,005 rows, none of radix seven, none a panel ask's prompt). The rows are not in the tree.
- `t1_presence.py`, `t1_presence.out`: the table world (the record of December 3; guess T1) read on its own law over 4,000
  drawn records, no code of hers: the places of a chain by field, and for each field the share of places whose source one of
  the reader's kinds, formed on the text as the lead's `lags_of` forms them, reads (a standing run, the key, an edge of the
  four units behind, the slip of one place). Then the run after the value by its place in the run: among the lags whose
  agreement back from the place is the longest, over the passage and over the question above alone, how often the world's
  run stands and what share hold the written symbol. Its planted law, printed first: a place inside a run the world moves
  whole reads as a standing run at every place (31,932 of 31,932 and 11,927 of 11,927).
- `t1_places.py`, `t1_places.out`: guess T1 scored on the lead's `read-place-shares` of the table panel's 54 records with the
  chain given, at the control's step 0 and both lines' step-3 means: each reference place named by the world's own law
  (`table_sources`), a record's answer by its letters and by its tables (a ring where a sign's values stand in a cycle, else
  drawn), a chain's step with the run after the value's share, and a record's left side at its line's first place or inside
  parentheses. Counts and means only; the rows and the states are not in the tree.
- `s1_switch.py`, `s1_switch.out`, `s1_switch_plant.out`, `s1_switch_split.out`: the switch that joins her face and the reader,
  read on the held worked chains by field under the built law and five others (a key over her own read at the place with no
  sum; with the act's sum; with the sum restarted at each line and at each field; with the act's sum heard through a gain),
  beside her face alone, the series open and the better of the two at each place (the record §11.12, §11.13; guesses S1). It
  reads the lead's `read-switch-parts` rows at one state and runs `tools/switch_ruler.py`'s series. The plain run fits on the
  worked world's 279 training rows; `--plant` sets one coordinate of her read to say where the open series codes the written
  symbol under her face, and the key at the place then reads 0.177 bits a place against the ceiling's 0.151 (0.224 unplanted);
  `--split` fits on the alternate half of the training rows and reads the other half by kind, in bits a row. The rows are not
  in the tree; the outputs hold means and counts. `--lines` adds the count of lines, by kind, at every place of which the
  written symbol is the joined face's top with the reference above (a ruler), `--form` names a form place by the field it
  follows (`s1_switch_form.out`), and `--fit OUT` writes law (b)'s fit as the engine's switch line and reads the panel back
  through its integers. `s1_switch6.out`, `s1_switch6_form.out` and `s1_switch6_split.out` are the same reads at the edge
  arm's step-6 state, where the arm of the switch read at each place starts, with `--common` (one scale a read); the fit
  file itself is not in the tree. `--parted` adds, for each law, the share of the chains' places whose switch stands
  between 0.1 and 0.9, under 0.1 and over 0.9 (`s1_switch6_parted.out`, the record §11.13's last paragraph).
- `g2_slip.py`, `g2_slip.out`: a run that slips a place, read on 480 drawn chains of radix 3 to 10 with a ruler's reader
  (the record §11.14; guess F1): by field, the share of places whose written symbol the standing run holds, the share the
  run slipped past one source place holds where it does not, and whether the place left out is a figure's last place.
  `g1_presence.py`, `g1_presence.out`: for each field, the best address of the line grade and the best with a figure's
  digit (the line above, the figure counted from the line's end or its beginning, the figure's first or last place), with
  the share of places whose written symbol stands there (guess F2). Both read the world's law alone and nothing of hers.
- `p1_read.py`, `p1_switch.out`, `p1_read_train.out`, `p1_read_lined.out`: the founding of P1, the switch read at each place on
  the figure address, at F2's step-3 mean. `p1_switch.out` is `s1_switch.py --split --common --parted --lines --form --fit` with
  `--read` (a switch line read at each place, read through its integers with its gain on the act's sum) on two halves of the fit:
  its slopes halved, and the line half-way in log-odds between the state's switch and the fit. `p1_read.py` reads switch lines on
  any `read-switch-parts` rows by kind, in bits a row and rows whole by the top, on the training rows' held half and on the lined
  moves' panel (guess P1, clause d). The rows and the lines are not in the tree.
- `f2_fit.py`: the figure address's grade rows under the state's switch (guess F2b's founding). Each address
  Begin(u, k) and End(u, k) is a kind of its own in the lead's `read-kind-parts ... head reads` rows, and its log-weight is the
  sum of its unit's, its figure's and its edge's terms over her read at the place. The run begun at an address takes its own
  row. The script fits the 13 rows' slopes and biases by the joint code's descent on the ruler's alternate half of the
  training rows, with `posterior` starting them from a logistic fit of where an address holds the written symbol. It writes
  the rows and biases for the lead to lay into the weighing line, and reads each set of rows by kind and the worked panel by
  field. Before any of her rows, on a planted law (an address that holds the written symbol at one role of her read, 48
  addresses over 12 classes), it took the held rows from 75.0 bits a row with the addresses shut to 31.4 fitted, and its
  largest biases stood at the planted grades (unit 3, figure 5, Begin).
- `f1_fit.py`, `f1_fit_wide.out` (the fit that founded the slip), `f1_fit_alone.out`, `f1_fit_joint.out`, `f1_fit_p0.out`: the
  slip's key under the switch read at each place (guess F1's founding). From a state's switch line and weighing line and the
  lead's `read-kind-parts ... head reads` rows at that state (several files of training rows may be given with commas), it
  fits the slip's slopes over her read at the place and its bias by the joint code's descent on the ruler's alternate half
  of the training rows, writes a whole weighing line with only the slip's row and bias changed, and reads each set of rows
  by kind and the worked panel by field: the code with the slip shut, laid at zero and fitted, the places where a slip
  hypothesis stands, the share of them that hold the written symbol and the slip's share of the reader there. `posterior`
  starts the slip's key from a logistic fit of whether the slip holds the written symbol where it stands; `joint` fits an
  add to the switch's slopes over her read with the slip's row and `switch=FILE` writes that switch line; `alone` fits the
  switch's add with the slip shut, the control that says whose the fall is. `f1_rows.py`: the wider products the fit needed
  (worked products of widths 2 to 7, a count a width, the held expressions left out) as rows for the lead's
  `read-kind-parts`. The rows, the lines and the fits are not in the tree; the outputs hold means and counts
  (`GUESSES.md`, F1's founding fit).
- `v1p_switch.py`, `v1p_switch.out`, `v1p_switch_rules_only.out`: the switch read at each place fitted for the key's line
  (guess V1p's founding). It reads the lead's `read-switch-parts` rows at one state, fits on the named rows' alternate half
  and reads the named read rows under four laws (as built; her read at the place with the question's read; her read at the
  place alone; the second with the act's running sum), each beside her face alone, the series open and the better of the
  two, then writes each fitted law as the engine's switch line and reads the rows again through its integers. Rules asks are
  read by place and by whether the table's answer is base ten's too, rules chains by field, and any other rows by their kind
  in bits a row with the count of rows whose every place has the written symbol on top. `v1p_rows.py chains=FILE` writes the
  rules world's whole chains as acts for the same fit. `v1p_switch_rules_only.out` is the first fit, on the rules rows alone,
  withdrawn before any step trained from it; `v1p_switch.out` is the fit with the moves' training rows beside them.
- `s1e_bits_6.out`: `u3_bits.py` on the valve's arm and its control at the founding and after 600 sections (guess S1e's
  score): the held worked chains by part, her face alone and the joined write's bits a place and a step.
- `n1_walk.py` with `n1_walk_mixture.out`, `n1w_zero30.out`, `n1w_zero70.out`, `n1w_warm40.out`, `n1w_local30.out`,
  `n1w_transfer.out`: the reader as one walk over the written passage with a carried posterior (guesses N1 and N1w; the
  record of December 3, the reader as one walk). From the lead's `read-kind-parts ... head reads` rows at one state it
  takes her face's codes and her read at each place, lays the walk over the passage's own places (a mass on no walker, on
  walkers about to read a place in either hand and on walkers holding one; moves, entries at landmark addresses and
  Bayes's rule at the written symbol), fits each rate's bias and its slopes over her read on the alternate half of the fit
  rows and reads the other half, each named set by kind of row and the worked panel by field. `mixture` joins by the plain
  mixture (N1 as first fixed, missed); the default joins by her face's vote among the walkers (N1w); `zero` holds every
  slope at zero; `local` holds the carried posterior between places, so a rate is credited by its own place's code alone.
  The outputs: the plain mixture (16 passes); every slope at zero (30 passes, then 40 more); the slopes fitted from the
  thirtieth (40 passes); the same start under `local` (30 passes); and the fitted walk read with no further fit on the lined
  panel of moves and the code panel. The rows and the fitted rates are not in the tree; the outputs hold means, counts and
  the rates with her read at zero.
  Later words and outputs: `n1w_joint30.out`, the fit on the worked rows and the moves' training rows together (30
  passes); `agree`, her face's agreement as a weight on the walkers' odds before the symbol (guess N1k: `n1k_ctl.out` the
  control and `n1k_agree.out` the arm, 30 passes each from the joint fit); `slopes=X`, a read with every slope over her
  read at that share of the fit (`n1f_share_0.5.out`, `n1f_share_0.out`: what a founding at half the fit and at the rates'
  own values would stand at on each panel); `ride`, the moves' slopes held at zero so that a walker moves by the landmarks
  alone and her read sets only the entries (guess N1r: `n1r_ride.out`); `places=NAME` with `kinds=K,K`, a set's rows by
  the count of the place among a row's read places (`n1p_places.out`: the lined copies and reversals of capitals and
  lowercase at the control's fit); `own`, the descent also taking the walk's own code of the written symbol (guess N1o:
  `n1o_own.out`).
- `f1_space.py`, `f1_state_lines.py`: guess F1's first and last clauses on the lead's place rows of the slip's arm: the
  first form place after a state's strand or its settled digits, in bits a place of the joined write and of her face, and
  the state lines whose every place has the written symbol on top. Their counts are in `GUESSES.md` under F1's score; the
  place rows are not in the tree.
- `j1_join.py`, `j0_join.out`: the join alone in the reader as built (guess J0). On the lead's `read-kind-parts` rows with
  the state's switch file it reads the held chains under the join as built in its own form, under the family `ρ/(1 − ρ) ·
  (A⟨p, f⟩)^κ` at `κ` one (the identity with the join as built, to 1e-14 bits a place) and zero (her face's vote), each as
  the state stands and with the switch refitted, and with `κ` free; the lined panel and the code panel by kind beside them.
  The switch file and the rows are not in the tree.

Verification of the worked chain's change (December 2, 20:35 UTC, the same container): `cargo test -p athena --lib worked`
passed, `python3 tools/test_unfold_world.py` passed, and `bash tools/lean_check.sh HolonicsResearch.Mathematics.Unfolding` built
(`meeting_is_one_table`, `factored_le_fused`). `bash tools/gate_nocard.sh`: 37 of its 39 checks held on the first run; the athena
lint refused a loop in `worked_product` and the width census a literal shift in the new test, both were changed, and those two
checks and the test were run again and hold.

Verification, in a cloud container with no card: `bash tools/gate_nocard.sh` passed (gate 1 against the driver's stand-in, which
reads no kernel); `bash tools/lean_check.sh HolonicsResearch` built `HolonicsResearch.Mathematics.Unfolding`. The change adds
functions and a test to `crates/athena/src/world.rs`, so the PC's gate 1 is the lead's to run; no kernel and no engine source
changes, and nothing that trains calls the new functions yet.
