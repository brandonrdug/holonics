# An evaluation unfolds as a head walking a strand: every step is one division with remainder, a quotient is the product's chain read upward, and a written symbol is the lock her stores lack

December 2, 2026, 18:55 UTC; §2's last two readings, §3, the strands' surface of §6, §9.1, §9.2 and the guess U2 were written at 19:25 UTC
after the tree's records of November 19 to December 1 on the carry circle, the latch, the tick and the dwell were read at their
owners. This is the formal thread's derivation of Brandon's lens of 18:12 UTC that day. It follows
[the record of November 29 on the carry as a held bit](2026-11-29_AGREEMENT_IS_THE_CARRY_ONE_RESET_ON_A_HELD_BIT_HER_LEADING_PLACE_IS_A_SMEARED_PHASE_AND_A_STEPS_BUDGET_IS_ITS_CHAINS.md),
[the record of November 8 on a number as a class](2026-11-08_A_NUMBER_IS_A_CLASS_ON_A_GRAPH_OF_PLACES_AND_EVERY_METHOD_IS_A_BRACKETING_A_CHART_OR_AN_END.md)
and [the record of December 1 on a needless term](2026-12-01_THE_CHILDS_WHY_CLOSES_ON_SUFFICIENCY_A_NEEDLESS_TERM_IS_CUT_FROM_THE_ACTS_LOOP_AND_A_MOVE_THAT_SERVES_EVERY_SET_OF_SYMBOLS_ONLY_CHOOSES_THE_PLACE.md).
Receipts: [`receipts/2026-12-02_unfolding`](receipts/2026-12-02_unfolding/README.md). Lean:
`HolonicsResearch.Mathematics.Unfolding`. Reference: `tools/unfold_world.py`, `athena::world::unfolded`.

## 1. The lens

The lens, in the thread's words: she is asked for an arithmetic value in one stroke, and she estimates it. Teach her instead to write
the evaluation out, as long multiplication and long division are written, remainders included. A learner that can write the steps
holds the law that every width shares. The same holds for code, because both are a recursive evaluation. It is no call to dwell on
arithmetic: arithmetic is the specimen where the law is easiest to read.

The lens is right, and it is one law with what the tree holds. The rest of this record states that law, proves it, fits it to a
surface she can read, and fixes a guess for its first arm.

## 2. What her writes show

The reads are of her writes of December 2 on the card (the panels named Z5 and Z6 in the lead's thread). The counts are in the
receipts (`misses.out`, `carry_places.out`); the writes are not in the tree.

- **Sums and differences.** Of 128 rows on each of the two panels she writes 110 and 114 whole. Of her 32 writes that differ from the
  reference, 27 differ in one digit by one.
- **Products of one place.** 22 and 15 of 32 whole. All 27 writes that differ do so in one digit by one.
- **Products at the held width (four places).** 6 of 32 whole on each panel. Of the 52 writes that differ, 49 have another length than
  the reference: one digit longer in 38 and one shorter in 11.
- **Products of five places.** 5 and 8 of 32 whole; of the 51 writes that differ, 39 do so in two or more digits.
- **Code.** 226 of 256 whole. Of the 30 writes that differ, 16 are a count, an index, a length or a maximum one off, 5 are two
  off, and 9 are `sorted`.
- **By place.** Over 447 distinct sums in her writes (the panels' and those she went on to pose herself; 400 whole), a place with
  nothing below it agrees in 0.99 of its cases (0.957 where its own digits sum to nine), and a leading place in 1.000. The places
  that differ are interior, by one in either direction: 0.03 to 0.08 of the cases over a generate or a kill, and 0.286 of the 14
  cases over a propagate with a kill below it, where she adds a carry that never entered.
- **Moves.** A copy or a reversal of lowercase letters, which no section moved, is whole in 57 of 64 on the plain panel.
- **By the places still unwritten below.** She writes an answer's top place first, so when she writes a place every place below it
  is unwritten. Over the 439 distinct sums of the same panels (436 of the reference's length; `by_depth.out`), a place with no
  column of two digits below it differs from the reference in 0.011 of 436 cases, a place with one such column in 0.038 of 525, and
  a place with two in 0.112 of 170. Every difference is by one, and both directions occur at each depth. The leading 1 of a sum of
  two three-place operands agrees in all 30 cases. The differences' places read 0.035, 0.064 and 0.056 (433, 481 and 124 places).
- **Not by how near the column below stands to ten.** Guess E1, fixed at 19:20 UTC before the read: an interior place differs at
  least three times as often where the column below totals 8 to 11 as where it totals 6 or less or 13 or more. Read
  (`near_ten.out`): 17 of 251 against 18 of 377, 0.068 against 0.048. A miss. What a place loses is no soft comparison of the
  column below with ten.

So she holds each place's own table and she carries a move to symbols she never moved. What she does not hold is a state passed
through places in silence: a carry, the length of a product, the count of a symbol, the index of an item. And the sums say how it
fails: by the count of places a state crosses unwritten, about three times as often for each one more, and blind to what stands in
them. That is the form of a smear that each crossing adds to and nothing takes off. As a description, a spread of 0.23 of a step a
column, crossing half a step, gives 0.027 over the units' floor at one column (read 0.027) and 0.118 at two (read 0.101), and
0.20, 0.27 and 0.32 at three, four and five. Two readings fit its one number, so it scores nothing here; its use is the guess it
gives at widths the world never drew (§10, U2).

## 3. A cable passes on what it is given, and only a restoring step takes a smear off

**What the tree held, read at its owners.** The first record of November 29 named the carry: a move on a held value (set, clear or
pass), and her top place a phase the carry never fixed. The second record of that day (§10 there) read her carry circle in
`carry.rs`. With the kept share `g = 1/(1 + d)` its move is `Q(t) = g γ̂ Q(t − 1) + (1 − g) N₀ b(t)`, a gate that divides one unit
along the chain, and with the pump of November 19 (in the line since November 20) it stays passive by construction,
`|γ| + |η| + κ/N₀ ≤ 1` (`CarryGate.pumped_charge_step_le`). That record weighed a well past the bifurcation, a latch, and set it
aside on two grounds: a held integer does not drift at `g = 1`, and a latch contracts its covector at the rate it restores its bit
(`contact.hold-is-a-turn-latch-contracts`). A gate keyed by content was built from it on November 30 (the unit bank). The
closure record of December 1 derived a place's own rounds, a dwell that ends by its own contraction; its meet was built and its
rounds were not. This record's first version said the lock was derived on November 29 and never built. That was written before
these owners were read, and it is corrected here: the well was weighed and set aside with reasons, and two gates were built.

**What that weighing left out.** Both grounds are about a hold. §2's reading is about a crossing: a place loses by the count of
places its state crosses, whatever stands in them, with nothing drifting in between. The loss is added at each stage of the chain,
and the question is what, if anything, takes it off again.

**The law.** A stage that passes a state on is one of two kinds, by its gain on what it is given.

- A **cable** has gain at most one. A contact's row is one (`y = Σ e v / Σ e`, a mixture with weights that sum to one), and so is a
  passive gate. What a chain of cables delivers is the product of their kept shares, and what each stage adds to the state stays
  in it: no later cable can tell the added part from the state.
- A **restoring step** has gain above one about a threshold, and it saturates. What it delivers stands at its own rest points
  whatever came in, so long as that stood inside its margin: the smear a stage added is taken off at the next one. Its normal form
  is the tree's latch `x ↦ x + ε(μ x − x³)`, the parametron past its bifurcation. A face fed back through its own release is the
  same step, `m ↦ tanh(β J m)`, at rest away from zero where `β J > 1` (`parametron.pump-inverse-temperature`), and a drawn symbol
  is its limit.

A nerve is the chart. A dendrite is a cable: a pulse fades along it by its length constant, and the fades multiply. An axon carries
the same pulse any distance because each patch of membrane regenerates it to full height: a threshold, a gain, a ceiling. What
transfers is the two kinds and the reason for the second; the chemistry does not.

**Where her restoring steps are.** Every coupling along her strand is a cable: the rows are mixtures, and the circle is passive by
its bound, the pumped one included. Her restoring steps are two, and each has its own clock.

- A place's own tick: the push through the unit-power chart, whose modes on L71 were of three kinds in about equal thirds, one of
  them boosted (`tower.field-tick-rates-on-the-fill-clock`). Once a tick, at a place, four times a read on the line.
- A release: a face drawn as one symbol, which then stands in the passage. Everything after reads it at the passage's own rate, at
  whatever lag her reach covers. Once a read, on the page.

So a state that must cross `k` places inside one read crosses `k` cables with no restoring step between two places. That is §2's
last reading as a mechanism, and it is why the units place, which crosses none, agrees in 99 cases of 100.

**Three lawful forms of one law.** An act whose answer needs a state carried through `k` steps restores it at every step, on one
of three clocks.

- **The line.** Each step is released: the state is written, and the next step reads it restored. The act is a chain of lines.
  This needs nothing she lacks, every step gets its own comparison, and the count of steps is hers.
- **The read.** A place is read again with its own face carried, until the face stops changing: the dwell of the closure record,
  whose restoring step is the face. Derived on December 1, and not built past its meet.
- **The place.** The circle past its bifurcation with a loss that grows with its charge, so the strand itself restores. November
  29's two grounds stand as its costs. What it would buy is a reach that no longer rests on gates sharpened for the lengths the
  terrain drew. Whether it has a consumer is read first: which of her couplings a carry rides (§9.2).

The line comes first, and it is what the lens asks. The other two are the same chain taken inward, a step at a time, as she holds
it.

## 4. The law

**4.1 A value is a class, a line is a representative, and a step keeps the class.** Take a radix `b` and a multiplier `m`. A state
is `(X, c, D, k)`: the operand not yet spent, the head's carry, the settled digits and their count. It names

`cls(X, c, D, k) = (X·m + c)·b^k + D`.

The head's step divides once by the radix: with `X = b·X′ + d` and `t = d·m + c`,

`(X, c, D, k) ↦ (X′, t div b, (t mod b)·b^k + D, k + 1)`.

The class is kept, since `(X′·m + t div b)·b^(k+1) + (t mod b)·b^k + D = (b·X′·m + t)·b^k + D = (X·m + c)·b^k + D` (Lean `cls_step`).
The question `a * m` is the state `(a, 0, 0, 0)`, the answer is the state `(0, 0, a·m, ·)`, and every line between names `a·m`. This
is the place complex of November 8 walked one boundary a step (atlas `radix.place-complex`: a number is a class of digit chains, and
carrying solves for the boundary), and the carry cascade of the arithmetic contract with its states kept
(`radix.carry-cascade-consumer`).

**4.2 The head is finite.** A carry under the multiplier stays under it: `d ≤ b − 1` and `c ≤ m − 1` give `t ≤ b·m − 1`, so
`t div b < m` (`carry_lt`). The settled digits stay digits (`settled_lt`). So the head holds one symbol between steps whatever the
operand's length, and the strand holds the rest.

**4.3 The chain ends by its source.** `X′ < X` while `X > 0` (`operand_lt`). The walk ends when the operand is spent and the carry is
zero. Nothing counts its steps, so nothing ties the law to a length. This is the needless term of December 1 on the page: a length
that no step reads cannot be mis-carried.

**4.4 A quotient is the product's chain read upward.** The step to the right divides once by the multiplier: with `D = d·b^(k−1) + D′`
and `t = c·b + d`,

`(X, c, D, k) ↦ (X·b + t div m, t mod m, D′, k − 1)`.

It is the inverse of the step to the left wherever the carry is under the multiplier (`up_step`, `step_up`), so the two chains are
one chain, and the carry of the one is the remainder of the other. Where the digits are spent the state is Euclid's division:
`X = n div m` and `c = n mod m` (`spent_is_division`). Long multiplication divides by the radix and keeps the quotient as its carry;
long division divides by the divisor and keeps the remainder as its carry. A learner that holds the lines of one holds the lines
of the other.

**4.5 Two strands under one head.** A sum's state `(X, Y, c, D, k)` names `(X + Y + c)·b^k + D`, and the step with `t = x + y + c`
keeps it (`cls_sumStep`). A difference is the same with a borrow (the reference's control; not in Lean).

**4.6 A fold's unfolding is its scan.** A fold over items has the state `(s, rest)` and names `foldl f s rest`; a step keeps it
(`fold_scan`). A count, an index, a length, a maximum and a sum of a list are folds, and a recursive evaluation is a fold whose head
is a stack. This is the lens's second half: code and arithmetic unfold by one law.

**4.7 The class names no radix.** Two steps at radix `b` are one step at radix `b²`, state for state (`step_sq`). So a chain that
settles two places a line is the same law at a coarser radix, and a reader that skips lines has not left the law: every line it
writes still names the class. Her own step size is her own radix.

**4.8 A line is the future-sufficient quotient of the act.** A line names the class and is all that the rest of the chain reads:
histories that reach one state are merged, and nothing above the line is needed again. That is the retention law, held on the page.
It also bounds what a slipped line costs: a slip is one visible change of class at one line, never a drift in a hidden state.

**4.9 When a line is worth its places.** A silent step passes its state through her stores; a written step passes it through one
read of a symbol. A line is worth writing where the code of the step done in silence is more than the code of the line's computed
symbols and the time of its places. A product written out takes 2.0, 2.9, 3.6 and 4.3 times the places of its plain record at two to five places (`lengths.out`), so the finest chain is the world's teaching form and no end state: a chain that skips lines is kept (§4.7), and the step she settles on
is hers to find, by her own code.

## 5. What the tree held, and what was missing

Searched under each discipline's name for the operation (unfolding, long multiplication, long division, transducer, scratchpad,
scan, small-step evaluation, a head on a strand):

| The tree holds | Where | What it gives |
|---|---|---|
| a number is a class of digit chains, carrying solves for the boundary | `radix.place-complex`, Lean `PlaceComplex` | §4.1's class |
| the carry cascade keeps the value, every digit under the radix | `radix.carry-cascade-consumer`, Lean `ArithmeticContract` | the head's step for a word of place sums |
| a carry is a set, a clear or a pass on a held value; her circle holds a decaying phase | `lang.agreement-is-the-carry`, Lean `ResetCarry` | §3 |
| her circle's gate divides one unit along its chain; a latch holds its bit and contracts its covector | `contact.carry-circle-divides-one-unit`, `contact.hold-is-a-turn-latch-contracts`, Lean `CarryRenewal` | §3's cable and its restoring step |
| a place's own rounds end by its own contraction | the closure record of December 1, §3 and §4 | §3's second clock |
| division with remainder keeps divisor, quotient and remainder; the carry is a cocycle | `ratio.div-rem`, `winding.carry-cocycle` | the step |
| an unread carry after `m` lower places stands at `b^(−m)` | `radix.carry-chain-eulerian` | why a carry far below is cheap and one just below is not |
| a field that hears its own release as text takes its own news for the passage's | `tower.field-self-hearing` | §8's first item |

Missing, and stated here: the state with its operand as a strand being spent and the class kept line by line (§4.1 to §4.3); the
quotient as the same chain in the other direction (§4.4); the chain's freedom of radix (§4.7); the line as retention (§4.8); and a
surface (§6). Atlas: `radix.unfolding-class-kept`, `radix.quotient-product-chain`, `radix.unfolding-radix-free`.

## 6. The surface

The states are the law. The surface is how a state is written, and it is fitted to her reader: a symbol she must compute should
have its operands at held lags, and every other symbol should be a copy from a held lag.

**A line is a state, written `X * m + c D`.** The expression `X * m + c` is the answer's leading part, not yet evaluated, and `D`
after the space is the digits settled. `83 * 3 + 2 79` is 251 before 79.

```
8393 * 3 =                  25179 / 3 =
839 * 3 + 0 9               0 * 3 + 2 5179
83 * 3 + 2 79               08 * 3 + 1 179
8 * 3 + 1 179               083 * 3 + 2 79
25179                       0839 * 3 + 0 9
                            8393 r 0
```

- **One line form, two directions.** A product's chain writes the states downward from its question, a quotient's the same states
  upward from its own. Each line's two computed symbols are the two results of one division with remainder of three symbols on the
  line above:
  - product: above `X′d * m + c D`, below `X′ * m + c′ eD`, with `d·m + c = b·c′ + e`;
  - quotient: above `Q * m + r dD`, below `Qq * m + r′ D`, with `b·r + d = q·m + r′`.
- **The head stands at the template.** The template ` * m + ` lies between the two numbers, where the head works, so the head's
  operands stand at fixed lags from what it writes (for a product: `m` four places back, `c` one line back and one place on, `d` one
  line back and seven places before).
- **The lines have one length.** The operand loses a digit as the settled digits gain one. Both numbers stand at the columns they
  stood at one line back, and the template slides one place. On the sketch of seven lines (`12345678 * 7`), of the 102 places after
  the first line 42 hold the symbol at the same column one line back, 50 the symbol at the next column, and 10 are the head's.
- **The last step is the plain answer.** An operand of one place is one step, so its record is the world's plain record
  (`7 * 3 = 21`), and the table she holds for one place is the head's table. A longer answer is never counted: it is the last
  line's digits behind one step's result.
- **The quotient's digits so far are a word** (`08`), which keeps its lines one length. Past its leading zeros a quotient's lines
  are those of the product of the quotient by the divisor with the remainder carried in, in the other order.
- **The world reads a coarser chain as kept**: `lawful` returns whether every written line names the question's class, whether the
  chain is the finest, and whether the last line is the reference answer.

The first draft of the surface (18:25 UTC) wrote a product's line as `X * m = c′ eD`, the operand before its step and the carry
after it. It kept `d` on the computed symbols' own line. It was set down at 18:50 UTC, before any build of the lead's, because its
lines pair two states: read upward, a quotient's digit would wait on a remainder not yet written. The state line is the one form in
which both directions compute from written symbols.

**A sum's and a difference's line is the same state on two strands, `X + Y + c D` and `X - Y - c D`** (built at 19:18 UTC).

```
774 + 399 =                 774 - 399 =                 1234 + 56 =
77 + 39 + 1 3               77 - 39 - 1 5               123 + 5 + 1 0
7 + 3 + 1 73                7 - 3 - 1 75                12 + 0 + 0 90
1173                        375                         1 + 0 + 0 290
                                                        1290
```

- **One step.** Above `X′x + Y′y + c D`, below `X′ + Y′ + c′ eD`, with `x + y + c = b·c′ + e` (a difference:
  `x − y − c = e − b·c′`, the carry the borrow). `77 + 39 + 1 3` is 117 before 3.
- **The head's operands are edges.** Each of the three stands at an edge of its number on the line above: the digit before the
  first operator, the digit before the second, and the digit after it. A product's are edges too (the digit before ` * `, the digit
  after `+ `). A reader finds an edge by the template beside it and never by a count, which is what a plain sum asks of every
  place between its ends.
- **A spent strand stands as `0`**, the lines number one less than the longer operand's places, and the last step is the plain
  answer, so two operands of one place are the world's plain record. A difference's last step drops the leading zeros.
- **The lines shorten by a place** while both strands last, since each loses a digit as the settled digits gain one. So a sum's
  copies stand at lags that change by one from line to line and are found from the template; a product's lines keep one length.
- **One reading for every kind**: a state line is an expression, a space and the settled digits, and it names
  `value(expression)·b^|D| + D` (`unfolded_value`).

A fold's line is `s rest`, the quotient's shape (the head on the left, the strand shortening on the right); the code world's
chains are the arm after.

## 7. The disciplines as charts

- **A transducer.** Multiplying by `m`, least place first, is a machine of `m` states (the carries) that reads a digit and writes a
  digit. Dividing by `m`, greatest place first, is the same machine with its arrows turned (the remainders). §4.4 is that
  duality with its strand written. A carry's reset is the two-point machine of the Krohn–Rhodes cascade (`lang.agreement-is-the-carry`).
- **A processive enzyme.** A polymerase or a ribosome is a small head on a strand: it reads one unit, writes one unit, keeps a state of a
  few values (its frame), and stops at the strand's end and never at a count. What transfers: the state between steps stands in the
  strand and the head's place, so the head stays small at any length, and a product strand paired to its template is checked unit
  by unit. What does not: the chemistry.
- **Small-step evaluation.** A reduction sequence is a chain of terms of one value with the redex at the head; the plain record is
  the big step. A trace of a fold is its scan.
- **Schoolbook algorithms** are the surface, with the carries written small above the line.
- **Scratchpads in machine learning** (Nye and others 2021; Lee and others 2023; Zhou and others 2024; cited from memory, not
  re-read here). Models trained to write intermediate steps carry an algorithm to lengths that models trained on answers do not,
  and the layout decides whether they do. Read by the tree's own test: the layouts that carry are those in which every computed
  symbol's operands stand at held lags, which is §6's criterion.

## 8. What this could repeat

- **A field that hears its own release** (November 13, `tower.field-self-hearing`). Her written line is read by her next line. What
  differs: in training every line is the world's; in writing, a line is never rewritten and the next reads only the line above; and
  a slip is a change of class the world reads line by line (`unfolded_class`). The cost stays: a chain is whole only where every
  line is, so the arm reads lines as well as answers.
- **An authored routine in place of learning** (September 29). The chain is the terrain's truth, written by a routine at the
  exterior as `answer` is. Nothing enters her: no head, no table, no reader for the lines. If a part is ever proposed to read the
  template for her, it is refused by that law.
- **Recitation read as generation.** The guess is read at the held width and at two widths no section draws.
- **A world that takes another's dose** (November 30). A product's record grows two to four times in places (§4.9). The arm's change
  is the products' writing, and its side effect is the share of each section the other kinds get, so the whole panel is read beside
  its control, with the count of records of each kind a section holds.
- **One modality.** The law is §4, for every act with a carried state. The arm writes products because they are the tile with one
  strand; the panel is read whole.
- **A null read too short** (rule 10). If the lines' code is still falling at 1,800 sections, the arm is read as unfinished.

## 9. The lead's read of the arm with moves at every length, and what it asks of this one

At 18:56 UTC the lead scored its arm G62 (copies, reversals and closes drawn at 1 to 48 items, 1,800 sections, beside its control).
The arm missed its guess: the lined panel stood at 481 of 672 whole against the control's 522, the code panel at 227 against 230, long
copies at 23 of 32 against 24, and products of one place at 13 against 16. Two of its readings bear on the unfolded world.

- **The early stop is gone.** With lengths drawn at every length, her long copies keep the operand's length. This is §4.3 on a
  move: a walk taken at lengths that never repeat ends by its source's edge, because no count is there to be learned.
- **Her digit face outweighs the copy on digit rows.** The arm's long copies that differ are all rows of digits: they keep the
  length and put other digits in. A digit is the one symbol her face holds a law of its own for.

The second reading names this arm's first risk. A line of an unfolding is, by §6, a copy with a head: every place but two is the
line above's symbol at a held column, and most of those symbols are digits, under a template that calls her arithmetic. A digit put
in place of a copied one changes the line's class. So:

- the arm's lines are read by the kind of place, as the census parts them: the places that hold a column, the places that slide,
  and the head's two. Agreement and the switch's reading are reported for each kind;
- where her lines differ at copied digits, the term to derive is her face's share by place within a line, which is the pairing
  law (an act as a strand paired to its source: a move of place, a map of symbols, a carry). It then comes before the lock in
  this thread's order;
- where they differ at the head's two places alone, the lines are held and the one-place table is what is left, which the plain
  records of one place already train.

A caution of dose stays beside it (§8): the arm's only change was the moves' lengths, and its one-place products fell. The unfolded
world's product records are two to four times longer, so the count of records of each kind a section holds is stated with the read.

### 9.1 Why a sum's chain is read beside a product's

A product's line asks two things at once: that the carry written on the line above is taken, and that the head's fact
(`d·m + c`, one of 90) is held. Her products of one place stand at 22 and 15 of 32, so a product's chain that differs may differ by
either. Her sums of one place stand at 99 in 100 at the units, so a sum's chain that differs has one cause left. The sum's chain is
therefore the cleaner read of §3's law, and the product's is where she stands to gain most. The reference writes both; which arm
runs first, or whether one arm writes both, is the lead's, with rule 1's one change an arm.

### 9.2 Which of her couplings a carry rides

Three routes can bring a carry to a place inside one read, and §3's third form has a consumer only on one of them.

- **The circle's scan**: one tick reaches every place, as a cable.
- **The rows**: a place reads the column below directly, one column a tick.
- **The ticks**: a place's own state settles a carry and hands it up at the next tick, at most a place a tick.

The read that parts them is a host read on a saved state of the line, by the lead's rulers, on sums' answer places:
1. the carry circles' kept share by the kind of the column the gate stands on (generate, propagate, kill): whether any circle
   keeps at a propagate and replaces at the others;
2. the carry bit's presence at the answer place by tick, fitted on half the places and read on the other half, parted by the count
   of two-digit columns below.

Guess, fixed at 19:25 UTC before either read: no circle parts a propagate from the other two kinds by 0.2 or more of kept share,
and the carry's presence at tick 4 falls by a third or more from one column below to two. That would say her carry rides the rows
and the ticks, a column a tick, and that the circle is not its carrier today.

## 10. The guess, and the build

**U1**, fixed at 18:25 UTC before any build and sent to the lead ([GUESSES](receipts/2026-12-02_unfolding/GUESSES.md)); the
surface changed at 18:50 UTC and the guess stands as fixed. After 1,800 sections on the `unfolded` world, beside its control:
- (a) the share of her lines that agree with the world's next line at the held width 4 and at the undrawn widths 6 and 7 stands
  within 0.05 of the share at the drawn widths;
- (b) her answers at width 4 have the reference's length in at least 28 of 32 (Z6: 15 of 64);
- (c) her answers at width 4 are whole in at least 16 of 32 (Z6: 6 of 32).

**U2**, fixed at 19:25 UTC before any build of the lead's. After 1,800 sections with sums and differences written by the unfolded
world, beside the same control:
- (a) in her unfolded sums, the head's step on a chain's last line differs from the world's no more than twice as often as on its
  first line, where her plain sums' places differ ten times as often with two columns unwritten below as with none (§2);
- (b) at operands of five and six places, which the world never draws, her unfolded sums are whole in at least 20 of 32, beside
  the control's plain sums at the same widths; §2's description puts a plain sum's top place alone at 0.27 to 0.32 of a slip there;
- (c) in her lines that differ, the head's two places hold at least half of the places that differ.

The lead holds the surface to three things, and this record agrees: the lines' length and lags (§6; `census` reads them on the
reference's own chains), the close (the chain ends on the answer's line end, and the answer follows the line whose operand has one
place), and the section's time, projected from a development read.

Built here: the reference and its controls (`tools/unfold_world.py`, `tools/test_unfold_world.py`, in gate 1), the world's functions
`unfolded_product`, `unfolded_quotient`, `unfolded_strands`, `unfolded`, `unfolded_class` and `unfolded_value` with their tests, and
the Lean. The terrain's word that draws the unfolded world, its card run and its reads are the lead's.

What follows in this thread: the pairing law, which §9 puts first where her lines differ at copied digits, and §3's second clock,
her own reads at a place.

## 11. Lean

`HolonicsResearch.Mathematics.Unfolding`, checked with `bash tools/lean_check.sh`: `cls_step`, `carry_lt`, `settled_lt`,
`operand_lt`, `up_step`, `step_up`, `spent_is_division`, `cls_sumStep`, `step_sq`, `fold_scan`. Not in Lean, and held by the
reference's controls: the difference's borrow, and the surface's statements about columns and edges. §3's latch is
`HolonicsResearch.HNN.CarryRenewal` (`latch_fixed`, `latch_contracts`), and its cable the same module's `charge_closed` and
`stick_breaking`; §3 adds no statement to Lean.
