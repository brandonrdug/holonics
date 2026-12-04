# Her turns are rational points of the circle that never close, a ring holds by its polynomial, and at a word's start she hears one word back where counting her diet gains nothing more

Refs #404. Status: [derived from the library, and measured on line L's step-74 state, December 4 night, the lead (PC thread); reads on
saved states and card reads of seconds; nothing built, no arm]. Owners it reads: `crates/engine/src/carry.rs` (`carry_gate`,
`carry_gate_pumped`, `bank_chart`), `crates/athena/src/ruler/tension.rs` (`read-strand-tension`, `read-strand-states`); atlas rows
`winding.ring-face-root`, `radix.finite-carry-algebraic`, `ratio.pi-period-of-exp`, `radix.normal-shift-equidistribution`,
`code.compact-program-pi`. Receipts: [`receipts/2026-12-04_turns/`](receipts/2026-12-04_turns/).

## 1. A value is held by the constraint that closes it

The library holds three rungs, each a kind of constraint that closes a series in finitely many terms:

- **A polynomial closes an algebraic value.** A ring's face is a root whose cyclotomic factor is its constraint and its carry
  (`winding.ring-face-root`). The ten-gon's turn ζ satisfies `Φ₁₀(x) = x⁴ − x³ + x² − x + 1 = 0`, so a digit's character is four
  integer coordinates on `1, ζ, ζ², ζ³`, and a product of characters is integer arithmetic with `ζ⁴ = ζ³ − ζ² + ζ − 1` as its carry.
  A base carries locally only by its polynomial (`radix.finite-carry-algebraic`).
- **A differential constraint closes a transcendental.** e is the chart of `y′ = y` and π the period of `exp`
  (`ratio.pi-period-of-exp`); each is a register's chart, never its digits (`radix.finite-carry-algebraic`). π measures the angle
  between a polygon's roots in the flat chart; no polygon needs it.
- **A shift closes a hypertranscendental.** Γ and ζ satisfy no algebraic differential equation (Hölder 1887 for Γ; for ζ, Hilbert's
  statement, proved by Ostrowski in 1920; both from training, `agent-inferred` as the rung's examples), yet each is fixed by a step:
  `Γ(x + 1) = x Γ(x)` and ζ's functional equation.

Above its rung a value's digits are an orbit of `x ↦ bx mod 1` that never closes (`radix.normal-shift-equidistribution`): incompressible
as digits, compressible only as the constraint that generates them (`code.compact-program-pi`). So compression is finding the lowest
rung that closes a series, and navigation is stepping its constraint. A store that holds a period holds the polynomial of its polygon.
A store that holds an angle to a grain holds the digits of a transcendental.

## 2. Her turns are rational points of the circle

Every circle's turn is the Cayley point `γ̂(q) = ((4 − q²) + 4iq)/(4 + q²)` of a word `q`, a rational (`carry_gate`). Its roots of
unity are those of `ℚ(i)`, which are `±1` and `±i`: `γ̂(q)` closes only at `q = 0` (one step) and `q = ±2` (four). Every other turn is
a rotation that never returns. `bank_chart` stated that its turn "closes in `P` steps where `q = 2 tan(π/P)`" and reached `q` through
a Taylor series of tan at `π/P`: a polygon approached through π, and a closure that does not hold in exact arithmetic. The comment is
corrected with this record.

On line L's step 74 (`turns.py`; `turns_sums.out` on 8,818 sites of held sums, `turns_store.out` on 108,683 places of the store's held
rows; the two agree):

- **Fourteen clocks**, seven pairs, content-blind (the same turn at every site), `|γ|` 0.9906 to 0.9968, periods 53, 67, 79, 97, 113,
  131 and 157 places. Against the nearest whole period each misses by 1.7 × 10⁻⁴ to 2.5 × 10⁻³ of a turn a lap. For 53, 79 and 157 the
  misses add to half a step only after the amplitude has fallen to 3 × 10⁻⁷ to 9 × 10⁻³. For 97, 113 and 131 they do so within 1.5 to
  5.3 laps, while 0.07 to 0.47 of the amplitude remains. The miss is read against a period these clocks were never asked to hold;
  their turns were trained freely after founding, and no measure of hers shows a fault from it.
- **530 gated circles** turn by an angle her letters set: a median 0.14 of a turn a place on sums and 0.16 on the store's rows, a
  circle's own turn spreading 0.09 to 0.11 of a turn over sites, and they keep 0.70 a place (the record of earlier today, §4).

Nothing she holds closes, and no store of hers holds by upkeep at all, so exact closure would change nothing she can resolve today.
It is the form for a store that holds, when one has a premise: n contacts stepped by a permutation (R1's rings on 7, 9, 11 and 13
contacts, built December 3, joined only at her face) or the cyclotomic quotient of §1, never a Cayley angle.

## 3. Her pumped circle is passive, and her entries rest between deposits

- **The pump supplies nothing.** `carry_gate_pumped` bounds `|γ| + |η| ≤ 1 − κ/N₀`: the phase-sensitive term only redistributes a
  charge between its two axes and never adds to it. A parametron locks because its pump is a source it draws from, gain past one on
  the locked axis balanced by its loss; her law has the coupling and no source. A lock is a parametron fed by a store held by upkeep,
  its level the balance of what it draws against what it leaks, never a bound handed in. Its native operation is majority, which is
  exactly a binary adder's carry (`agent-inferred` as the lock's first job; not read on her).
- **A deposit is never at rest elsewhere, but hers is.** Her constitution's entries move only when a deposit moves them: no leak and no
  temperature between deposits. By the stores law (no store is at rest; each holds by upkeep) they are the one store in her that holds
  without upkeep. That is gap 3 (rates as stores) read from the other side: a deposit's rate and its rest are one store's balance.

## 4. Three premises read before any build, and none holds

**A lock on the register.** The prose panel's prompts are 12 to 77 letters, median 22. At places 16 to 31 of the store's 604 held rows
(seven slices; chance 0.149), a second-order Markov test of the seven slices counted on the even rows and summed along the row names the
slice 0.652 of the time on the odd rows (`slow_ceiling.out`); her read 0.435 (`register.out`); a leaky store of her read 0.422 to 0.464
for a hold of 0.99 to 0.7 a place (`slow_premise.out`). At 128 places and on: 0.833, 0.607 and 0.752. A lock commits on what has
arrived, and at a prompt's length almost nothing has; the slices that confuse are books, web and science, which are all prose.

**A word held whole.** Her code, last tick, at every place of the same rows read on the card (`word_premise.out`, 108,094 places): a
word's first letter 4.17 bits, its second 2.12, its third 1.86, its fourth to eighth 0.87 to 1.31, and 0.88 from the ninth on; the
symbol that ends a word 1.58. She spells a word at about a bit a letter once it has begun, so a store of a word's letters in their
order has little left to give. Her cost is at a word's start.

**The words before a word's start.** Variants of the held prose rows (books, web, science and theory, odd index), each changing one
thing before a word's first letter, read on the card in 25 seconds (`hear_build.py`, `hear_read.py`, `hear.out`; 673 to 682 probes a
kind). Her code at the word's first letter rises, when the piece is changed, by:

| piece changed | mean | median | share worth over half a bit |
|---|---|---|---|
| the last letter of the word before | +0.509 | +0.367 | 0.45 |
| the word before (same length, same slice) | +0.685 | +0.526 | 0.51 |
| the word two before | +0.079 | +0.034 | 0.14 |
| everything before the word before | +0.333 | +0.194 | 0.34 |

At these places her code is 4.04 bits (`text_words.out`). Counting her own documents (12 MB of each of the four slices, 7.3 million
words, Witten-Bell from three words back to none) gives 4.61 with no word before, 4.15 with the word before, 4.16 with two and 4.25 with
three. So her syntax reaches one word back, mostly through its last letter, and recurrence and topic reach her from further; but her
diet, counted, holds nothing more about a word's first letter in the word two before, and she is already below the count. No store of
earlier words has a premise here.

## 5. What it decides

- Nothing is built from these reads, and the card had no run tonight.
- Four bits at every word's start is a free choice among about sixteen letters, and that is her prose's salad. Counts of her diet do
  not narrow it further; what narrows it is structure that counting at this size does not see.
- A store that holds a period is a polygon closed by its polynomial (§1, §2). A lock is fed by a supply (§3). A deposit's rest is a
  store's balance (§3). Each waits on a premise read on her before it is built.
- `bank_chart`'s comment is corrected (§2).

## 6. What this could repeat

- **A mechanism announced before its premise.** The saturating lock was posted as the build before its premise was read; the read
  removed it within the hour. What differs: three premises were read, each in minutes, before any code, and each that failed was
  dropped.
- **A ruler that cannot judge.** A first read of slow rings beside her read fitted 64,000 weights on 54,000 rows, under one row a
  weight against the guide's ten, and was stopped before its numbers were used.
- **Floats standing in for a polygon.** The rulers of earlier today computed ring characters as `e^{2πik/10}` in floats (a ruler may);
  the engine's own `bank_chart` did the same in its law, which a law may not (§2).
