# Agreement is the carry: one reset on a held bit. Her leading place is a smeared phase, and a step's budget is its chain's

Date: 2026-11-29. Refs #404, #405, #410. Grade: §2's algebra `proved-derived` (`Mathematics/ResetCarry`); §3 `measured`; §4 and
§5 `interpretation`, each with its weight. Guesses G-Z93 to G-Z96, fixed 19:24:38Z (`receipts/2026-11-29_agreement_carry/GUESS.txt`).

## 1. The occasion

Brandon's lens of the afternoon (paraphrased): attention lives in the activity of a limb, the hands and eyes that keep it on what is
worked or played with, and parallel activity elsewhere counts because it is mutual. Normalization lives in that activity, which is
what a budgeted limb means. Auto-induction (the lightning and the vortex) applies there, and so do crossing currents, which bring knot
theory and friction. The activity is geometric and characteristic of depth chains and their locales (arm, spine, brain stem), and it is
never confined to one chain, because heat spreads and is lost.

The direction that followed: the lead builds the next world one level up, a regular language of sentences whose units are founded
words and in which agreement does the carry's job, and the terrain panel is scored on every lap. The panel (96 held records, 16 of
each of six kinds, written free at each lap's mean) had climbed from 20 whole at W77t (November 21) to 67 at W136k (November 28),
and no record had scored it since November 24 (the review of that hour, `/mnt/project-files/reviews/2026-11-29_composition/`).

## 2. Agreement is the carry (0.8; the algebra is proved)

**The move.** A unit acts on a held value in one of two ways: it sets the value, whatever was held, or it passes it. With `α` the
held value's set, a move is `Option α` (`some v` sets, `none` passes), and the moves compose as maps of the held value
(`act_comp`). They form a monoid whose unit is the pass and in which every set is a left zero (`comp_assoc`, `pass_comp`,
`comp_pass`, `set_comp`). A word's move is read by any bracketing of its parts (`word_append`), so the scan is schedule-free in the
precision law's sense, and the value read after a word is the last set's, or the opening value where nothing sets.

**The carry is this move on a bit.** At one place in base `b`, the pair of digits `x, y` sets the carry where `b ≤ x + y`
(generate), passes it where `x + y = b − 1` (propagate) and clears it otherwise (kill), and the carry out is that move's act on the
carry in: `⌊(x + y + c)/b⌋ = act(kind(x, y), c)` for `x, y < b`, `c ≤ 1` (`carry_out_eq`). This is the generate, propagate and kill
of atlas `radix.carry-chain-eulerian`, read as a monoid rather than as a chain over uniform digits.

**Agreement is the same move on a feature.** The controller (a noun's number, a gender, a person) sets the held feature, every word
that bears none on that ring passes it, and the target (a verb, an adjective, a pronoun) reads it. Language's seam carry (atlas
`lang.seam-state-carry`) is this held value at a seam. A bracket's type held at a depth is a set at its opener, read at its closer.

**Every regular language is made of turns and these moves.** Krohn and Rhodes (1965): every finite semigroup divides a cascade
(wreath product) of the finite simple groups dividing it and copies of the reset monoid on two points. The syntactic monoid of a
regular language is finite, so a regular language is a cascade of turns (cyclic groups: a digit on the ring of ten, a count modulo
`k`) and resets (carries, agreements, held types). The terrain's kinds decompose accordingly: a copy and a reversal are resets alone;
brackets are a reset at each depth with a count of depth; a sum and a difference are a turn (the digit, `Z/b`) in cascade with a
reset (the carry, driven by the turn's wrap); a product's carry is a reset on more than two values.

**A reset is a lock; a turn is a ring under its threshold.** Physically, a reset is a store with two stable states, set by a drive
above its margin and held by its pump against its leak: a pumped ring past its bifurcation, whose two half-turn sheets are the
Ising lock of the parametron (Goto's parametron machines of 1954 stored and set bits this way, by majority of coupled drives). A turn
adds phases and has no margin. The engine's carry circle is `Q_t = γ_t Q_(t−1) + κ_t b_t` with `|γ| = 1/(1 + d)` and
`κ = N₀ d/(1 + d)` (`crates/engine/src/carry.rs`, `carry_coupling`), founded at `d₀ = 1/4`, `|γ| = 4/5`. An affine update forgets
what it holds exactly when `γ = 0` and passes it exactly when `γ = 1` and its drive is zero (`affine_const_iff`, `affine_id_iff`), so
the circle is a set only as `d → ∞` and a pass only as `d → 0`, and in between it is a turn with a leak: it holds a value as a phase
that decays by `|γ|` a site and adds what drives it. The outside readings agree in form: a linear recurrence whose gates stay
nonnegative realizes only the star-free (reset-only) languages, and a group needs turns or negative eigenvalues (Sarrof, Veitsman
and Hahn 2024; Merrill, Petty and Sabharwal 2024; Grazzi and others 2024), and attention-only readers make sporadic long-range
errors on a flip-flop that a gated recurrence holds (Liu and others 2023). The engine has the turns; what it lacks is the lock.

## 3. Where her carry stands (measured)

Read on the lead's terrain panels at W134, W135r, W136e, W136k and W136p2 (`receipts/2026-11-29_agreement_carry/slip_read.py`,
`top_rate.py`), over the sum and difference records she wrote: the held answers and the free records she writes after them, with
operands and answers of her own. The first place she writes is the answer's top place, the one whose carry depends on places she
writes after it.

| reading (5 laps pooled, lower places right) | sums | differences |
|---|---|---|
| the top place slips by one, no carry (borrow) entering it | 29 of 85, 0.34 | 32 of 117, 0.27 |
| the top place slips by one, a carry (borrow) entering it | 18 of 78, 0.23 | 15 of 45, 0.33 |
| held answers alone, no carry / carry entering | 9 of 30 / 12 of 39 | 12 of 51 / 0 of 8 |
| slips in the carry's flip direction (added where none enters, dropped where one does) | 32 of 53, 0.60 | 30 of 57, 0.53 |

A slip is a single place off by one with every other place right; the units digit (the turn) is right in all of them, and the slipped
place is the top place in 47 of 53 sum slips and 47 of 57 difference slips. A smear of the top place's phase by one step, blind to
the carry, gives 0.5 in the flip direction; a carry held as a bit and misread gives 1.0. Her 0.60 and 0.53 stand at the smear.

So the review's sentence "every miss is one carry dropped or added" holds as a count of digits and misses as a mechanism: the top
place slips about as often where no carry enters it as where one does, in both directions. Her carry is not a bit lost at a crossing;
the place where the carry would enter holds a phase that the carry never locked. This is §2's leaky turn read in her writes.

## 4. What the sentence world can show (0.6)

Agreement in a sentence is a reset set by a word, where the carry's setter is a comparison (a turn's wrap). So a sentence world whose
features are lexical asks less of the setter than the sum does and the same of the hold. The world separates the two ways of holding
when its records come in cells of span (words between the controller and the target) and attractor (a noun of the other number
between them, at a declared depth):

- a phase held by a leak loses the feature with span, the same in both directions;
- a lock holds it flat in span and loses it at attractors, leaning toward the marked number.

Readers of English show the lock's form: agreement errors rise with a mismatching attractor ("the key to the cabinets are"), far more
from plural attractors than from singular ones (Bock and Miller 1991; Eberhard, Cutting and Bock 2005), and more from an attractor in a
prepositional phrase than from one further down the tree (Franck, Vigliocco and Nicol 2002). The crossing current of the lens is the
attractor: a second setter on the same ring, at another depth, whose drive the held sheet must outlast. Its friction is the margin.

## 5. A step's budget is its chain's (0.55)

**The law.** The deposit divides each entry's step by the root of its own second moment, `m_i/(⌊√v_i⌋ + 1)`
(`crates/engine/src/deposit.rs`, `deposit_step`), so an entry's own history sets its step: an entry many conflicting laws touch is
divided by their conflict, and one law pushing alone takes a full step. The lens puts the budget on the chain the act runs through.
On the objects: divisive normalization, the step at entry `i` divided by a pool `√(Σ_j K_ij v_j)` with `K` the kernel of the active
chain's locale (Heeger 1992; Carandini and Heeger 2012, normalization as a canonical computation of nervous systems).

- At the crossing of a row chain `i` and a column chain `j` the pool is rank one: `v_ij ↦ R_i C_j / S`, `R_i = Σ_j v_ij`,
  `C_j = Σ_i v_ij`, `S = Σ v`, the factored second moment of Adafactor (Shazeer and Stern 2018). One pool a block is Adam-mini
  (Zhang and others 2024), which matched per-entry moments on language models at a fraction of the memory.
- Heat spread is the kernel's reach over depth from the act (the face, the readout, the ticks, the contacts, the encodings: hand,
  arm, spine, stem) and loss its decay. Per-entry normalization is the identity kernel; the part's uniform kernel is per part.
- Auto-induction is the self term of the chains' inductance matrix: the moment `m ← βm + (1 − β)g` is a current relaxing through its
  own inductance, and co-active chains share the budget through mutual terms (atlas `em.mutual-induction`), the parallel activity
  that counts. A chain's step stands at its share of that energy.

**What it changes.** Within a chain the entries keep their relative shares of the step, and between sections the laws that agree
add. The terrain's laws dominate their rows and columns, where `v_ij ≈ R_i C_j/S` already, so the arm should leave the terrain as it
stands and move the long rows, where many small laws share entries (G-Z96).

**What does not transfer.** The neural pool is a forward computation of responses; here it is the deposit's divisor, a store charged
by the covectors that reach its chain. A forward reading of the same law (the chart's `x/‖x‖_rms` pooled over the chain in place of
the site) is a second arm, not this one.

## 6. Guesses

Fixed at 19:24:38Z before any arm trains, amended at 19:27:49Z before any read (`GUESS.txt`): G-Z93 (the leading place stays a
smeared phase: flip share at most 0.65 for each kind, carry and no-carry slip rates of held sums within 0.10, scored on the next two
laps pooled; 0.6 and 0.5); G-Z94 (the sentence world keeps the terrain within 4 whole of its control, and the flip share within 0.10);
G-Z95 (her agreement misses grow with span and stand symmetric within a factor of 2: the phase's form, not the lock's); G-Z96 (the
crossing's budget `√(R_i C_j/S)` in place of `√v`: terrain within 4 of control, copies and reversals at least 14 of 16, long rows'
held code at least 0.002 nats a place under control's).

## 7. Owners

- Lean: `HolonicsResearch/Mathematics/ResetCarry` (`act_comp`, `comp_assoc`, `pass_comp`, `comp_pass`, `set_comp`, `act_word`,
  `word_append`, `carry_out_eq`, `affine_const_iff`, `affine_id_iff`).
- Atlas: `lang.agreement-is-the-carry`, `receipt.leading-place-smeared-phase`, `deposition.chain-budget-divisor`.
- Code read: `crates/engine/src/carry.rs` (`carry_coupling`, `CARRY_LEAK_FOUNDING`), `crates/engine/src/deposit.rs`
  (`deposit_step`, `deposit_root`).
- Receipts: `receipts/2026-11-29_agreement_carry/` (`GUESS.txt`, `slip_read.py`, `top_rate.py`); the panels read are the lead's,
  generated terrain with nothing derived from private text.
