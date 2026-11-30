# A gate of the unit's content takes a word alike wherever it stands, so the last taken noun wins; the bank's gain is her miss times its shift; and what tells a head from a later noun stands in the charges the gate now reads

November 30, 2026. The run-time thread, on the lead's two arms of the unit bank's faster gate (p186, the control, and p187, the
asker's weight; 400 sections each) and the question they left: why the gain at the answers peaks and falls, why the gate's contrast
slows, and why the weight lowers the gate's lock. The states and their reads are the lead's (the PC's card); the rulers, the
derivation and the build are this record's. Receipts: [the rulers and their tables](receipts/2026-11-30_gate_by_word/README.md).
The asker's weight is [the record before this one](2026-11-30_THE_BANKS_READING_IS_ONE_VECTOR_AN_EPOCH_SO_IT_GAINS_AT_THE_VERBS_PLACES_AND_PAYS_AT_THE_SUBJECTS_WORD_EDGES_ONE_STRENGTH_KEEPS_THE_ASKING_PLACES_SHARE_AND_A_PLACE_SETS_ITS_OWN_WEIGHT_FROM_ITS_DENSITY.md).

## 1. The gain is her miss times the bank's shift

The bank joins her face by a product, `p(x) ∝ p_her(x) 2^(z(x))`. At a place whose written symbol she gives `p`, a shift `s` of that
symbol's log odds against the rest moves its code by `(1 − p) s` to first order. So the bank's gain at a place is two factors: her
miss `1 − p`, which is hers, and the shift `s`, which is the bank's. A gain read alone mixes them.

Read at each record's first answer place, over the 1,600 premise records (`answer_shift.py`, `shift_by_head.py`; bits):

| state | her code | gain | records she codes over 1.5 | their share of the gain | shift, head taken and last (344) | shift, head shut and a taken noun between (247) |
|---|---|---|---|---|---|---|
| control, 200 sections | 0.98 | 0.084 | 213 | 0.84 | +0.73 | −0.27 |
| control, 400 | 0.62 | 0.035 | 160 | 0.97 | +0.72 | −0.43 |
| weight, 200 | 1.02 | 0.183 | 221 | 0.88 | +1.72 | −0.56 |
| weight, 400 | 0.63 | 0.107 | 160 | 0.91 | +1.88 | −0.59 |

The gain fell by half in both arms while the shift held (control) or rose (weight). What fell is her miss: both arms are end
states of one stream, and she learned the answers' first symbols herself. The bank's own quantity, its shift where a taken noun
heads the sentence, stands at +1.9 bits under the weight and +0.7 without it.

## 2. The gate is a function of the word, so the last taken noun wins

As built on November 29 the gate's read is `ℓ_c(e) = A_c · ŵ(u_e) + ℓ_b,c`: the unit's content and a bias. A word is then taken with
one share wherever it stands. `gate_spread.py` reads it directly: on the third circle, each noun's take as a sentence's head and as
a later noun are the same number (control at 400 sections: mice 0.78 and 0.78, child 0.70 and 0.70, horse 0.67 and 0.67, over 31
to 49 epochs a cell).

The third circle parted the nouns into seven it takes (mice, child, horse, mouse, dogs, dog, horses: 0.52 to 0.78 in the control)
and the rest it shuts (median take at a head 0.048). A sentence of this world holds its head noun and often a later one inside a
phrase (`the dog near the horses = barks`). Where the head is shut and one of the seven stands between it and the sign, the circle
holds the later noun at the sign, and the readout pushes that noun's verb: the last column above, negative in every state trained
at the faster rate and about twice as far under the weight, which strengthens every push at an asking place.

Two units in a row taken with one share `g` kept leave the first `(1 − g) g` of the charge and the second `1 − g`: the first never
holds more than a quarter, and never more than the last ([`HeldCharge`](../../lean/HolonicsResearch/HNN/HeldCharge.lean):
`two_units`, `first_le_quarter`, `first_le_last`, `first_share_antitone`). A gate of the unit alone cannot keep a head through a
later noun it also takes.

That is also why the weight lowered the lock. A noun's take rests where its gain as a head equals its harm as a later noun. The
weight closes her miss on the records a noun heads (the gain's first factor falls) and doubles the push on the records where it
stands between (−0.27 against −0.56 bits at 200 sections), so the rest falls: the seven's mean take stood at 0.64 in the control and 0.49 under the weight at 400 sections,
four of the seven under a half.

## 3. Why a shut word stays shut

The gate's covector at a unit is `δℓ ∝ −g (1 − g) (D_before − D_unit)`, with `D` the readout's lean to the written symbols under the
charge before the unit and under the unit's own drive. A word opens only where the readout already reads its drive better than the
charge it displaces, and the readout's row for a word grows as that word's take: the two grow as a product, word by word. A word
that starts shut gives its row nothing to grow from (the slope `g (1 − g)` at a take of 0.02 is 0.02, against 0.11 at the founding's
0.13), and the gate at `2^(−9)` shuts words eight times faster than the readout at `2^(−12)` learns them. The contrast of means the
arms were read by rises only as function words close; the nouns' median fell.

## 4. What tells a head from a later noun stands in the charges

Before a term is built, its operand is read at the consumer (a premise is a presence). `charge_tells_place.py` takes every noun's
epoch on the 1,600 records (837 to 872 epochs, 476 to 499 heads, 361 to 373 later nouns) and reads the label, head or later, by
least squares with a ridge, fitted on the even records and read on the odd, from three operands:

| operand at the noun's epoch | share of the label removed | placed, of 100 |
|---|---|---|
| the word alone (65 to 69 kinds) | −0.05 | 51 to 56 |
| the word and the first circle's charge before it | 0.23 to 0.29 | 77 to 83 |
| the word and the second circle's | 0.17 to 0.29 | 77 to 84 |
| the word and the third circle's (the gate's own) | 0.09 to 0.16 | 68 to 77 |
| the word and the fourth circle's | 0.04 to 0.12 | 59 to 72 |
| the word and every circle's | 0.50 to 0.52 | 93 to 94 |

Four states (the founding arm at 600 and 800 sections, the faster gate's control and weight at 400). The word alone places no
better than a coin, as section 2 says it must. The charges together place 93 to 94 in 100, and no one circle's does: a circle's
own charge is the weakest of the three that carry it. The two kinds' charges stand 0.17 of a unit apart with every circle read and
0.07 with the gate's own. The ruler recovered a planted label of the same count on the same shapes in the same run (0.21 to 0.65
removed, 76 to 92 placed).

## 5. The gate reads the charges the bank holds

The term the form lacks is a read of the held charges, every circle's:

`ℓ_c(e) = release(A_c · ŵ(u_e) + H_c · Q̂(e − 1), 24) + ℓ_b,c`

`Q̂(e − 1)` is the bank's charges after the epoch before, all `C` circles of `w` words; `H` is `C × C·w` entries (1,024 at the
line's 4 circles of 64 words), laid as the bank's last block (`BankOffsets::gate_q`) with a fan-in of `C·w`. Founded at zero the
bank reads as it did (the module's digest of November 29 stands), so the block enters a state by growth
(`tools/grow_bank_held.py`, the twin of the lead's tool for the asker's blocks).

With a weight against the charge a first noun leaves, the second like noun meets a larger kept share than the first did, and the
first's share `(1 − g₁) g₂` can stand as near one as the two reads allow (`held_read_parts`, `first_share_of_two_reads`).

Its covectors, from the step `Q(e) = g Q(e − 1) + (1 − g) w(u_e)`:

- the block's: `δH_c += δℓ_c(e) · Q̂(e − 1)`, the gate's own covector times the charges it read;
- the charge's, through the gate: `U(e − 1) = g(e) U(e) + release(Σ_c δℓ_c(e) H_c, 24)`, the kept share and what the read of that
  charge returns (`hasDerivAt_step`: `∂Q(e)/∂Q(e − 1) = g + g′ h (Q(e − 1) − w)`). The engine keeps the second term as unreleased
  sums and releases it once where it is consumed.

The host reference carries a mechanics test (a circle that reads its charge keeps its first setter through a like unit until a unit
that ends the span, and a second circle's read of the first's charge passes at the epochs that charge stands), the covector's test
by finite steps over three glues; a fault planted in the reverse while it was built was refused by that test.

How fast the block can learn, from its form. A row grows as its operand and its read as the operand's square, so the read that
parts head from later grows as `0.17² = 0.03` of what a noun's own drive row grows by an event. It takes every noun's epoch where a
noun's row takes its own word's (about ten times the events, each weighed by its word's `g (1 − g)`), and its fan-in is four times
a drive row's. At the gate's rate, `2^(−9)`, that is 0.25 to 1.0 bits of parting in 400 sections, where the seven nouns' rows moved
about 3.3. The block takes a rate of its own near `2^(−6)`, as the asker's does.

## 6. The guesses

`GUESS_W1` (the asker's weight, fixed 00:48 UTC), scored in its file: (a) missed as fixed, the answer's first symbol's gain 0.183
and 0.107 bits a place and never 0.20; its quantity was the gain, which section 1 shows is mostly hers. (b) held. The weight stays
on its writes (the agree cells 12 of 16 against 7) and its shift.

`GUESS_H1` (this block, fixed 02:15 UTC before any state trained with it), in the receipts: from the weight arm's state at 400
sections, the block grown at zero and deposited at `2^(−6)` for 400 sections beside the same sections with its rate at zero.
(a) the seven nouns' mean take as a head less their take as a later noun, zero now by form, stands at 0.25 or more (0.5);
(b) the shift on the 247 records rises from −0.59 to over −0.35 bits (0.45); (c) the panel's agree and nest cells written whole,
16 of 32 under the weight, reach 19 (0.4). The block stays where (a) holds, leaves under 0.05, and runs 400 more sections between.

## 7. Not checked

- No state has trained with the block; the arm is the lead's.
- `grow_bank_held.py` has run on no state. It extends the lines the lead's tool for the asker's blocks extends and refuses where
  their lengths do not agree.
- The first, second and fourth circles word by word.
- What the parting does to the bank's gain while the records are compared at their answers alone.
- Whether a founding of the block from the least-squares read itself (the tension's founding) locks sooner than zero does.
- Why these seven nouns. The cut holds each as a whole word with its space, where cat, man, fox, wolves and children are split or
  cut otherwise between states (weight 0.5 that this decides it).

## 8. Owners

`holonics_engine::field::unit_bank::{bank_charges, strand_bank, BankOffsets::gate_q, bank_fan_ins}`;
`lean/HolonicsResearch/HNN/HeldCharge.lean`; `tools/grow_bank_held.py`; atlas `tower.unit-bank-gate-reads-held-charges`.
