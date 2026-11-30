# The bank's reading is one vector an epoch, so it gains at the verbs' places and pays at the subjects' word edges; one strength keeps the asking places' share; and a place sets its own weight from its density

November 30, 2026. The run-time thread, answering the lead's question of 00:22 UTC: the unit bank's joined face coded 0.014 bits a
place over her own on the held sentence records, so does the readout spend where nothing asked, and does that fall as the gate
opens. The reads are the lead's (its arms on the PC); the split, the derivation and the build are this record's. Receipts:
[the split and its tables](receipts/2026-11-30_asker_weight/README.md).

## 1. What was read

The unit bank ([`unit_bank`](../../crates/engine/src/field/unit_bank.rs), atlas `tower.unit-bank-content-gate`) joins her face by a
product, `p(x) ∝ p_her(x) 2^(z(t, x))`. As built on November 29, `z(t, x) = R[x] · Q̂(e − 1)`: the readout against the charges after the
epoch before the place's own. On the 400 held sentence records (four `subject = verb` lines each, 54,900 places the bank reaches) the
joined code stood over her own by 0.0146 bits a place at the arm's section 200 and 0.0104 at its section 600.

Split by the kind of place (bits summed over the places of a kind; a negative sum is the bank's gain):

| kind of place | places | section 200 | section 600 |
|---|---|---|---|
| the verbs' epochs | 8,674 | −90 | −39 |
| of them, the answer's first symbol | 400 | −15.7 (−0.039 a place) | −13.6 (−0.034) |
| the equals sign | 1,600 | +92 (+0.058) | +106 (+0.066) |
| the subject before its head noun closes | 23,565 | +510 | +302 |
| the subject after its head | 21,061 | +291 | +204 |
| all | 54,900 | +803 | +573 |

Inside the subject the cost stands at an epoch's edges: its first place (+0.038 and +0.028 bits a place) and its last (+0.026 and
+0.013), against +0.006 and +0.003 between them. An epoch on these records is a word with its closing space (`some `, `wolves `,
`= `, `sleep` with its line's end), so an epoch's first place is a word's first symbol and its last is the space that closes it.

The shift is a tilt and not scatter. Its root mean square is 0.11 bits a place, and a shift of that size with no lean costs
`(ln 2 / 2)` of its mean square, 0.004 bits a place; 0.0146 was read. About three quarters of the cost is a steady lean against the
written symbol at those edges.

## 2. The cause, from the form

`R[x] · Q̂(e − 1)` holds no operand of the place: it is one vector over the alphabet for every place of epoch `e`. The readout's
covector sums the joined rows of the epoch's compared places against one charge, `Σ_t (p − q)_t ⊗ Q̂(e − 1)`, so what the readout can
hold about the next unit is one tilt for all its places, the bag of its symbols. Where the bag is the place's news the bank gains:
the verb's symbols follow from units the circles hold. Where the place inside the unit decides the symbol the bag is a lean against
it: a word's first symbol (her face is broad there, 4.6 to 5.9 bits) and the space that closes it.

The lead's reading of 00:37 UTC adds the condition that turns the lean into a standing cost on these records: the arm's sentence
records are compared at their answers alone, so no covector stands at a subject's place. The reading learned at the answers is
carried at the subjects' places with nothing against it. On 100 held rows of prose, where every place is compared in training, the
bank's net is +0.0008 and +0.0005 bits a place with no kind of place over 0.0013: there the one vector rests where its gains and
its costs cancel.

## 3. One strength keeps a share

[proved-derived; formal-checked, `HNN/AskerWeight`] Let a share `f` of the places ask for the reading. To the second order a place
that asks gains `a s − b s²/2` from a reading of strength `s`, and a place that does not pays `c s²/2`. One strength for every place
rests at `s = f a/(f b + (1 − f) c)` with the net `(f a)²/(2 (f b + (1 − f) c))` (`net_le_rest`, `net_at_rest`). A weight each place
takes rests at `a/b` where it asks and at zero elsewhere, with the net `f a²/(2 b)` (`gain_le_own`, `own_net`). So one strength keeps
the share `f b/(f b + (1 − f) c)` of what a place's own weight takes (`one_strength_keeps_a_share`), the share `f` itself where the
curvatures agree (`share_of_equal_curvatures`). On these records `f` is 0.16 over all places and 0.29 after the head.

So the cost at the places that do not ask does not fall as the gate opens (weight 0.7, fixed in the message of 00:36 UTC before the
read below): an open circle adds a head-keyed bag at every place between the head and its verb. The lead's arm with the gate's
rate raised to `2^(−9)` for 400 sections reads so: the answer's first symbol took 0.110 bits a place against the control's 0.042,
the verbs' epochs 93 bits against 35, and the subjects' places with the equals signs paid 661 bits against the control's 484.

## 4. The asker's weight

[definition; built November 30] Each place weighs each circle's reading by a weight its own density sets:

```text
m_c(t) = a_c · p̂_her(t, ·) + b_c          her own density at the place, a circle's weights over the alphabet and a bias
φ_c(t) = 2^(m_c(t))
z(t, x) = Σ_c φ_c(t) R_c[x] · Q̂_c(e − 1)
δm_c(t) = ln 2 · φ_c(t) · Σ_x (p − q)_t(x) z_c(e, x)        into b_c and, with p̂_her(t, ·), into a_c
R_c's covector   Σ_t φ_c(t) (p − q)_t ⊗ Q̂_c(e − 1)        the readout is deposited where it is asked
```

- Founded at `a = b = 0`: every place asks with the weight one, and the bank is the bank without the weight bit for bit (the
  module's test holds the toy strand's digest from the build before it).
- The operand is her density, the whole of it, on `2^(−16)`: a place's own state at the face the bank joins, with no top and no
  rank read from it. No covector returns to her face through the weight (`agent-inferred`: her face's covector is the joined row,
  and the term left out is of the second order in the readout).
- The weight's chart moves by its entries' step times her density's sum, which is one: at the line's rate a weight moves about
  0.0002 bits a section, so its block takes a rate of its own, as the gate's does (`hasDerivAt_weight` is its sensitivity).
- In attention's words the circles are set by content, the most recent setter first (the division record §10), and until now
  nothing on the asking side chose among them. The weight is the asking side: a place's share of each circle.

What it does not do: a covector of the weight stands only at compared places. On records compared at their answers alone it can
raise the answers' places over the rest through `a_c`, and it shuts no place that nothing compares. The subjects' cost on such
records leaves when their places are compared, which is the lead's own reading of the subjects' rise in her code.

## 5. The guess, fixed before any read with the weight

`receipts/2026-11-30_asker_weight/GUESS_weight.txt`, fixed November 30 00:48 UTC. Arm: the faster-gate arm continued with the
asker's block at its own rate; control: the same sections without it. Read on the 400 held sentence records.

- The answer's first symbol's gain, 0.110 bits at the arm's start, passes 0.20 in 400 sections and stands over the control's (0.55).
- The subjects' and equals signs' cost a place, 0.0143 at the arm's start, does not fall under 0.010 while the records are compared
  at their answers alone (0.65).
- Rule: both hold, the weight stays and the records' subjects are compared; the first misses, the density does not tell the
  answers' places from the rest better than the readout's own growth does, and the block leaves.

## 6. Not checked

- No line has run with the weight. The numbers of §1 and §3 are reads of the bank without it.
- Whether prose holds any gain a place's own weight would take: the bank's premise was read on the sentence world alone.
- Her own code on these records rose from 2.40 to 2.59 bits a place between the arm's sections 200 and 600, all of it before the
  verbs (a word's first symbol 4.59 to 5.11), while the verbs' fell 0.66 to 0.39. The lead reads it as the uncompared subjects
  drifting under the answers' deposit; no control at 600 without the bank was run.
- This split reads her code at the equals sign as 9.9 bits and the lead's table by role reads 4.7 for the sign's role. The two are
  one reading at two partitions (the lead, November 30 00:55 UTC): the role's 4.7 is the mean over the three places of ` = `, and
  9.9 is the sign's own place.

## 7. Owners

- Rust: `holonics_engine::field::unit_bank` (`strand_bank`, `ask_weight`, `BankOffsets::{ask_w, ask_b}`; the families gain the
  asker's weights on the material's grain and its biases on the faces').
- Lean: `HolonicsResearch/HNN/AskerWeight.lean`.
- Atlas: `tower.unit-bank-asker-weight`; `tower.unit-bank-content-gate` carries the weighted exponent.
- The wiring into the level and the card, the block's rate and the arm are the lead's.
