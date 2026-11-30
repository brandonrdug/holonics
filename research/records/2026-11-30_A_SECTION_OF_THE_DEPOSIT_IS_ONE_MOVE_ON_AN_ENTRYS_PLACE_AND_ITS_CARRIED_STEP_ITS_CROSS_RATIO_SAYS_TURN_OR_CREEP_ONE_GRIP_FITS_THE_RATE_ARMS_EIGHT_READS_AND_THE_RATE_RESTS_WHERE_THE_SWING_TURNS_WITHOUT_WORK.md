# A section of the deposit is one move on an entry's place and its carried step: its cross ratio says turn or creep, one grip fits the rate arm's eight reads, and the rate rests where the swing turns without work

Date: 2026-11-30 (written 00:10 UTC; the reads are of November 29, 23:00 to 23:58 UTC). Refs #404, #405, #410. Grade: §2 and the
identities of §3 `formal-checked` (`HolonicsResearch/HNN/DepositMove`); §4 and §5 `measured` on the lead's reads, by a ruler of this
record; §3's reading of a crossing and §6 `interpretation`, each with its weight; §7 scores.

Computational object: the helical pair interaction. Touches the pair (an entry's place and the step it carries) and the helix (a
turn with a shrink); faces and placement, the cell holonomy, the tube and the tower thread stay attached.

## 1. The occasion

Brandon's lens of November 29, 23:29 UTC (paraphrased): the line is no walk at its rate's temperature. It is a swing, the
cross-ratio swing, the one move of the earlier research. He held it without a physical justification in the theory. The cross-ratio
swings are likely also those of crossing strands: a loop can cross others many times, which is where the picture becomes a Rubik's
cube and where Cayley graphs and the transformations between coordinate spaces (gyrovectors) enter.

The sentence he answered was this thread's read of that evening, "the line is a walk at its rate's temperature". The lead's rate
arm had just returned: a control and an arm at half the rate, from one saved state, read at their end states and at their means.

## 2. What the tree held

Recovered before anything was derived:

| Subject | Owner |
|---|---|
| The swing: one move, a pivot held by a grip with momentum carried through it and free fall between grips; every move factors as turn · boost · shear; power decides which | the objects' table; Lean `Geometry/Motion`, `Geometry/AffineSwing` |
| A move's class from its faces: `K + 1/K + 2 = tr²/det`, `K` the cross ratio of its two pivots, a body and its image | atlas `motion.mobius-multiplier-cross-ratio`; Lean `Geometry/Motion:multiplier_trace_det` |
| Two links about different anchors: `link(a, u)∘link(b, v) − link(b, v)∘link(a, u) = (1 − u)(1 − v)(a − b)`; the composite is one link about a weighed anchor | atlas `swing.two-anchors-fail-to-commute` |
| Two turns about different pivots compose into a turn, a boost or a shear by their distance | atlas `motion.two-turns-compose` |
| A deposit's rate is a temperature: the standing spread `½ tr(HΣ) = ¼ tr(PC)`, shed by a mean of states | atlas `deposition.rate-temperature-standing-spread`, `tower.field-lap-mean`; the record of November 11 |
| A first moment kept at `2^(−3)` on a white covector: its noise floor, and the shear that lengthens a part read only through its ratio | atlas `deposition.first-moment-noise-floor`, `deposition.shear-lengthens-ratio-part` |
| The line flails where a fixed-rate deposit tracks an unshuffled moving terrain; its level is traded by its mix | the records of November 18 |
| The step octave a lap's transfers read, printed on every save and acted on by nothing | `athena::exterior::step_transfer` |

What it lacked: the deposit's own section written as that one move, with its faces; a read of where the line's grip stands against
the move's edge; and a cooling law stated on the move.

## 3. The move

From the code (`holonics_engine::learner`, the deposit's pass over a family; `holonics_engine::deposit::deposit_step`): an entry's
first moment moves toward the section's covector at the rate `a = 2^(−FIRST_RATE) = 1/8`, and then the entry steps by
`η m/(⌊√v⌋ + 1)` with the moved moment. For one entry, write `x` for its displacement from the section's own centre (where that
section's covector is zero), `p = η m/√v` for the step it carries, and `κ = η h/√v` for the grip, `h` the curvature the section's
code has there. The second moment moves at `2^(−8)` and is held fixed across the few sections a step is carried. Then a section is

```text
p′ = (1 − a) p + a κ x          friction on the carried step, then the grip
x′ = x − p′                      free fall along the carried step

M = [[1 − aκ, −(1 − a)], [aκ, 1 − a]] = fall · grip · friction        (section_factors)
det M = 1 − a                    with no rate in it                    (det_eq)
tr M  = 2 − a − aκ                                                      (tr_eq)
x″ = tr · x′ − det · x           the place alone                       (place_recurrence)
K + 1/K + 2 = (2 − a − aκ)²/(1 − a)                                     with multiplier_trace_det
```

Free fall and the grip are shears and friction is a boost: the objects' three kinds, composed in the order the code runs them. The
move's class is read from one number:

- **It turns where `a (1 + κ)² < 4κ`** (`turns_iff`): `κ` between 0.0334 and 29.97 at `a = 1/8`, the lower edge `a/4` for a small
  grip. There the pivots are a conjugate pair, the place swings by about `√(a(κ − a/4))` a section and shrinks by `√(1 − a)` a
  section whatever the rate: an e-fold in 15 sections.
- **Under the edge it creeps**: two real pivots, a fast one near `1 − a` (the carried step forgetting) and a slow one near `1 − κ`
  (the place closing on the centre).
- **Over a count of sections `W` with `κW` far under one it is free fall**: the place travels by the pushes alone and nothing has
  gripped it back.

**Sections about different centres do not commute** (`swap_residue`). Two sections with centres `c₁` and `c₂`, taken in the two
orders from any pair, differ by `aκ (tr − 1)(c₁ − c₂)` in the place and `a²κ (1 + κ)(c₁ − c₂)` in the carried step. This is the
link law of `swing.two-anchors-fail-to-commute` on the pair, and it is the lens's crossing (0.7, `interpretation`): a strand that
has met two others carries the order it met them in, in its place and in its carried step. A line's state after a stretch of
sections is a word in these moves, and the residue of a reordering is a product of such commutators, which is what a Cayley graph
of the moves draws and what a gyration measures for two boosts (`lorentz.wigner-general`, `motion.two-turns-compose`). What does not transfer: the Rubik's
cube's group is finite and its moves are isometries; these moves shrink (`det = 7/8`), so a reordering's residue fades at the
friction's rate and a word's far past is forgotten. A grip whose strength follows the cycle of the stream is a pump on the pair
(the parametron's monodromy over the cycle); no read of this record reaches it.

## 4. The rate arm, read as one gripped move

The reads ([receipt](receipts/2026-11-30_deposit_move/README.md)): both arms from one saved state of the line (W142b at 2,000
sections, rate `2^(−12)`); the control keeps the rate and the arm halves it. Forward code on the same 100 held rows (19,200 places),
nats a place:

| read | control end | control mean | arm end | arm mean | end minus mean, control | arm | ratio |
|---|---|---|---|---|---|---|---|
| after 200 sections, mean of 100 states | 1.1537 | 1.1489 | 1.1465 | 1.1453 | 0.0048 | 0.0012 | 0.25 |
| after 600 sections, mean of 400 states | 1.1448 | 1.1328 | 1.1362 | 1.1319 | 0.0120 | 0.0043 | 0.36 |

**The model.** One mode under the creeping move: `x′ = (1 − k) x + noise` about a bottom, a state's held price its square. The
grip `k` and the standing spread `V` are both proportional to the rate (`κ = η h/√v`, and `deposition.rate-temperature-standing-spread`).
The control stands at `V`. The arm starts from a draw of the control's spread and cools toward `V/2` as `e^(−k s)`.

**What it says of an end-minus-mean gap.** Over a mean shorter than `1/k` the states inside the mean have travelled freely, so the
gap goes as the rate squared (a ratio of 0.25 at half the rate). Over a mean longer than `1/k` the gap is the standing spread,
which goes as the rate (0.5). Between them the ratio drifts from the one to the other, later for the cooler arm.

**The fit** (`gripped_walk.py`): `1/k = 90` sections at `2^(−12)` (the four gaps stay within 0.001 from 70 to 100) and
`V = 0.0186` nats.

| quantity | model | read |
|---|---|---|
| end minus mean: control at 200, at 600; arm at 200, at 600 | 0.0053, 0.0121, 0.0007, 0.0041 | 0.0048, 0.0120, 0.0012, 0.0043 |
| the arm's advantage at its end: at 200, at 600 | 0.0083, 0.0093 | 0.0072, 0.0086 |
| the arm's advantage at its mean: at 200, at 600 | 0.0037, 0.0013 | 0.0036, 0.0009 |

Two numbers are fitted to the four gaps; the four advantages were not fitted. So the mean's advantage fell from 0.0036 to 0.0009
because a mean of 400 states sheds the control's spread too, and its limit under a long mean is zero; the end's advantage tends to
`V/2 = 0.009`.

**The bottom.** Each read less its modelled spread gives the bottom under it: 1.1351 to 1.1362 at 200 sections and 1.1262 to
1.1269 at 600, a fall of 0.0089, 0.0094 (control, from its end and from its mean) and 0.0093, 0.0090 (arm). The two rates fell
alike. Halving the rate cost none of that fall over these 400 sections.

**Where the line stands against the move's edge.** `κ = 1/90 = 0.011` against the edge 0.0334: these modes creep, a factor of
three under the turn. At a grip proportional to the rate they would begin to turn near `2^(−10.4)`.

**Not checked.** Whether the bottom's fall is the stream's mix moving toward the held rows' register or a fall that would stand on
any mix (the records of November 18 read the level as traded by the mix). The scatter between two draws of an end state on these
rows. Each read is one state. The two arms did not meet the same sections. The model is one mode, and a spectrum of grips would fit
the control's two gaps as well.

## 5. The promise, and the curvature the engine prints

Each section prints `transfer`, the step before priced on this section's covector. By 50-section block the arm's transfer over the
control's is 0.79, 0.72, 0.77, 0.73, then 0.70, 0.66, 0.71, 0.85, 0.75, 0.67, 0.76, 0.71: about 0.73 from the first block, where
a promise proportional to the rate would read 0.5. With `t(η) = −ηA + η²B` (`A` the covector's agreement with the carried step
at the state before it, `B` the curvature along it), `ηB/A = (½ − ρ)/(¼ − ρ) = 0.48` at `ρ = 0.73`: along the carried step, on the
next section, the control's step covers about half the way to that section's least, and the halved step a quarter. The transfer's
autocorrelation halves by a lag of four sections and is gone by 32, so this promise is the following of neighbouring sections.
Its sum over 400 sections is 1.1 nats a site; the bottom fell 0.009. That is the give-back of 98.4 to 99.9% read on November 29,
and §3 says where it goes: what a section's move gains on its neighbour is the residue the next centre takes back.

**The printed curvature reads none.** In the deposit's pass `external` prices `deposit_step(m, v)` at the moments before this
section's covector moves them, and `transfer` prices the step the section before deposited, which is that same step with its
carried remainder. Their difference, printed as `curvature`, is −67 and −95 millionths of a bit a site a section against transfers
of −6,192 and −4,655, so `octave=` is the transfer's sign alone and reads "double" on every save. A law on the neighbour's
transfer always asks for more rate; the two rates of an arm read the curvature the single pass was meant to.

## 6. The cooling law

**What a halving buys and what it waits.** On the end state, half of the spread that remains: 0.009 nats at `2^(−13)` (read:
0.0086 at 600 sections), 0.0045 more at `2^(−14)`, 0.002 more at `2^(−15)`, of 0.0186 in all. Each octave waits twice as long
(an e-fold of 90, 180 and 360 sections). It moves no write: the terrain panel stood at 63 of 96 records whole on both arms at
both reads. A mean of states sheds the same spread at no cost in rate.

**The law as a store's own dynamics** (0.6, `interpretation`; its rest point 0.55). The rate's exponent is a store, read by the
excursion of the state from its own mean:

```text
θ̄ ← θ̄ + (θ − θ̄) · 2^(−(rate − 6))        the state's mean on the grip's own clock (1/k = 64 sections at rate 12, doubling an octave)
s = Σ_i g_i (θ_i − θ̄_i)                   a section's covector on the excursion: the grip's power on it
halve where Σ s over a grip time stands above its own scatter; double where it stands below; hold between
```

`s` is the transfer's sibling: the same product with the state's mean in place of the state before. Where the excursion is heat,
the section's covector pushes it back and `s` is positive: the grip does work against the excursion, a boost, and the rate falls.
Where the end leads its mean down a slope every section shares, `s` is negative and the rate rises. **The rate rests where the
swing turns without work.** On the reads of §4 the excursion's price at the control is 0.0120 over 400 sections against a lead of
at most a quarter of the bottom's fall (0.002), so the law halves at `2^(−12)` and again at `2^(−13)`; it rests near `2^(−14)` if
the bottom's fall is the deposit's and lower if it is the mix's. The six in the mean's leak is the grip read here (`κ/η = 2^5.5`
at these modes) and enters as a founded read with its row, never as a dial.

**Held against the engine's constants.** The friction `a = 2^(−3)` sets the edge `a/4`; the rate `2^(−12)` puts the held modes
three times under it. The second moment's rate `2^(−8)` (256 sections) is longer than the grip time read here (90), so `√v` is
steady across a grip, as §3 assumes. The step octave of `step_transfer` is the neighbour's line search and is the law this one
replaces.

**What follows for the card.** No further rate arm reads anything this record does not give: the gaps, the advantages and the
waits of the next octaves follow from `k` and `V`. The card's hours belong to what binds (the unit bank of November 29).

## 7. Scores

- **"The line is a walk at its rate's temperature" (this thread, November 29; marked held).** Its substance stands as the
  creeping class of the move with a spread proportional to the rate, fitted above. Its wording is withdrawn: it left out the
  carried step, the move's class and the residue of sections that do not commute, which are what the lens asked for.
- **"The gap's 0.25 means a deterministic overshoot" (the lead, 23:40 UTC) and this thread's free-fall reading of 23:50.** Half
  right: 0.25 is free travel inside a mean shorter than the grip time. The read at 600 sections (0.36) and the model give the
  spread proportional to the rate over longer means; no turn is read.
- **The lag price** (+0.0015 bits a site on fresh sections at 200): +1,512 with a standard error of 3,607 millionths, and −2,688
  at 600. No lag price is resolved.
- **The news clock** (this thread's guess of November 29: 2.6 of 4.16 bits at 0.55): a miss. The lead's ruler read 1.32 and 1.49
  bits against 1.43 and 1.45 for fixed hazards. The misread term: her news runs 2.9 bits a place, so a five-byte unit crosses 10
  to 15 bits and every span up to 32 bits forgets inside one to four units; news does not tell a head word from other content.
  The content gate is the term (the unit bank, `holonics_engine::field::unit_bank`).

## 8. Owners

- Lean: `HolonicsResearch/HNN/DepositMove` (`section_factors`, `det_eq`, `tr_eq`, `place_recurrence`, `disc_eq`, `turns_iff`,
  `swap_residue`), built from source against the pinned toolchain; the research library's whole build was not run.
- Atlas: `deposition.section-one-move`, `deposition.gripped-walk-end-minus-mean`, `deposition.rate-rests-where-swing-turns-without-work`,
  `receipt.transfer-prices-neighbours`.
- Receipt: `receipts/2026-11-30_deposit_move/` (the ruler, its output, the reads and the block table).
- The cooling law has no owner in the engine. Its statement for Lean (the excursion's power as the sign of the rate's move under
  the creeping model) is a box of #410.
