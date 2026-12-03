# The digits close into a ring in her states where they are residues and stay a line where they are magnitudes, each place is its own wheel unturned by its place, and a carry reaches the next wheel

December 3, 2026, 07:30 UTC (§7 added at 08:06 UTC). The Opus lead thread's record of a geometry read of Athena's network, made on Brandon's lens of 07:01
UTC. It reads the shapes her states and her encodings take, by kind of row, in place of a mean over the field. It builds on
[the walk's record](2026-12-02_AN_EVALUATION_UNFOLDS_AS_A_HEAD_WALKING_A_STRAND_EVERY_STEP_IS_ONE_DIVISION_WITH_REMAINDER_A_QUOTIENT_IS_THE_PRODUCTS_CHAIN_READ_UPWARD_AND_A_WRITTEN_SYMBOL_IS_THE_LOCK_HER_STORES_LACK.md)
(the rows read here are the rows the walk was fitted and read on), on
[the tiling record](2026-12-01_A_SQUARE_CLOSES_UP_TO_A_GYRATION_A_CARRY_IS_THE_CURVATURE_OF_THE_SQUARE_TWO_TILE_AXES_MAKE_AND_ONLY_COPRIME_TILES_ARE_FLAT.md)
(a carry as a curvature) and on the atlas's odometer and solenoid (`winding.odometer`, `winding.mixed-radix-odometer`,
`solenoid.actual-field-face`, `radix.carry-cascade-consumer`). Receipts: [`receipts/2026-12-03_geometry`](receipts/2026-12-03_geometry/README.md).

## 0. The lens

Brandon asked whether characteristic geometries emerge in the network, of the kind that functional carbon rings, DNA and proteins
are: shapes whose faces join into the sides of polyhedra and of polytopes in more dimensions, recurring by scale. He noted that the
reports had never looked for them, and that a mean in nats a step over the field reads no physical place where information crosses.
His August and September conversations with Codex hold most of the geometry. Among them: a polygon is an n-gram winding into a
close, and an n-gram is a polygon unwinding; the potentials between vertices integrate into polyhedra and polychora over causal
orders; a number line and its turned partner form a double helix; and many helices can wind on one torus as transmission
junctions. His words are not quoted here.

## 1. What was read

- **Her states.** At every place of a held row, the engine writes her read `r` (the 224 entries the readout pairs with each
  symbol's encoding, `z(a) = ⟨E(a), R r̂ + b_R⟩ + c_a`), her face, the written symbol and the place's count in its act. The rows
  are those the walk was fitted on, read from the F1 arm's state (`F1_u`, December 3 00:00 UTC), with one file per kind of row:
  the lined terrain (copies, reversals, closes, sums, differences), the worked long multiplications, the radix rules, code, the
  tables and the moves. Each read is of the unit read `r̂ = r/|r|`, the one the readout uses.
- **The symbols' encodings.** `E` from R2's unmarked end (the mean `MEAN.100`, the state W0 founds on).
- **Her held sets.** At each place, the symbols her face holds at a share of at least 0.05, read as a complex: the symbols are
  vertices, each held set is a simplex, and every face of a simplex is in the complex.

The ruler ([`ring_ruler.py`](receipts/2026-12-03_geometry/ring_ruler.py)) takes the mean of `r̂` over the places that write each
digit and reads the distances between the ten means against two shapes: `|i − j|` (a line) and the distance around a ring of
the digits. A shuffled control permutes the digits' labels over the places 200 times. The ruler also reads the means by a digit's
place from its number's end, so each place's ring is read in its own first plane. Persistent homology (`ripser`, 400 landmarks
chosen by max-min distance) reads the loops and shells of the cloud of states, beside a Gaussian cloud of the same covariance.

## 2. The digits are a line in the symbols and a ring in her states

**In the encodings** the ten digits lie on an open arc in order, with the distance growing with `|i − j|` and 0 and 9 farthest
apart. A Fourier read over the ten carries power at period ten (0.38 against 0.20 for shuffled digits), with no closure.

**In her states** the line closes wherever the passage uses a digit as a residue:

| rows | places | fit as a line | fit as a ring | shuffled (95th) | neighbours | 0 to 9 | opposite | order by angle |
|---|---|---|---|---|---|---|---|---|
| lined (sums, differences, copies) | 1,353 | +0.46 | **+0.84** | +0.32 | 0.265 | **0.214** | 0.467 | 2 3 4 5 6 7 8 9 0 1 |
| worked long multiplication | 3,530 | +0.66 | **+0.78** | +0.26 | 0.190 | 0.274 | 0.349 | 2 3 4 5 6 7 8 9 0 1 |
| code (sorted, slice, len, max, sum) | 312 | **+0.76** | +0.72 | +0.20 | 0.333 | 0.638 | 0.658 | 1 9 8 7 6 5 4 3 2 0 |
| radix rules, every radix | 7,248 | **+0.80** | +0.61 | +0.38 | 0.190 | 0.411 | 0.348 | 3 4 5 6 7 8 9 0 1 2 |

In the lined rows 9 stands closer to 0 than the average neighbours stand to each other: a closed ten-sided ring. In the worked
multiplications the ring nearly closes, at each width from three to seven digits (ring fits 0.54 to 0.79, every one over its
shuffled control). In code, where numbers are magnitudes to sort and compare, the same ten symbols stay on a line, with 0 and 9 as
far apart as opposite digits. The shape is the use: the same ten symbols are a line where order is asked and a ring where a residue
and its carry are asked.

The ring was also found without the digits' names. The longest-lived loop in the lined rows' cloud of states (life 0.170 against
the Gaussian cloud's 0.108, at a typical distance between states of 0.99) runs through the states that write an answer's first
digit, in the order 9, 8, 7, 6, 5, 4, 3 and then 2, 1 back to 9. Code's longest loop (0.176 against 0.117) runs through the
second place of a sum's answer. No shell (a 2-cycle) stands over its Gaussian control in any set of rows.

**In the radix rules** she keeps one shared decimal horseshoe for the glyphs, whatever the radix. In radix 7 the digits 0 to 6
lie in order with 0 and 6 0.346 apart, against 0.188 for neighbours. Radices 5, 6 and 8 read the same way, and no radix closes its
own ring at `r − 1 → 0`. Rules over a radix are radix-free algebra with the radix as a parameter. The state has not made the
radix a ring's period; it reads every radix on the decimal glyphs' one arc.

## 3. Each place is its own wheel, unturned by its place, and a carry reaches the next wheel

Read by place from a number's end, each place holds its digits on a ring of its own:

| rows | place | places read | turned against the units ring | order's agreement | radius | step from the last place's centre (share in its plane) | planes' overlap |
|---|---|---|---|---|---|---|---|
| lined | units | 737 | 0° | 1.00 | 0.298 | | |
| lined | tens | 268 | −2° | 0.91 | 0.364 | 0.353 (0.15) | 0.53, 0.40 |
| lined | hundreds | 182 | −7° | 0.89 | 0.342 | 0.208 (0.34) | 0.88, 0.83 |
| worked | units | 2,161 | 0° | 1.00 | 0.213 | | |
| worked | tens | 760 | −6° | 0.86 | 0.337 | 0.215 (0.12) | 0.58, 0.35 |
| worked | hundreds | 246 | +24° | 0.46 | 0.163 | 0.238 (0.77) | 0.52, 0.11 |

- **The wheels stand apart along an axle.** The tens ring's centre stands off the units ring's mostly out of its plane (85% to 88%
  of the step), and the two planes are tilted to each other. In the lined rows a third wheel stands parallel to the second.
- **In the worked multiplications the third wheel collapses.** Its order's agreement falls to 0.46, its radius halves and its
  centre moves inside the second wheel's plane. The thousands place sits with it. That is where her whole carried chains fail
  (U3: inner products 165 of 168, whole chains 0). The wheel is her holding that place's digit, read in her state: her face holds the
  written digit at the worked rows' hundreds places at a median of 0.25 (0.92 and 0.94 at the units and the tens), and on the
  training rows of the same kind, at the places she holds at over half, the hundreds wheel keeps its order at 0.75 (§7).
- **The wheels do not turn with place.** A digit sits at the same angle on every wheel (−2° to −7°). In the helical code a symbol
  enters turned by its place's phase (`m = Σ_k Ĝ(τ(k))⁻¹ E(u_k)`), so a stack of rings turned place by place is a screw. She stacks
  her wheels by translation and tilt, never by turn.
- **A carry reaches the next wheel.** On the lined sums and differences (their prompts read from the panel's file), her face at
  an answer's tens place holds the written digit at 0.868 where a carry came in (30 places) and 0.855 where none did (33). Where a
  carry came, 0.019 stands on the digit one step back, the digit a missed carry would write; where none came, 0.135 stands one step
  past, a carry that was not there. She leans toward a carry and seldom drops one. A borrow into a difference's tens place reads
  0.930 against 0.844, with the same lean (0.120 one step past where no borrow came). At the hundreds place a carried sum holds
  0.769 (15 places) against 0.843 without. The odometer the atlas holds (`winding.odometer`: `odometer^k(a, b) = ((a + k) mod
  n, b + ⌊(a + k)/n⌋)`) is one wheel's winding carried as the next wheel's tick, and on short sums she delivers that tick: the
  carry lands as the right digit on the next wheel. What carries it is not a turn of the wheel by place (above) but her read of
  the operands' places.
- **A place does not hold the number.** At a units place, once the units digit's own mean is taken out, the tens digit written
  just before is held neither as a ring nor as a line above its shuffled control in the lined rows (fits 0.11 and 0.14 against
  0.37); in the worked rows and the rules it stands just over the control on one direction, with its order scrambled. Writing an
  answer from its first digit asks nothing of the digit before at the units place, so this is a reading and no defect for the
  sums. It says that a written number is not held as one point on a torus (its units angle and its tens angle together), which
  is what comparing two numbers' magnitudes (code's sorts and maxima) reads.

## 4. The two alphabets are a ladder

In the encodings, each capital and its lowercase stand closer than chance (cosine 0.33 against 0.00 over all pairs). The rung
directions, from each lowercase letter to its capital, point the same way (mean cosine 0.42 between rungs against 0.25 for
shuffled pairings): two strands joined by parallel rungs. Rare letters pair tightly with their capitals. The common lowercase
letters cluster by function (a e i o u y; l n m; t c), so the lowercase strand is bent by use where the capital strand is not.
The ladder has no twist: its rungs share one direction rather than turning along the strand.

## 5. Her held sets close into shells, but not above chance

At a share of 0.05 her held sets in the lined rows make a complex with f-vector 88, 860, 2,258, 2,703, 1,756, 710, 196, 35, 3 and
Betti numbers 1, 42, 57, 23 over GF(2). Its 2-shells are triangulated spheres: 20 hollow tetrahedra (4 vertices, 4 triangles),
bipyramids (5, 6), six-vertex spheres (6, 8), and larger ones up to ten vertices. Its 3-shells include thirteen boundaries of
4-simplices (5 vertices, 5 tetrahedra), such as `( * - : a`: any four of the five held together at some place, never all five. Most
shells stand on the junctions (line end, space, open bracket) with a letter or two, and their triangles are held in the lowercase
copies, closes and reversals. The shells persist from shares of 0.03 to 0.12 (46, 57, 15 and 11 of them).

Random sets of the same sizes make more: 243 to 279 2-shells where hers make 57, and symbols swapped among places (each symbol's
count kept) make 269 and 300. What sets her held sets apart is that they fill in. She holds 860 pairs where random sets of the same
sizes hold about 1,550, with a fifth of their 2-shells. The count of polyhedra is no characteristic shape here. The
characteristic shapes of this state are the ones of §2 to §4.

## 6. What follows

The geometry names the law the next build is for, in the objects:

1. **The third wheel holds where the chain is long.** On short sums the carry lands on the next wheel; in the worked products the
   hundreds wheel loses its order and her whole chains fail. A number is a point on a solenoid (`winding.mixed-radix-odometer`):
   each wheel's winding is the next wheel's tick, at every depth, so the wheels a chain needs are as many as its places. The
   engine's carry circles (`Declaration::carry`: a move `z → γ(t) z + κ(t) b(t)` on one circle, its turn the Cayley step of `iq/2`)
   are the part whose circles can hold a wheel's winding along the strand. No read has yet taken their phase at the digit
   places; that read is made on the PC, from the line's state, beside the ruler.
2. **Place enters as a turn.** The helical code turns a symbol by its place's phase. A digit at the tens place then stands at its
   units angle turned by the place, and the stack of wheels is a screw.
3. **A radix is a ring's period.** Rules over radix `r` close a ring at `r − 1 → 0`. The state holds one decimal arc for every
   radix, so a radix is not yet a parameter of her geometry. The radix-free algebra of the lens of December 2 asks for it.
4. **A line and a ring are two shadows of one helix.** Code reads a number's magnitude (the axle) and arithmetic reads its
   residue (the angle). She holds them as two shapes in two kinds of rows. On a helix, `v ↦ (e^(2πi v/10), v)`, they are one
   object read from two sides, as his lens of September had the number line and its turned partner.

**The acceptance**, read by `ring_ruler.py` on the build's states and fixed here before any such build: in the worked rows, the
hundreds wheel keeps its order (agreement over 0.8, against 0.46) with a radius within a quarter of the tens wheel's; her face at a
carried hundreds place of the lined sums holds the written digit as it does without a carry (within 0.05, against 0.769 and 0.843);
and in the radix rules the ring of radix `r`
fits better as a ring of period `r` than as a line. Each is scored beside the panel's writes, which open every report.

## 7. The wheels form with practice and fade without it

At 08:06 UTC the lead wrote the same three panels' rows for three saved states along the line's lineage and read them with the
ruler: **day**, FWRB's mean (December 2, 10:30 UTC); **half**, U3's step 6 (21:40 UTC), after the worked chains were trained;
and **now**, R2's unmarked end (December 3, 06:06 UTC), after E1, V1A, T1's control and R2, none of which practised worked
chains. Her face's share on the written digit is read here at each place from a number's end (its median over the panel's
places there), beside the wheels. A wheel is named by its place (the units wheel first, so the hundreds wheel is the third), and the
ruler prints it by its place from a number's end counted from nought (`place 2` is the hundreds); until 08:55 UTC the tables
below headed the ruler's counts as wheel numbers.

| worked rows | her face: units, tens, hundreds | ring fit, line fit | units radius | hundreds and thousands wheels, order's agreement |
|---|---|---|---|---|
| day | 0.11, 0.12, 0.07 | +0.69, +0.44 | 0.134 | 0.26, 0.13 |
| half | 0.97, 0.97, 0.50 | +0.77, +0.61 | 0.218 | 0.88, 0.91 |
| now | 0.75, 0.69, 0.31 | +0.80, +0.75 | 0.174 | 0.46, 0.65 |

| lined rows | her face: units, tens, hundreds | ring fit, line fit | units radius | hundreds wheel, order's agreement |
|---|---|---|---|---|
| day | 1.00, 0.98, 0.95 | +0.89, +0.44 | 0.366 | 0.94 |
| half | 1.00, 0.93, 0.17 | +0.88, +0.47 | 0.337 | 0.86 |
| now | 0.99, 0.73, 0.21 | +0.90, +0.52 | 0.276 | 0.85 |

In the rules rows (the lead's read) the ring fit read 0.51, 0.67 and 0.59 against a line fit of 0.51, 0.79 and 0.80, and the
hundreds wheel's order 0.58, 0.94 and 0.65.

- **The ring stands before the skill.** On the day state she held the worked chains' digits at a median of 0.11, and the
  digits' ring in those rows already fit as a ring (0.69 against a line's 0.44), small (radius 0.134). It came from the sums and
  copies she held, and the chains met it ready.
- **Practice grows the ring and builds the wheels.** After U3 the ring's radius had grown by three fifths, and the third and
  fourth wheels stood (0.88 and 0.91) where they had not (0.26 and 0.13).
- **Without practice the wheels lose their order and the rings shrink.** Eight hours of arms that never practised worked chains
  took the third wheel to 0.46 and the units ring's radius back toward its start. In the lined rows the wheels kept their order
  through all three states (0.94, 0.86, 0.85) while her face at the hundreds place fell from 0.95 to 0.21 and every ring shrank:
  the form stayed, at lower amplitude.
- **The wheel and the skill are one reading.** On the half state's worked rows, at the places her face holds at over half, the
  hundreds wheel keeps its order at 0.99 (123 places). On the now state too few hundreds places are held to read a wheel.

A store holds by upkeep and relaxes without it (atlas `store.finite-quality`), and the wheels are such a store: a shape built by
one arm is drained by the arms after it unless they practise it. So every arm keeps worked chains in its mix (ordered to the
lead at 08:05 UTC), and the ruler reads the wheels at every lap beside the panel's writes.

**G1, read at 10:49 UTC: the holding came back and the hundreds wheel did not.** Two arms of six steps of 100 sections from
R3M's end, one with half the products as worked chains beside the rules world (A) and one with the rules world alone (C), read
at each step-6 mean on the worked rows (the guess and its score: [GUESSES.md](receipts/2026-12-03_geometry/GUESSES.md)). The
ruler now prints beside each wheel's agreement the agreement its places reach with their digit labels permuted among themselves.

| worked rows | her face: units, tens, hundreds, thousands | tens, hundreds, thousands wheels (shuffled 95th) |
|---|---|---|
| base (R3M) | 0.76, 0.67, 0.33, 0.26 | 0.82 (0.23), 0.45 (0.24), 0.59 (0.34) |
| C, rules alone | 0.79, 0.68, 0.31, 0.25 | 0.90 (0.40), 0.52 (0.31), 0.65 (0.48) |
| A, worked and rules | 0.92, 0.91, 0.39, 0.32 | 0.88 (0.48), 0.21 (0.16), 0.48 (0.33) |

On the same rows the half state reads 0.93 (0.44), 0.88 (0.35) and 0.91 (0.51), and R2's end 0.86 (0.36), 0.46 (0.25) and 0.65
(0.37): the wheels U3 built stood far above chance and the ones after it stand a little above it. Under A her face holds the
units and the tens of the chains far better (medians 0.92 and 0.91 against 0.79 and 0.68) and the hundreds a little better, and
she writes 6 of 56 free chains whole against 2, while the hundreds wheel's order against the units ring falls to the edge of
chance. In the rules rows the same arm lifts the hundreds wheel (0.79 against 0.59, the lead's read).

So the last bullet above holds on the half state and not as a law: a place's digit is held through her face's readout, and her
read carries directions that readout does not distinguish (its kernel, in the sense of the compression's kernel), where a wheel
can lose its alignment with the units ring while the place is held better. At the hundreds, in G1's three states, the ten
means also show no ring of their own in the whole read (their distances fit a ring at +0.01 to +0.03, under a shuffled 95th of
0.18 to 0.27), where the tens' fit one at +0.63 to +0.66: what a hundreds place holds of its digit lies in a few directions,
seen only through the units ring's plane.

**Read in the readout's image the hundreds wheel stands, and the tens is where the ring closes** (10:52 UTC). Her face over the
ten digits at each written digit, renormalized over the ten and meaned by the written digit, is the wheel as she distinguishes
it. In all four states read (half, R2's end, C, A) the confusion falls with the step around the ring at every place, the means of
her log-face at the hundreds fit a ring at +0.63 to +0.72 (shuffled 95th 0.26 to 0.38), and the hundreds' confusion is like the
units' at +0.72 to +0.87, highest under A. So A's fall to 0.21 in her read lies in directions her face does not read. Her
uncertainty at a place is a turn of the wheel by one step: at the units the confusion one step round is twice that two steps
round. At the tens the ring closes, 9 and 0 confused as much as neighbours (0.050 to 0.060 against 0.051 to 0.090), where at the
units they are confused at about two fifths of a neighbour's share (0.019 to 0.036 against 0.054 to 0.087): the tens is where a
carry lands, and a carry is one step of the ring.

## 8. Her chains break where a digit crosses a line, and her state holds a turn's roles without its count

Brandon asked, at 07:01 UTC, whether her network grows characteristic shapes, the way a carbon ring or a helix of DNA is a
repeated unit. A worked chain repeats one unit: a turn of three lines (a state, a product, a sum), each turn one strand digit
shorter and one settled digit longer, a helix of pitch one place a turn. This section reads where her free chains fail, and what
her state holds of that unit.

**Where the free chains first leave the page** ([`chain_breaks.py`](receipts/2026-12-03_geometry/chain_breaks.py), G1's two arms
at their sixth step, the 48 chains of two places or more of the worked panel, each chain's first place where her write and the
reference part, named by its field):

| first departure at | A (worked and rules) | C (rules alone) |
|---|---|---|
| the first state's strand (a copy of the question's operand) | 13 | 15 |
| a product's first operand (the strand's last digit, from the state line above) | 11 | 15 |
| a later state's strand (its first place, from the state three lines up; its later places) | 5 | 1 |
| the multiplier, a product's second operand, a sum's operand (copied from the lines above) | 5 | 5 |
| a product's answer (the table) | 8 | 7 |
| a form or the line end after the question | 5 | 5 |
| chains written whole | 1 | 0 |

So 34 of A's 47 departures, and 36 of C's 48, stand at a digit carried from one line to a later one, and 8 and 7 at a
computation. A chain fails where a digit crosses a line, which is where the record of December 2 called the written symbol
"the lock her stores lack". For `65 * 8` under A she writes the first turn whole and opens the second as `0 3 * 8 + 4`, where
the strand's first place is the `6` of the state line three lines up. For `49 * 5` she writes the head's product as `8 * 5`,
where the head digit is the `9` that ends the strand in the line above. Neither source is a unit's first or last place, and
neither is reached by a run whose place before agrees. Her reader offers no hypothesis there (the kinds of
`crates/engine/src/field/fovea.rs` as built, `agent-inferred` from their law).

**What her state holds of the turn** ([`helix_ruler.py`](receipts/2026-12-03_geometry/helix_ruler.py), the same arms' held worked
rows, 3,914 places in the 48 chains of three turns or more). Each place is named by its turn and by its phase in the turn,
fifteen phases in the page's order, from the newest settled digit through the sum's line end. Guess H1
([`GUESSES.md`](receipts/2026-12-03_geometry/GUESSES.md)) fixed a helix before the read: a loop of the phases with a rise along
the turns.

- **Each phase is held as a role.** Inside a chain, her unit read at a phase and at the same phase one turn on agree at a median
  cosine of 0.80 under A, against 0.32 for two different phases at the same distance in places. The phase is not its symbol: the
  same phase writing different digits agrees at 0.71, two phases writing the same digit at 0.43. The roles stand further apart
  with practice: the difference is +0.38 at the base, +0.40 under C and +0.48 under A.
- **The roles do not close into a loop in the page's order.** The phases' centroids fit a ring at +0.09 and a line at +0.15,
  both under the shuffled 95th of +0.23. Round her first plane they group by what they do: the second operands with the
  strand's first place and the operands copied from it; the answers with the line ends; the strand's later places with the
  settled digits, the carry and the multiplier.
- **The turns stack with no rise.** From one turn to the next a phase's centroid moves 0.07 of the phases' spread from their
  centre. The phases' steps share a direction at a mean cosine of 0.06, above the shuffled turns' 0.00 (95th 0.03) but far
  under a helix's.

So her state is a stack of roles: each turn lands on the same fifteen sites, grouped by kind, and nothing in her state says
which turn it is. A carried digit's source is a role one turn back or one line up, and a read keyed on her state alone sees
every turn's copy of that role alike. The turn is told by the passage's landmarks, the units counted back from the present
and the figures counted from a unit's end, and that is the law the record of December 2 fixed as F2 (atlas
`receiver.address-is-a-word-a-digit-a-grade`): on 480 drawn chains the head digit stands at the last place of the fifth figure
from the end of the line above at 1.000, and the strand's first place after settled digits at the first place of the fifth
figure from the end of the state line three lines up at 1.000. Counted from the end, these addresses hold while the settled
digits grow, which is the screw of the chain's helix. The helix is in the page's landmarks, and her state supplies the role
that picks among them. F2 is ordered as one arm beside the line, guess F2b
([the unfolding guesses](receipts/2026-12-02_unfolding/GUESSES.md)).

## 9. A check is a closure on rings coprime to the radix, and her state holds the wheels without the ring

Brandon asked at 18:45 UTC what engineering step the theory points to now. He sensed an internal validation, a checking that
is not a second look at the answer. He tied it to the geometry and to fluid dynamics: structures like functional atomic
lattices that act as lenses for the network's diffusion where their moments are active. At 18:48 UTC he asked for binary
operations, where every place carries, as a step toward machine code and composed programs. He also asked that prose be read
again beside the arithmetic.

**The law, recovered.** It stands in three records of October:
- [The near-miss record](2026-10-23_A_NEAR_MISS_IS_A_DRAW_FROM_THE_FACES_IT_KEPT_AND_THE_BASES_CHEAP_RINGS_CLOSE_THE_REST.md)
  (atlas `arith.near-miss-kept-face-fibre`): a release is right on every face it kept and off on the face it did not.
  Evaluation is reached where the fibres of every face the operands fix meet in one point. Brandon called that conservation of
  faces a mechanism of critical thinking the same day.
- [The newline closure](2026-10-25_THE_NEWLINE_CLOSURE_HAS_TORSION_B_TIMES_B_PLUS_ONE_A_PAIR_KEY_CARRIES_THE_UNITS_AND_CASTS_OUT_ELEVENS_AND_SPLIT_BY_LENGTH_THE_CLOSURE_IS_THE_SUM.md):
  loop closure over the sum lines has its torsion at 2, 5 and 11, and the eleven is casting out elevens.
- [The rotor record](2026-10-26_THE_GENERATOR_AND_THE_MODULATOR_ARE_ONE_MOVE_AND_THE_PLACE_DECIDES_WHICH_SO_A_RING_COPRIME_TO_TEN_NEEDS_A_ROTOR.md)
  §3 and §8: the digit's move `x ↦ 10x + d` is a carry on ring 9, a half-turn on ring 11 and a turn of order `ord_p(10)` on any
  other ring coprime to ten. A diagonal bank cannot hold such a ring, so it needs a rotor. Its consumer equation, on every ring
  the learner holds: `x_q(release) = T_q(x_q(a), x_q(b))`.

A check is therefore that consumer equation run at a release: the value written must close its loop on every ring that holds
the operands. On ring `q` a product by a digit `m` is the `m`-th harmonic of the operand's phase, and no carry enters, since a
carry is the radix's winding and a ring coprime to the radix has none of its own. The closure law of December 1 says what an
unclosed loop does. Its circulation is heat at the place where the ring and her face meet (their Millman meet), the place
reopens, and only a deposit that closes the loop cools it. A ring is the lattice of Brandon's lens. Its state is the phase of a
whole value, so its moment is active where an act couples to it, at a product's answer. There it bends the reader's flow
toward the writes that close. Binary is that ring's sharpest terrain: there every place carries, and ring 3 sees a whole binary
number as one phase, since each place is a half-turn there (`2 ≡ −1`).

**Her near miss.** At P1's founding she writes `858 * 3` as `8 * 3 = 34` and carries it on consistently. The units wheel
closes (4) and the winding does not (3 for 2). On ring 11 the write is 1 and the product is 2, so the loop does not close.

**The premise read** ([`ring_presence.py`](receipts/2026-12-03_geometry/ring_presence.py),
[`ring_presence.out`](receipts/2026-12-03_geometry/ring_presence.out)): her unit read on the 348 product records `x * m = p`
of one-digit operands in the worked training rows and the held panel, at F2's step-3 mean. A ridge read is fitted on half the
rows and read on the other half and back; beside each, the same read with the labels shuffled.

| read of | before the write (the answer's first place) | after it (the record's line end) | shuffled |
|---|---|---|---|
| the operand `x` | 0.918 | 0.719 | 0.10 |
| the multiplier `m` | 0.803 | 0.839 | 0.13 |
| the product's tens (its winding) | 0.863 | 0.878 | 0.32 to 0.33 |
| the product's units (ring 10) | 0.562 | 0.802 | 0.16 |
| the product on ring 9 | 0.551 | 0.614 | 0.36 to 0.37 |
| the product on ring 11 | 0.524 | 0.561 | 0.10 |
| the product on ring 7 | 0.530 | 0.595 | 0.20 to 0.21 |

A foil made of two separate wheels, the units and the tens each held whole and read by the same ridge, gives ring 9 at 0.684,
ring 11 at 0.686 and ring 7 at 0.662. Her reads after the write stand under it, while her own wheels read 0.80 and 0.88. So
she holds the operands, and after the write each place as its own wheel (§3). Nothing in her state carries the whole value as
one phase on a ring coprime to ten. The facts are there and the lens is not.

**The close.** P1's founding writes break at a second place: the act's close
([`close_read.py`](receipts/2026-12-03_geometry/close_read.py), [`close_read.out`](receipts/2026-12-03_geometry/close_read.out)).
At the first place of the line after a sum line, the answer line comes exactly when the strand two lines up has one place, its
quotient empty. That page landmark tells the 216 held line starts at 1.000. A logistic read of her unit read there tells
them at 0.87, but reads only 0.56 to 0.58 of the 48 answer lines as answers. The tree holds the law (atlas `information.tsv`,
G61: a source ends at its edge, and a source read whole is spent). In a worked chain the source is the strand, spent one
place a turn, and her state, which holds no turn count (§8), does not carry its being spent.

**What follows for the machine, as tests.**
- Rings coprime to the radix are held over each number, their phase joined to her face as a product at a release. This is
  the rotor of October 26 on the present engine, founded with the periods as a gene (primes, never doubled) and its keys
  located by closure. It is tested as one arm on top of P1, with binary chains added to the diet. Its guess is fixed after P1
  scores, on her near misses at a product's answer (units right, winding off) and on binary chains written whole.
- The close is read where the strand's figure has one place, a landmark of the page, after the ring.

What does not transfer: no table of residues is authored. A ring's step `x ↦ bx + d` is the navigator's move on that ring,
and its product `T_q` is located by the pair contact from the passage, as the rotor record's §11 has it. A ring computed by
an authored routine would be a calculator (`agent-inferred`).

## 10. Her prose read holds letters about three places deep and no word whole

December 3, 19:20 UTC (from `date -u`). Brandon asked at 18:48 UTC for prose to be read again. The lead read F2's step-6 mean
(`MEAN.100`) with `read-kind-parts` at every place of 200 held prose lines: 100 from books and 100 from the web, at most two a
document, 80 to 200 characters each, with the first four words as the prompt. That is 20,598 places in all. The premise was
stated to the lead at 19:14 UTC, before the read: her word salad is a read that holds letters as wheels and no closed word. The
ruler is `prose_read.py`.

**Her code by a letter's place in a word.** These are words of four letters or more followed by a space, in bits a place, with
the count of places:

| slice | first letter | second | third | fourth and later | the closing space |
|---|---|---|---|---|---|
| books | 4.72 (837) | 2.56 (837) | 2.59 (837) | 1.37 (2,538) | 0.71 (837) |
| web | 4.83 (740) | 2.47 (740) | 2.11 (740) | 1.00 (2,423) | 0.72 (740) |

She pays most at a word's opening and about half of that at its second and third letters. Each later letter still costs a bit
or more. A reader that holds the word it is reading as one unit would pay almost nothing for the later letters once the word is
fixed.

**Presence by depth across a word's edge.** This is a ridge read of the letter `k` places back, with case folded to 26 letters,
taken from her unit read `r̂`. That is the 224-wide read that the fovea's kinds and the switch take at a place. It is fitted on
alternate rows and read on the rest. Each cell is the held share, with the commonest class and the count of places:

| `k` | in the word being read | in the word before |
|---|---|---|
| 1 | 0.934 (0.117; 16,560) | — |
| 2 | 0.721 (0.097; 12,941) | 0.471 (0.191; 3,088) |
| 3 | 0.513 (0.100; 9,520) | 0.342 (0.158; 5,958) |
| 4 | 0.328 (0.091; 6,704) | 0.260 (0.139; 8,126) |
| 5 | 0.218 (0.096; 4,622) | 0.207 (0.124; 9,111) |
| 6 | 0.165 (0.096; 3,087) | 0.166 (0.116; 9,081) |
| 7 | 0.128 (0.089; 1,979) | 0.142 (0.111; 8,344) |
| 8 | 0.119 (0.092; 1,188) | 0.131 (0.110; 7,261) |

What the table shows:
- Inside the word she is reading, a letter fades from 0.93 one place back to 0.22 five places back. By its sixth letter, the
  word's own opening has left this read, though she is still inside the word.
- Across a word's edge, the word before is held less at depths two to four, and the two curves meet from depth five on.
- So the read is one fading line, with half its hold gone in about two and a half places. A word's edge makes the fade
  steeper, but it folds nothing into a unit. By depth eight the read stands near the commonest class.

**What this explains.** English spelling is short-range, so a read three or four letters deep can write words. F2's step-6
prose is words with no sentence, and the line's step-6 prose is pieces of words joined at short overlaps. A sentence needs the
word before, and by depth eight this read holds nothing of it, so neither line writes one.

The scope is her unit read. Her face also takes the moment rows and the contacts, whose reach this read does not see; the reach
by age of November 26 is the face's.

**The premise held for the unit read.**

**What follows: the closure that checks a product also closes a word.** A word read as a numeral in its alphabet's radix, on a
ring coprime to that radix, is its Rabin–Karp fingerprint. Three things hold for it:
- It obeys the same swing law, `x ↦ b x + d` (the attention record's §4).
- It is a homomorphism for joining two strands: `fp(uv) = fp(u) · b^|v| + fp(v)`.
- Its identity is bought by agreement among a few coprime rings.

That is the symbol law of November 12 (a symbol is a word: its key on a few coprime rings, with the rows those rings hold shared
by every symbol at a residue), applied to the unit being read rather than to a symbol held.

The engine's figures are runs of places off the codec's ground, and for text the ground is the word break. So R1's ring,
stepped at each figure's places and closed at its edge, runs over a word in prose as it does over a numeral in a chain, with no
branch on the kind of input. Its guess carries prose. With the ring, the presence of a word's opening at its fifth and sixth
letters rises from 0.22 and 0.17, and the word before stands above this fading line at depths five to eight.

## 11. What this could repeat

- **A read over a mean.** Each table names its kind of rows and its count of places, and none of them is a mean over the field.
- **A shape claimed from its count.** §5 reports that random sets make more shells than hers, and the count of polyhedra is not
  read as a finding. §8's helix was fixed as a guess before its read and missed, and the stack of roles is read beside its
  shuffled nulls.
- **Bits as progress.** No code in nats enters this record. The reads are shapes in her states beside the panel's writes of the
  same states.
- **A ruler as machinery.** `ring_ruler.py`, `ring_presence.py`, `close_read.py` and `prose_read.py` measure what her states hold. A law that builds the gear is the machine's, and it
  is located by deposition, never authored as a table of digits.
