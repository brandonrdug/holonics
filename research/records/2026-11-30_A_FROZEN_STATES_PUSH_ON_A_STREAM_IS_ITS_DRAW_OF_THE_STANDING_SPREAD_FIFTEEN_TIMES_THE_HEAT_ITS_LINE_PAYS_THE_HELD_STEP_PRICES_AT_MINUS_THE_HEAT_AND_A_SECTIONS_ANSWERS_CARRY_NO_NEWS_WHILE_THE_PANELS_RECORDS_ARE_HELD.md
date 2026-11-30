# A frozen state's push on a stream is its draw of the standing spread, fifteen times the heat its line pays; the held step prices at minus the heat; and a section's answers carry no news while the panel's records are held

November 30, 2026 (written 04:43 UTC). The run-time thread, after the first read of `read-world-covectors` on six arm states (the
lead's, 03:48 UTC) missed its guess. Refs #404, #405, #410. Derived from the deposit's code and read from logs already on disk;
nothing was run on the card. Grade: §3's balance `formal-checked` in its scalar form (`HolonicsResearch/HNN/StreamHeat`), its
matrix form `proved-derived` here; §4 `measured` on the lead's logs; §5 built and not yet run; §6 scores and fixes guesses.
Receipts: [the guesses and the tables](receipts/2026-11-30_worlds_one_tension/README.md).

Computational object: the helical pair interaction. Touches the pair (an entry's place and the step it carries); the helix, faces
and placement, the cell holonomy, the tube and the tower thread stay attached.

## 1. The occasion

The record of this morning on the terrain's worlds asked which stream pushes against which at a shared entry, and its ruler read,
at one frozen state, the products of the streams' summed covectors in the metric of the deposit's step. The guess (`GUESS_R1`) took
a state's rest for those mean covectors cancelling: the passage and the sentence world pushing back on the arithmetic world by what
it pushes. At five states nothing cancels. The other streams' products with the arithmetic world stand under 6% of its own.

## 2. What the tree held

| Subject | Owner |
|---|---|
| A deposit's rate is a temperature: `P H Σ + Σ H P = P C P`, the standing cost `¼ tr(PC)`, shed by a mean of states | atlas `deposition.rate-temperature-standing-spread` |
| A section is one move on an entry's place and its carried step: friction `1 − a`, grip `aκ`, free fall; `det = 1 − a` | atlas `deposition.section-one-move`; Lean `HNN/DepositMove` |
| A first moment at `a = 2^(−3)` on a white covector keeps `a/(2 − a) = 1/15` of its variance | atlas `deposition.first-moment-noise-floor` |
| A shared entry rests at its regions' lever point; the streams' covectors read against each other at one state | atlas `deposition.shared-entry-lever-point`; `athena::ruler::tension::read_world_covectors` |
| The section lines' `external`: this section's covector priced on the step the moments held before it | `holonics_engine::learner::deposit_pass` |

What it lacked: a stream's cost written under the carried step, and so what a frozen state's push and its held step's price are to
each other at rest.

## 3. The law

From the code (`holonics_engine::deposit`, `holonics_engine::learner::deposit_pass`): an entry's first moment moves toward the
section's covector by `a = 2^(−FIRST_RATE) = 1/8`, and the entry steps by the moved moment over the root of its second. Near a rest
position write `x` for the state's place against it, `q` for the step it carries, `K = P H` for the grip and `ξ` for the section's
draw of the covector (covariance `C`, drawn anew a section):

```text
q′ = (1 − a) q + a K x + a P ξ
x′ = x − q′
a stream's cost  E_X = ½ (x − c_X)ᵀ H_X (x − c_X),  H = Σ_X H_X,  Σ_X H_X c_X = 0,   moves by   ΔE_X = −⟨g_X, q′⟩ + ½ q′ᵀ H_X q′,  g_X = H_X (x − c_X)
```

Where the second moments `X = E[x xᵀ]`, `Y = E[x qᵀ]` (the place with the step held before it) and `Z = E[q qᵀ]` stand:

```text
a Y = a X Kᵀ − Z                    the cross moment's balance
Z   = W + Wᵀ,  W = (1 − a) Y + a X Kᵀ    the place's balance
⇒  Z = (a / (2 − a)) (X Kᵀ + K X),      Y = ((1 − a) X Kᵀ − K X) / (2 − a)          whatever the noise
```

Under a trace against a stream's curvature both `X Kᵀ` and `K X` read one number, `F_X = tr(H_X P H X)`: the power of the standing
spread in that stream's standing covector. So at rest, for every stream and whatever entries the streams share:

| reading | at rest |
|---|---|
| a frozen state's push on `X`, `Σ_k C(X, k) = xᵀ H_X P H x` | `F_X` |
| the price on `X` of the step held before a section, `⟨g_X, q⟩` | `−(a / (2 − a)) F_X` |
| the heat `X` pays a section, `½ qᵀ H_X q` | `(a / (2 − a)) F_X` |

A stream's own centre adds a standing covector `−H_X c_X`, the lever's tension, to its own product `C(X, X)` and takes it off
through the others'; the step and the place have mean zero at rest, so it leaves the three rows as they are.

**The composition.** The push is the spread's own covector, large and of no direction a line follows; the carried step has
already descended along every draw it holds, so it meets the next section against the grain by the heat; and the two differ by
`(2 − a)/a`, the first moment's window alone: fifteen at an eighth. No rate and no stiffness stands in the ratio. To first order
in the step `F_X = ½ tr(H_X P C P)`, the term this thread's guess of 04:08 UTC called the heat.

**With a stream still travelling.** A displacement along directions too slow to have closed carries a first moment equal to its
covector. It adds a drift `D_X` to both reads: `descent = D + F`, `fall = D − (a/(2 − a)) F`, so

```text
F = (2 − a)(descent − fall) / 2          D = (a · descent + (2 − a) · fall) / 2
```

Lean: `rest_carried` (the scalar balance, any `κ`), `spread_and_drift`; `cost_step`, `mean_cost_step`, `diff_product`,
`diff_product_scatter` for the step's two orders and the read's four-group product. What does not transfer from the scalar form is
nothing but the trace identity `tr(H_X X Kᵀ) = tr(H_X K X)`, which holds for symmetric `H_X`, `X`, `H`, `P`.

Supposed: a cost quadratic about the rest position; sections drawn anew; the second moment held across the sections a step is
carried.

## 4. The readings (logs of the first build, 32 sections a state)

**The streams do not lean on each other.** At AB9w_400 the three streams' own products are 71.2 (the arithmetic world), 369.8 (the
sentence world) and 386.1 (the passage) bits a section and sum to the whole's 816.5 ± 43 within 11. At five states the passage's
and the sentence world's products with the arithmetic world are −4.0 to +6.3 and −1.9 to +2.2 against its own 62 to 355.

**The generated worlds are drawn anew; the passage carries over.** A section's group is its count modulo eight, so groups at
distance `d` hold section pairs at lags `d`, `8 − d`, `8 + d`. The arithmetic world's products read 70.0, 71.0, 71.5, 73.7 at
`d = 1..4` and the sentence world's are as flat; the passage's fall from 408 to 369 to 389 at AB9w_400 and by 5 to 22% at the
others.

**The spread read from scatter** (the arithmetic world; its sections are drawn anew and her shares at its places are calibrated,
so its scatter is its curvature): 0.83 ± 0.60, 0.69 ± 0.37, 0.36 ± 0.14, 0.25 ± 0.17 and 0.48 ± 0.28 of its push at the five
states, 0.77 to 0.94 of it the world's own scatter and the rest the passage's and the sentence world's.

**The push against the line's own step.** At AB9w_400 the push over every stream is 816.5 bits a section and the state's own
section lines price the step it held at 128.8 (`external`, the mean of its last 199 sections). At `a = 1/8`: a spread of 644.7, a
drift of 171.8 and a heat of 43.0 bits a section. The factor of six is no difference of scale (0.75).

**The scatter is no curvature for a passage.** Read as a curvature, every stream's scatter gives 10,826 ± 4,924 bits a section at
that state, thirteen times the push. A passage's covector varies with its content, and that variance is no stiffness.

**What the arithmetic world's stream is.** Its answers code at 0.0051 bits a place over a third of its compared places and its
expressions at 1.166 over the rest: operands no reader can know. Its covector and its scatter are its expressions'. A record's
answer carries 0.030 bits, so a draw at the face's own temperature writes at least 0.88 of any kind's records whole. The terrain
panel writes 53 of its 96 whole at the same state. The panel's records are held: one expression in sixteen by its own key
(`athena::world::held`), never written into a section. A product is one of 1,000 expressions and a bracket word one of 1,092; a
copy or a reversal one of eleven million.

## 5. The ruler's second build

`read-world-covectors` (`athena::ruler::tension`) now reads seven streams a section: the arithmetic world's answers' places in two
halves and its other places in two halves (a kind's regions to the halves in turn, so each half holds every kind alike), the held
records' answers (`athena::world::record_held`: as many regions as the section's arithmetic ones, read and never deposited), the
sentence world and the passage. Beside the products it prints each stream's code by kind with the share of records a draw writes
whole and the share at an answer's first place, seen and held (`WORLD_CODE`); the fall of each stream's cost along the step the
state holds (`WORLD_STEP`); the read's power against the state's second moment and the first moment's rate (`WORLD_POWER`); and
the split's planted law (`WORLD_PARTS`). `tools/world_covectors.py` prints a cost's fall, push, spread, drift, heat and the
scatter's read of the spread, with planted controls (`tools/test_world_covectors.py`, 15).

Projected from the first build (four calls a section, 50 s for 32 sections): seven calls, under 2.5 minutes a state, about 0.7 GB
on the host. The lead's card read AB9w STATE.400 with it at 04:49 UTC: 32 sections in 61.4 s (§6, and the receipts' `tables.txt`
§8).

## 6. The guesses

`GUESS_R1` (the cancelling) is scored in `GUESS_streams.txt`: its shares missed and its planted control was built wrong (halves
by a region's parity, which is its kind's).

`GUESS_T1` (04:08 UTC, the scatter's term) is scored in `GUESS_heat.txt`: the arithmetic world's own scatter is the largest part
at every state (held); the sentence world's part is 0.02 to 0.06 where over 0.3 was guessed (missed); the ratio it called heat
over descent is the spread's share of the push, and the heat is a fifteenth of the spread. The term it left out is the carried
step, a constant of the engine the guess was not held against.

`GUESS_T2` (04:28 UTC) and `GUESS_T3` (04:41 UTC) are fixed for the second build at AB9w_400: the held step's fall over the
deposited streams at 90 to 190 bits a section; seen answers whole at 0.94 or more a kind; held products and bracket words under
0.6 and 0.8 and held copies and reversals within 0.05 of seen; the arithmetic world's held step between −5 and +30 bits a section;
the two reads of its spread agreeing.

The rule fixed with them. Where the held products and bracket words fall and the held copies stand, the arithmetic world as drawn
teaches a table of a thousand rows and the panel asks for the rows it withholds: the next world's expressions do not repeat, and
more of the present world buys nothing, since the answers it writes carry no news. Where held copies read whole and the panel
writes eleven of sixteen, the writer's reading is repaired before an arm is judged by a panel. And an arm's push at a frozen state
is read as its draw of the spread: a stream's fall is read from the step the state holds.

**The scores** (the second build's read of AB9w STATE.400; `GUESS_heat.txt`, `tables.txt` §8). Held as guessed: seen answers whole
at 0.96 to 1.00 a kind; held products at 0.480 (a table); held copies and reversals at 0.999 beside the seen 0.999; the
arithmetic world's held step at −1.25 ± 0.99 bits a section; the two reads of its spread agreeing (99.6 ± 6.8 and 79.9 ± 40); the
read's power 0.923 of the state's second moment; the expressions' halves 0.931 ± 0.024; 61.4 s. Missed:
- the held step's fall over the deposited streams is 26.4 ± 3.3 bits a section, not 90 to 190. The section lines' external is the
  fall on the one section that follows a step, whose passage the step shares; over the 32 sections ahead the passage's fall runs
  53 down to 26 by group. The generated worlds' falls are under zero, as a stream at rest gives (§3): the sentence world −9.6
  against a heat of 16.3, the arithmetic world −1.25 against 6.6;
- held bracket words read whole at 0.997 and held sums and differences at 0.956 and 0.969, where a table was guessed: each is a
  law that carries to the records never written;
- the sentence world holds less drift in its push than the arithmetic world (0.027 against 0.051); the stream that travels is the
  passage (0.156);
- a half read whole less its two parts holds 1.3% of the whole's power, where a millionth was guessed: the split by place is not
  additive to about a ninth in amplitude (not located; the codes do not depend on it).

What the rule then says, and what it got wrong. Products are the one table, so the product's form is the world's repair. Held
copies read whole where the panel wrote eleven of sixteen, and the rule sent the repair to the writer; the writer is faithful. The
panel set its held record fourth in a region where the line's regions hold two, and the same writer wrote sixteen of sixteen of
five kinds with one record before and with none
([the record of the panel's posing](2026-11-30_A_CHAINS_LAW_REACHES_THE_COUNT_OF_UNITS_ITS_REGIONS_POSE_THE_TERRAIN_PANEL_SET_A_HELD_RECORD_FOURTH_WHERE_THE_LINE_TRAINS_TWO_A_REGION_HER_WRITER_IS_FAITHFUL_AND_A_REGIONS_COUNT_OF_RECORDS_IS_DRAWN.md)).

## 7. Not checked

- The second build on more than one state; its memory on the host.
- The drift at AB9w_400 is now parted by stream: the passage's 58 bits a section of 372, the arithmetic world's 5.4 of 105, the
  sentence world's 6.7 of 252. The passage's part is a centre that moves with its content: the held step's fall on it fades from
  53 to 26 bits a section over the eight groups of sections ahead.
- The matrix form of §3 and the expectation `E[q²] = 4n² tr(C_X P C_k P)` in Lean (#410); the scalar balance and the four-product
  identity are checked.
- The spread's cost itself, `½ tr(H_X Σ)`: it needs each mode's grip, which neither read gives.

## 8. Owners

`athena::ruler::tension::{read_world_covectors, WORLD_STREAMS, WORLD_GROUPS}`; `athena::world::record_held`;
`tools/world_covectors.py`, `tools/test_world_covectors.py`; `lean/HolonicsResearch/HNN/StreamHeat.lean`; atlas
`deposition.stream-descent-heat`.
