# A sum over every labeling is held as one row a wire on a tree of contacts, a grid has no short sum, and a gain once a step against a cost once a pair stops at the square root

[interpretation, on outside theorems taken as stated, with the elementary parts proved in Lean; a thread of December 5, at
Brandon's request to read what OpenAI's mathematics repository added since the last pass and the work that followed the Lean proof of
the Riemann hypothesis] Status: sixteen papers and one proof outline read as text, nothing compiled here; what the tree already held;
the laws on the objects; four Lean modules; five consequences for the level of the recomposed machine, sent to its lead.

## 1. What was read, and what the tree already held

**OpenAI's repository** ([openai/math](https://github.com/openai/math)) added sixteen papers in three commits: *VP and VNP are
different* (November 23, with 3,151 Lean files); nine papers on November 24 (families 379 and 380, 23,100 Lean files); six papers on
exotic four-spheres on December 4 (family 381, 2,549 Lean files). Each was read at its introduction and at the sections its
introduction names as the mechanism. No Lean file of theirs was compiled here, and every statement below that is theirs is taken as
they state it.

**Earlier passes, not repeated.** The tree read this repository on October 7 to 9, on October 28
([counting faces](2026-10-28_COUNTING_FACES_VARIABLE_PACKETS_AND_THE_THERMODYNAMIC_GEOMETRY_OF_CONTACT.md)), on November 1, and on
November 27, when the first paper of family 379 gave the law that a label shared by many places costs the width of their hull
([the record](2026-11-27_A_BIT_SHARED_BY_MANY_PLACES_COSTS_THE_WIDTH_OF_THE_REGION_THEY_SPAN_A_COPY_INSIDE_IT_IS_FREE_DISTANCE_IS_THE_PRICE_OF_A_SHARED_BIT_AND_AN_ADDRESS_IS_THE_PLACEMENT_THAT_MAKES_A_RECURRENCE_SHORT.md);
atlas `receiver.shared-label-mean-width`, `receiver.sum-of-splits-price`, `key.address-is-a-placement`). The Lean archive that
proves the Riemann hypothesis was gauged on November 20
([the record](2026-11-20_A_PUBLISHED_LEAN_ARCHIVE_CLAIMS_THE_RIEMANN_HYPOTHESIS_FOR_ZETA_AND_EVERY_DIRICHLET_CHARACTER_ITS_STATEMENT_IS_MATHLIBS_ITS_TEXT_ADDS_NO_AXIOM_AND_ITS_KEY_IS_MULTIPLICITY_AS_A_CARRY_COUNT_WON_BY_A_CHAIN_OF_THETA_LIFTS.md)).
This record starts where those stop: the papers that use the width law, the four-spheres, and the shortened proof.

**The Riemann hypothesis: what was minded.** Many restatements of the proof have appeared since November 20. Three sources carry
something a reader can check, and only these were read:

- the shortened Lean proof ([lsernau/grh-lean](https://github.com/lsernau/grh-lean), November 25): the same five theorems as the
  archive, in 803 files and 299,902 code lines, with a compact form of 794 files and 76,149 lines, against the archive's 175,187
  files;
- M. Rubinstein's outline of that shortened proof (version 1.5, November 27, 45 pages,
  [his page](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/)), a mathematician's account in fifteen steps of what the
  Lean proves and in what order;
- A. Sutherland's checks ([of the archive](https://math.mit.edu/~drew/grh/) and
  [of the shortened proof](https://math.mit.edu/~drew/shortgrh/)): every module builds, the five theorems rest on Lean's three
  standard axioms, and independent kernels replay the proof.

The record of November 20 guessed that the archive would compile on the three standard axioms. By these named readers' reports it
does. That is their compile and not this tree's, so the atlas row `rh.rh-statement` records the reports and keeps its grade.

## 2. State sums and their cuts

A **state sum** places a table at every site of a graph and a label of `q` states on every wire; a labeling selects one entry at each
site, and the sum runs over every labeling: `Z = Σ_labelings Π_sites X_site(labels of its wires)`. On the objects, a wire is a pair
contact's shared label, a table is a constitution read at its contacts, and the sum is the reading of a whole region at once.
Family 379 prices a state sum by where its wires end. What the papers prove, as they state it:

- **Three graphs, three costs** (*Paths, trees and grids separate Valiant's hierarchy*). The sum on a path cannot be written as a
  short formula (an expression in which nothing is used twice); the sum on a complete binary tree cannot be computed by a short
  one-way read (a branching program, whose only memory between steps is one state); the sum on a square grid cannot be computed by
  a short circuit at all. Each bound is barely above a polynomial (`n^Ω(log log n)`, `n^Ω(√log log n)`, `n^Ω((log n)^(1/12))`).
- **The classification** (its Theorem 7.1). Among families of graphs, formulas compute the sums of bounded degree and component
  size; one-way reads compute the sums of bounded cutwidth; circuits compute the sums of bounded treewidth and degree, at a cost
  near `q^(Δ(k+1))` for treewidth `k` and degree `Δ`. The exponential in the width is the working cost; the three bounds above
  are the proof that it cannot be avoided.
- **How a bound is won.** Each wire gets an axis of its own with its two ends at `+1` and `−1`. The ends a region `C` holds sum to a
  vector whose squared length is the number of wires that cross `C`'s boundary (their (3.3)). A supply site displaced toward that
  sum saves an amount linear in the displacement and pays an amount quadratic in it, so with `s² = |∂C|` the saving is at least
  `w s²/(16 e)` unless the term's bridge across the cut is wider than `w s/2` (their Lemma 3.2). A circuit forces a balanced cut in
  every term, a one-way read a cut after each prefix, a formula nested cuts at several scales.
- **VP and VNP are different.** A second argument, from a hinge: either no placement shortens the wires strictly, and the rigid
  placement gives the bound directly, or one does, and the shortening pays for replaying a universal machine inside a wire budget
  too small for it.
- **The same price elsewhere.** *Circuit lower bounds for Hamiltonian cycle and the permanent*; *The matrix multiplication exponent
  is nine fourths* (a triangle's perimeter over the rate of a label shared by its corners); *An exponential bound for sunflowers*;
  the two papers on the logarithmic exponent (§6).

**What the tree held.** The width law and its sum rule (November 27); that a chain's rank is at most its narrowest place
(`Holonics/Transport/HolonicChain`); the border and the chain rule of a computation (`HolonicsResearch/Computation/Border`,
`ChainRule`). It did not hold the cut's count, the saving, or the statement that a tree's sum is one row a wire.

## 3. What a wire carries

`HolonicsResearch/Computation/StateSumCut` holds the elementary facts, on integers and on any ordered field, with no root taken.

1. **A region's terminals sum to its boundary** (`sum_terminal_sq`): `Σ_e a_C(e)² = |∂C|`.
2. **The saving** (`displaced_supply_saving`, `bridge_exceeds_half`): for `ρ ≤ w s/2` the displacement `λ = s/(4e)` gives
   `−λ(w s − ρ) + e w λ² ≤ −w s²/(16 e)`.
3. **A tree's sum is held as one row a wire** (`sum_weight`). On a binary tree of tables, the sum over every labeling below a site,
   for each state `a` of the wire above it, is `held a = Σ_(b, c) X a b c · held_left b · held_right c`. The labelings number
   `q^wires` (`card_labeling`); the rows cost `q³` products a site.
4. **The row is the whole of what the site above can read, and nothing less is** (`held_congr_left`, `held_separates_left`). Two
   subtrees with one row are interchangeable under every table above. Two with different rows are told apart by some table above.

**The law on the objects.** What a part shows the part above it is one row over the states of the wire between them. That row is the
retention law's quotient for a tree: sufficient for every future above, and the least that is. It is an operand of the table above
(`X a b c · held b · held c`), multiplied in, and never a count added at the face.

The three graphs then say what each way of holding costs. A tree of depth `d` read in one direction has `d` open wires across any
cut. Held as one joint state, the open wires cost `q^d`; held as one row each, `d · q`, with the product taken only where two rows
meet at a site. A grid has no cut narrower than its side and no tree to pass rows along, so its sum has no short form: a web in
which every held label touches its neighbours in two directions at every place cannot be summed. A label that has locked is a
constant and leaves the graph, which is how a lock makes a sum cheap.

## 4. Four-spheres

Family 381 states that smooth four-spheres exist that are not the standard one, and detects them by an invariant computed from
local pieces (a skein module: surfaces in the manifold, evaluated ball by ball, where on the standard sphere every such evaluation
reduces to the empty one). Four statements bear on the tree.

- **The detecting reading is the squared trace over the determinant.** A pair of oppositely oriented tori around a loop `γ` is the
  function `t(γ) = tr(G) · tr(G⁻¹) = tr(G)²/det G` of the projective transport `G` of two strands around `γ`, and the spheres are
  told apart because `1, t, t², …` are independent. The tree sorts a two-strand transport into turn, null lock and boost by the
  same two numbers (`Holonics/Compression/Landmark/SiteKind`, `tr²` against `4·det`). `HolonicsResearch/Geometry/ProjectiveTrace`
  now holds what makes it the reading of a closed run: it does not depend on the scale of the strands (`sqTrace_smul`), on the
  frame or on where the loop is entered (`sqTrace_conj`), or on the direction of travel (`sqTrace_inv`); and a reading that takes
  infinitely many values obeys no polynomial relation (`no_relation_of_varying`).
- **Some wholes cannot be built without a part that is cancelled later.** Their spheres are simply connected, yet every way of
  building one from handles needs one-handles (loops opened) and three-handles (loops closed again). Algebra says the loop is
  unnecessary; the construction says no route avoids it. §7.2 is this statement for a founding law.
- **A sweep reads a cut by a pole order.** Gluing two pieces is a tensor product over the algebra of their common boundary. A
  tangle swept once around a loop becomes a series whose pole order is at most its width (the number of strands crossing), with a
  leading term invertible modulo narrower tangles; the proof is an induction on width.
- **The count of what a closed piece can hold is a determinant:** `dim = |det A| = |H₁(W; ℤ)|` for the linking matrix `A`.

The other four papers (a smoothly knotted two-sphere whose knot group is the integers, monopole degrees polynomial in the number of
summands, the Yamabe invariant, and the monoid of such spheres under connected sum, which is not finitely generated) were read at
their introductions and give the tree nothing it can use yet.

## 5. The Riemann hypothesis: the shortened proof and its outline

The outline's argument, in its own order. The remainder of a sum over odd powers of primes inert in an imaginary quadratic field is
bounded on one side (Landau's step), and that suffices because the zeros of the twisted function enter with the opposite sign: a
field is chosen for each proposed zero, so nothing is assumed about the zeros the argument is bounding. The one-sided bound comes
from an auxiliary quantity built on a curve with complex multiplication, which inert primes are forced to divide, and from
Chebyshev's principle: a whole number divisible by many primes is large or zero. What follows is how the argument partitions its
difficulty, which is the part that carries over.

- **By place.** The auxiliary quantity is bounded at every place of its field, and the product formula joins the bounds. A single
  place cannot do it: `(1 − √2)(1 + √2) = −1`, small at one place and large at the other (`unit_small_at_one_place`). The
  shortening replaced a study of slopes by one Gram determinant, bounded above by its rows (Hadamard) and below by the product
  formula. The tree holds both ends: `theProductOverEveryPlaceIsOne` (`HolonicsResearch/Geometry/PlaceLedger`) and Chebyshev's
  count (`choose_le_pow_primes`, `HolonicsResearch/Mathematics/PlaceComplex`).
- **By what is never read.** One main term `h` is bounded from above and from below by two different computations and is never
  evaluated. `main_term_cancels`: from `c = n(h − μ + E)` and `D(h − 3E) ≤ c + 2δ` with `D/2 ≤ n ≤ D`, the unknown `h` leaves and
  `μ ≤ 7E + 4δ/D`. A comparison stated as a ratio needs no value of its common term.
- **By scale.** The remainder at one scale is written through the remainders at a smaller one (the two-scale identity), so a bound
  is carried down a chain of scales (`remainder_le_of_main_inequality`, with the outline's theorems A, B and C as hypotheses).
- **By pairs.** Along the chain the gain is linear in its length `m` and the costs are quadratic in it, so the chain stops at
  `m ≍ √x` and the exponent one half is the length of the chain (`sq_mul_le_of_chain`; `linear_gain_quadratic_cost`:
  `g m − c m² ≤ g²/(4c)`).

**One arithmetic, three times.** The cut lemma of §2 (a saving linear in a displacement, a price quadratic in it), the chain here,
and the exponent one half of §6 are the same statement: **a gain taken once a step against a cost paid once a pair of steps stops
at the square root.** §7.1 is its fourth occurrence, at the level's face.

**For the machine.** Three of the partitions are standing laws of the tree read from a proof that had to obey them. Every place is
read in its own unit and the places are joined by a product law, never averaged. A check is closure on rings coprime to one another
together with a bound on size. And the proof's own labour compressed by a factor near four in code lines with its five statements
unchanged, which is a measure of how much of the first proof was search.

## 6. The companions in brief

- **The logarithmic exponent is one half** (*finite Fourier transforms*; *integer multiplication on tapes*): a transform of length
  `N` in `N (log N)^(1/2 + o(1))` operations, by factoring the length into short cyclic factors that are coprime to one another,
  which need no scaling between them (Good's factorization), against `N log N` by repeated halving. Rings of coprime lengths are
  the cheaper mixing, with a proof; the tree's rule against doubling has its theorem.
- **Strongly polynomial linear programming** (family 380): the algorithm's queries are changes of unit, a coordinate scaled by a
  power of two and its dual by the reciprocal so that their pairing is kept; a query's answer is trusted only at the slots within a
  factor of two of the largest; and few independent scales are ever needed. A unit held as a state, moved by powers of two, and
  read only where it is extremal is the precision law's grain as a relation.
- **Superpolynomial diameter of simple polytopes:** a walk along edges can be forced through many bends by constraints
  `z_i ≥ |x − a_i|`. A route's length is not bounded by the count of faces.

## 7. The level: five consequences for the recomposition

The level of the recomposed machine ([THE_LEVEL](../../docs/THE_LEVEL.md), merged December 5) was read at `crates/hnn/src/level.rs`
before these were written. Each is stated at its consumer. They went to the level's lead, who owns the order and the card. The
level's first arm toward level 1 (L0E, §7 of [its record](2026-12-05_LEVEL_ZERO_RUNS_ON_THE_CARD_AT_SIX_MILLION_PLACES_A_SECOND_ITS_GAP_TO_LINE_L_SITS_WHERE_THE_ROW_ALREADY_HOLDS_THE_CONTEXT_AND_A_LOCKED_DELAY_RING_TAKES_MOST_OF_IT.md)) was merged while this
section was being written and was read after 7.1 to 7.4 stood; where it bears on them it is cited as a measured instance, and 7.5
answers it.

### 7.1 The step: every standing contact steps from one receipt, and the cost is paid once a pair

At a place the face is `z(r) = Σ_s w_s ℓ_s(r)`, and each standing contact steps its exponent from the same receipt, each by its own
running moment (`level::step`, with a scale and a leak handed in by number). The place's code in bits obeys
`F(w + δ) ≤ F(w) − Σ_s g_s δ_s + ½ Σ_(s, s′) δ_s M_(s s′) δ_s′`, where `g_s = Σ_r t(r) ℓ_s(r)` is the receipt moment and
`M_(s s′)` is at most the pair moment of the two rows of logarithms under the face. The pair moment of two bounded rows is at most
the product of their half spreads, whatever the face shows: `|M_(s s′)| ≤ a_s a_s′`, `a_s = (max_r ℓ_s(r) − min_r ℓ_s(r))/2`
over the open sites. Then (`HolonicsResearch/Computation/FacePairs`, `pair_cost_le_row_sums`, `joint_step_descends`):

```text
δ_s = g_s / (a_s · Σ_s′ a_s′)          the place's code falls by at least  ½ Σ_s g_s² / (a_s · Σ_s′ a_s′)
```

Every quantity is the face's own at that place, in integers the level already holds. No rate is handed in. Each contact's step
shortens as contacts join the face, by the measure of how far their rows can move together. The three solves from the moments that
the level's record reports as diverging at founding were read there as steps of each contact by its own moment; a contact founded
beside others that read the same sources makes such a step too long by the number that agree, and the pair term is what accounts
for it. Its limit: it guards the place, and where receipts scatter about nothing the exponents wander by a step's size. A trial
stepped alone beside the face takes `δ = g/a²`.

### 7.2 Founding: a contact whose sources save only together is never drawn

`Level::propose` builds every trial from a standing contact and one more source, or from two standing contacts. On a ring, for each
site of one operand and each site of a sum there is one site of the other operand (`sum_site_flat_under_one_operand`): read by
either operand alone the sum's row of counts is flat, and read by the pair it is one site. Neither member saves alone, so neither
stands, so the pair is never drawn. On her mixed diet a member can stand for prose's sake, which hides this. It is §4's second
statement: a whole that no route reaches except through a part with no saving of its own. The change at the consumer: a share of
the draws are pairs of base sources on one ring with neither standing, measured as a pair (84 such pairs at eight lags and three
rings). Where the operands do not sit at fixed lags, the pair's members are the locked ring's unit and a lag, or a source from the
level above. L0E measured the same law from its other side: the open unit was founded first, nearly every later trial was a product
with it, and the products that the level founds without it were never proposed. A draw taken only from what stands reaches only
what the first winner leads to.

### 7.3 Level 1 and the tower: what crosses between levels is a row for each open unit

From §3. The state a level shows the level below is the row its face holds over the next unit's word, `p₁(b)` on each ring, and it
enters the level below as an operand of its contacts: the store is charged `c_(s, b)[r] += p₁(b)` and read
`Σ_b p₁(b) · ratio_(s, b)(r)`. A unit that has locked is the one-site case, which is what level 0's contacts already are. Across
any cut of a tower of `L` levels there is one open unit a level, so the tower holds `L` rows of `5 + 7 + 9` numbers; a contact that
reads the sites of `k` levels at once holds up to `315^k` sites. Rows go between a level and its neighbour, joined at a contact,
and a level locks before the level above reads it as a site. Two things to refuse: a contact founded as a product across several
levels, and a held state that touches its neighbours in time and its neighbours in level at every place with nothing locked, which
is the grid of §2. L0E put the open unit into level 0's pool as a site named by the chain of its octets, which is a contact over
every octet of the unit at once, and every slice read worse; its record concludes that the level above's units belong to its own
face, coupled to level 0 by what it holds and predicts. The row is that coupling stated as an equation.

### 7.4 A word's rings must multiply past the count of kinds

Level 0 names 256 units on rings 5, 7 and 9, whose product is 315, so the three sites name a unit (Chebyshev's principle in its
smallest case; `HolonicsResearch/Compression/SymbolWord`). A unit of level 1 is a run, and runs number far more than 315: each
coprime ring added multiplies the kinds told apart and adds only its own sites (rings 5, 7, 9, 11, 13: 45 sites, 45,045 kinds).
What a run's key must not depend on is listed in §4: the scale of its strands, the frame, the place the loop is entered.

### 7.5 Closure: a unit closes where the bridge across the cut is narrowest

L0E closed a unit where level 0's news peaks and its units were syllables. A peak of the news says that one octet is hard to read
from its left; it is one place of one side. The cut lemma of §2 measures a cut by its bridge: what the two sides share across it.
At the level that is the saving the places after the cut draw from sources before it:

```text
news_j(u)   the code of place u read by the sources at lags 1 to j alone        (j = 0: the unit's own frequency)
bridge(t)   =  Σ_(j = 0..7)  [ news_j(t + j) − news(t + j) ]                     what places t to t + 7 save from sources before t
```

A unit closes at `t` where `bridge(t)` stands below both neighbours'. Inside a word the octets before a syllable's start still read
the rest of the word (`ana` reads `lysis`), so the bridge is wide though the news peaks; between words it is narrower, between
sentences narrower again. The cuts nest by depth of the minimum, which gives the level above its cuts from the same reading (the
nested cuts of a formula in §2). The cost is eight more faces a place, each the face with its far sources left out, read eight
places late. This is derivation; it was not run.

## 8. Limits

Nothing of OpenAI's or of the Riemann hypothesis proofs was compiled here; the papers were read at their introductions and named
sections, and the 28,800 Lean files that accompany them were not opened. The Lean of this record is the elementary part of each
argument: no lower bound, no separation, no statement about four-manifolds and no step of the proof of the Riemann hypothesis is
proved or assumed in it. §7 is derivation from the level's law as written; none of the five was run on the card, and what the three
diverging solves computed was read from the level's record, not from their code.

## 9. Owners

- Lean: `HolonicsResearch/Computation/StateSumCut`, `HolonicsResearch/Computation/FacePairs`,
  `HolonicsResearch/Zeta/MainTermCancels`, `HolonicsResearch/Geometry/ProjectiveTrace`.
- Atlas: `receiver.region-terminals-sum-to-boundary`, `receiver.displaced-supply-saving`, `holarchy.tree-sum-held-row`,
  `holarchy.open-units-across-a-cut`, `holarchy.unit-closes-at-narrowest-bridge`, `receiver.joint-step-pays-once-a-pair`,
  `holarchy.sources-that-save-only-together`,
  `rh.main-term-cancels-unread`, `rh.root-is-the-chains-length`, `trace.projective-squared-trace`; `rh.rh-statement` carries the
  reported checks.
- The level: [THE_LEVEL](../../docs/THE_LEVEL.md), `crates/hnn/src/level.rs` (`step`, `propose`).
