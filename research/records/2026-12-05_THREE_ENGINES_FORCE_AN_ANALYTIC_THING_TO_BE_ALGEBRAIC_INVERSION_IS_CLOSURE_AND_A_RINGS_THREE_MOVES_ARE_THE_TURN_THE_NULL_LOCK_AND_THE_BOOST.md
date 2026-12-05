# Three engines force an analytic thing to be algebraic, inversion is closure, and a ring's three moves are the turn, the null lock and the boost

[interpretation, with the elementary parts proved in Lean; a thread of December 5, at Brandon's request for the approaches to
Hodge and P against NP with Yang–Mills, BSD and Langlands beside them] Status: the approaches that exist, set beside what the tree
holds; the route taken on each with its construction named; two Lean modules; three consequences for the level. No proof of any of
the five statements is claimed.

## 1. The one question, and what the tree held

The five statements ask one thing of five media: when is something that is only consistent made by an actual finite thing? A class
by a cycle, a check by a short program, a field by a particle of least weight, local points by a rational point, local symmetries by
one form. The tree's position stands: Hodge is true, and P and NP differ.

The tree held 145 rows on Hodge, 219 on BSD and 37 on Yang–Mills before this record. The ones this record leans on:
`hodge.class-condenses-by-relaxation` and `hodge.face-functor-full`
([the record of December 2](2026-12-02_ONE_STEP_AT_EVERY_GRADE_A_PLACE_IS_NAMED_AGAINST_LANDMARKS_A_PATH_IS_PRICED_IN_ITS_MEDIUMS_CURRENT_A_CLASS_THE_TURN_KEEPS_CONDENSES_AND_A_SEARCH_IS_A_RELAXATION_WHERE_ITS_PARTIAL_ANSWERS_BLEND.md)),
`hodge.class-places-complex-multiplication`, `hodge.integral-rational-gap`, `hodge.kollar-witness`; `key.adder-place-is-the-two-blends`,
`key.consistency-with-carried-residues`, `key.mirror-separates-finding-from-checking`; `ym.wilson-area-law`, `ym.z2-lattice-net-gap`,
`ym.fixed-lattice-no-continuum`; `bsd.two-descent-exact`, `bsd.analytic-parity`, `bsd.algebraic-parity`, `bsd.rank-clause`;
`motion.fourier-exchanges-shift-and-clock`. It did not hold the second engine below, the inverse as a word, the ring's chirp and
dilation, or the theorem that a lower bound is a learner.

## 2. Hodge: three engines, one object, one functional

**Three engines force an analytic thing to be algebraic.** Every proved case of a Hodge-type statement runs on one.

| Engine | Shape of the theorem | Where it has worked |
|---|---|---|
| Relaxation | what attains equality in an energy inequality is holomorphic | Lefschetz for divisors; Donaldson, Uhlenbeck and Yau; Tian's bubbling; Lawson and Simons in projective space |
| Boundedness at every place | a formal thing bounded at every place of a number field is algebraic | Chudnovsky, André, Bost; Wüstholz on periods; the proof of the Riemann hypothesis of November |
| Rigidity in a family | the places where a class keeps its type form an algebraic set | Cattani, Deligne and Kaplan; Bakker, Klingler and Tsimerman |

The first is the tree's reading of December 2. The second is added here: it is the method of the proof read earlier this day
([the record](2026-12-05_A_SUM_OVER_EVERY_LABELING_IS_HELD_AS_ONE_ROW_A_WIRE_ON_A_TREE_OF_CONTACTS_A_GRID_HAS_NO_SHORT_SUM_AND_A_GAIN_ONCE_A_STEP_AGAINST_A_COST_ONCE_A_PAIR_STOPS_AT_THE_SQUARE_ROOT.md),
§5), an auxiliary section, divisibility against size, and the product formula, and Bost's algebraization theorems are that method
applied to a formal subscheme.

**The object in every codimension is a bundle.** For a divisor the object is a line bundle: the class is its curvature and a
section's zeros are the cycle. Rationally every cycle class is the Chern character of a difference of bundles. So the statement is:
a smooth bundle whose Chern characters all have type `(k, k)` becomes holomorphic after adding and multiplying by algebraic bundles.
A bundle with a connection is holomorphic where the `(0, 2)` part of its curvature is zero, and that part is the one functional to
relax in every codimension.

**Codimension two is a Yang–Mills statement.** For a unitary connection on a bundle of first class zero over a Kähler manifold,
`‖F‖² = ‖ΛF‖² + 4‖F^(0,2)‖² + T(E)` with `T(E)` fixed by the second Chern character and the Kähler class. The class is a cycle
where the energy can be brought down to `T(E)`: the limit is a stable bundle, and Tian's theorem makes energy that concentrates a
holomorphic cycle. A class with a part off the diagonal cannot get there: its `(1, 3)` part is the trace of the `(0, 2)` curvature
against the `(1, 1)` curvature, so its pairing `c` with a fixed bounded form obeys `c ≤ x · y`, `x` that form's bound times the
size of the `(0, 2)` curvature and `y` the size of the `(1, 1)` curvature, and with `y² ≤ E` the `(0, 2)` part obeys `c²/E ≤ x²`
(`mixed_part_keeps_a_floor`). Hodge in codimension two says that floor is the only thing in the way. The construction to make is
the compactness of connections that are nearly Yang–Mills, with nothing lost in the necks, which the record of December 2 named.

**The second engine's construction.** At special places a class is made by a known cycle (on products of tori these places are
dense and each an algebraic number, `hodge.class-places-complex-multiplication`). Bloch, Esnault and Kerz proved that such a class
lifts formally along a p-adic thickening wherever it keeps its type, as a class in K-theory. The construction to make is that lift
as a formal subscheme of a space of bundles, so that its size is read at each place and Bost's theorem applies.

**Cycles have levels.** A cycle's first reading is its class; its second is a point of a torus (Abel and Jacobi), a set of phases on
rings; Mumford showed the readings below do not fit in finitely many rings, and Bloch and Beilinson conjecture a finite filtration
all the same.

## 3. Inversion is closure

The inverse of a move is the rest of its cycle.

- **In an algebra** (`unit_inv_mem`): an invertible element that is a root of a nonzero polynomial has its inverse in every
  subalgebra that holds it, because the inverse is a polynomial in the element. The algebra need not commute. Kleiman's reduction of
  the Lefschetz standard conjecture is this step: the maps built from cycles are closed under composition and act on a
  finite-dimensional space, so one algebraic map from high degree to low gives every inverse. On an abelian variety that map
  exists because intersecting with a divisor is undone by convolving along the group law, and Fourier exchanges the two
  (Lieberman, Beauville).
- **In a finite group** (`inv_eq_pow_pred_card`): the inverse is the power one short of the order, and by this route it costs the
  cycle's length.

Hodge lives where the cycle is short: the degree of a polynomial on a finite-dimensional space. P against NP is the claim that a
long cycle cannot always be skipped.

## 4. P against NP: three lines with a theorem on each side

The official statement is worst case, uniform and polynomial. A learner meets a narrower question: whether a short description can
be found on the sources the world supplies.

| Line | Cheap side | Dear side |
|---|---|---|
| Width of the cuts | sums of bounded treewidth, near `q` to the width | a grid of contacts (`holarchy.open-units-across-a-cut`) |
| Blends | constraint formats whose partial answers blend (Bulatov, Zhuk; `key.adder-place-is-the-two-blends`) | every other format |
| Interference | planar sums whose tables obey the Plücker relations, one Pfaffian (Kasteleyn; Valiant) | a collision that breaks the relations |

- **What November changed, as stated.** VP and VNP are separated by a price that adds under tensor product. Bürgisser proved in
  2000 that VP = VNP over the complex numbers gives NP small circuits under the Riemann hypothesis for Dirichlet characters. With
  that hypothesis proved, as the readers of the November archive report (`rh.rh-statement`; this tree has not compiled it), the
  algebraic separation is a necessary step of the Boolean one with no condition.
- **Where the method stops and the next statement.** A short arithmetic circuit can be rebalanced so that every term has a balanced
  cut; a Boolean circuit cannot unless every fast computation is shallow. Formulas have nested cuts, and for them the statement in
  reach is that depth adds under composition (Karchmer, Raz and Wigderson). The construction to make is a price on their relations
  that never rises under a reduction and adds under composition.
- **A lower bound is a learner.** Carmosino, Impagliazzo, Kabanets and Kolokolova proved in 2016 that a natural lower-bound proof
  against a class of circuits yields a learning algorithm for it. Each cut law the tree proves is a learner for the class it
  bounds. For a one-way read the learner is closed: the rank of the table of pasts against futures across a cut is the least held
  state and its row space is learned from samples (Fliess; Beimel and others). `held_separates_left` is that theorem on a tree.

## 5. A ring's three moves, and the three other statements

**A ring's moves** (`HolonicsResearch/Geometry/RingMoves`). On functions on a ring of `n` sites take the shift by `s` and the clock
by `c`. Three operations act on the pair `(s, c)`:

| Move | On `(s, c)` | Kind | Owner |
|---|---|---|---|
| Fourier | `(c, −s)` | turn | `Geometry/ShiftClock` |
| Chirp, the phase `ψ(a · a)` | `(s, c + 2s)` | null lock | `chirp_shift`, `chirp_clock` |
| Dilation by a unit `u` | `(u s, c u⁻¹)` | boost | `dilate_shift`, `dilate_clock` |

They are the two-by-two transports of determinant one acting on a ring's states (Weil's representation), and their three kinds are
the three kinds of `siteKind`. Every statement holds over any commutative ring with an additive character: integers of the ring of
polynomials modulo `xⁿ − 1` suffice, with no float. A theta function is the state the three keep up to a phase.

- **Langlands.** An automorphic form is a function in step at every place at once. Theta is its seed and the common engine of this
  record: sections of a line bundle on a torus, the auxiliary sections of the November proof, the theta series of Gross and
  Zagier's formula, and the theta correspondence, the first proved transfer between groups (Howe). The route for the tree is the
  trace formula, the closure law as an equation: a sum over closed loops equals a sum over modes. The construction to make is its
  finite form on a ring.
- **BSD.** In its first form the conjecture multiplies `N_p / p` over the primes and reads the rank from the growth. A conic has
  `p + 1` points at every good prime, so all its arithmetic is in finitely many places and one product law. `siteKind`'s squared
  trace against four times the determinant is the discriminant of a binary form, the kind of a conic at the real place; the same
  sort at a prime is Hilbert's symbol, and Hilbert's reciprocity is the product over every place being one. The construction to
  make in Lean is the symbol at an odd prime and the evenness. The route on the rank is the second engine: Kolyvagin's classes are
  auxiliary objects bounded at every place, and the November method, native to curves with complex multiplication, is first to be
  carried to such a curve with two independent points.
- **Yang–Mills.** The gap is proved on a fixed lattice at strong coupling (Osterwalder, Seiler; `ym.wilson-area-law`). The
  continuum step is a tower statement: a map between levels under which the gap, read in each level's own unit, shrinks by a cost
  that sums over levels, which is the two-scale step of the November proof.

## 6. Dimension, interference and timing

- **Width.** A chain holds one row across a cut, a tree one row for each open level, a grid of side `n` holds `n`, and a medium of
  dimension `d` holds `n^(d−1)`. That count is what a higher dimension buys, and physics calls it the area law.
- **Interference.** `N` signals with independent phases add to the square root of `N`, and `N` in step add to `N`. A lock moves a
  sum from the first to the second. The parametron is this as an object: a ring pumped at twice its rate holds a bit as a phase.
- **Timing.** On a ring, time is the site, and a meeting at a site is a product. Across coprime rings a meeting recurs once in the
  product of their lengths.

## 7. For the level

Derived, not run; the order is the lead's.

1. **The held state at a cut is learned as a row space**: the table of future sites against past sites across the cut, whose rank
   in bits is the bridge of the closure item sent earlier this day.
2. **The ring's moves as her operations.** A sum is a shift driven by a source and a product is a dilation driven by a source: the
   residue of `a · b` on a ring is the site of `a` moved by the unit `b`. A founding that can draw a dilation contact reads
   arithmetic with no radix. The moves are the ring's own symmetries; which source drives which is hers to locate.
3. **A lock is measured against the square-root floor** of its sources' count, a comparison that needs no rate handed in.

## 8. Limits and owners

The Lean of this record is elementary: no cycle, cohomology, connection, circuit or L-function is stated in it. The approaches are
cited from the literature as their authors state them and were not re-derived. The four joins that yield a statement someone could
prove (the November method on the formal lift of a cycle; the same at rank two; a price on the relations of Karchmer and Wigderson;
Hodge in codimension two as the absence of any floor but the class's own) were not searched against the literature and are not
claimed as new.

- Lean: `HolonicsResearch/Hodge/InverseIsAWord`, `HolonicsResearch/Geometry/RingMoves`; with §9,
  `HolonicsResearch/EllipticCurve/ConicPlaces` and `HolonicsResearch/Geometry/RingFold`.
- Atlas: `hodge.three-engines-analytic-to-algebraic`, `hodge.inverse-is-a-word-in-the-move`,
  `hodge.off-diagonal-part-keeps-a-floor`, `motion.chirp-shears-and-dilation-boosts-the-shift-clock-pair`,
  `key.lower-bound-is-a-learner`, `bsd.site-kind-is-the-conics-real-place`; with §9,
  `bsd.conic-kinds-of-two-rings-multiply-to-one`, `motion.ring-loops-equal-modes`, `motion.coprime-rings-share-one-mode`,
  `motion.turning-around-is-fourier-twice`.

## 9. Added the same night: a conic's places, loops against modes, and the sign

Two of the constructions §5 named were made, and a question of Brandon's on the sign was answered from them. All of it is
elementary and proved in Lean; the readings are marked.

**A conic's kind at each place** (`EllipticCurve/ConicPlaces`). Over the reals with a positive determinant, `siteKind` is a turn
exactly where `x² − a·x + q` has no zero and a boost exactly where it has two. On a ring of an odd prime `p` of sites the same
form's zeros number the Legendre symbol of `t² − 4d` plus one (`card_fixed_directions`): two, one or none. A conic
`a·x² + b·y² = 1` has a point on the ring of every odd prime dividing neither coefficient (`conic_point_at_good_prime`), so its
arithmetic stands at finitely many places. The kinds two odd prime rings read in each other and the sign the pair fixes at the
place two multiply to one (`kinds_of_two_rings_multiply_to_one`, quadratic reciprocity as a product): the first case of the law
over every place. Among the word's rings, 5 and 13 read in every other prime ring what it reads in them, and 7 and 11 read
opposite kinds in each other.

**Loops against modes** (`Geometry/RingFold`). An operator that commutes with a ring's shift carries each mode to a multiple of
itself, and for a primitive character the operator summed over the loops that close at once equals the sum of those multiples
(`loops_eq_modes`). For any set `S` of modes closed under addition, the multiples summed over `S` are the count of `S` times the
kernel summed over the sites every mode of `S` fixes (`sum_modes_of_subgroup`): folding a ring of `m·d` sites onto `m` keeps the
modes the short ring's windings fix. Two rings share exactly the modes of the ring of their common divisor (`shared_modes`), so
coprime rings share the mode that counts the whole and nothing else, and a chain of doublings repeats in each ring every mode of
the ring before it. This is the statement on modes that `lock.rings-close-at-lcm` makes on states.

**The sign.** The tree held that a sign is one section of a ring with no symmetric reading at an even modulus
(`radix.section-gauge`, `radix.register-presets`), that a difference is a sum's cycle with its hand reversed (the record of
October 25 on the newline closure, §11; `key.newline-closure-reflection`), and that the half-turn of a phase is the parametron's
two sheets (`phase.half-turn-receiver`). Added here:

- Turning around is Fourier applied twice, `(F F f)(j) = n·f(−j)` (`fourier_twice_turns_around`): two quarter turns of the
  shift-and-clock pair, which is the dilation by the unit `−1`. The opposite of a site is the rest of its cycle,
  `−x = (n − 1)·x` (`neg_eq_rest_of_cycle`), and on an even ring the half-way site reads `−1` in every primitive mode with no
  angle (`half_turn_reads_neg_one`).
- `−1` commutes with every transport of determinant one, and the squared trace over the determinant reads `G` and `−G` alike
  (`sqTrace_smul` of the record earlier this day). So no reading by ratio sees the sign. It is read where two paths meet.
- [interpretation] What the sign gives is cancellation. The determinant and the permanent hold the same terms: with the sign the
  sum is short, and without it it is the hardest count (Valiant 1979). Of the three lines of §4, interference is the sign's.
- [proved-standard, from the atlas] The half-turn landing on `−1` is why `π` is transcendental (`ratio.pi-period-of-exp`,
  Lindemann), and a number is normal in a base exactly where the phases of its shifts cancel (Weyl 1916;
  `radix.normal-shift-equidistribution`). Neither proves a named constant normal.
- [interpretation] Cancellation needs no continuum: each clause above holds in the integers of a ring that has a root of unity.
  A reading is continuous where it survives every fold.

**For the level.** Turning around is the dilation contact of §7 at the unit `−1`, so a difference needs no mechanism beside a
sum's. Her word's rings are odd, where every site but zero has an opposite distinct from itself.
