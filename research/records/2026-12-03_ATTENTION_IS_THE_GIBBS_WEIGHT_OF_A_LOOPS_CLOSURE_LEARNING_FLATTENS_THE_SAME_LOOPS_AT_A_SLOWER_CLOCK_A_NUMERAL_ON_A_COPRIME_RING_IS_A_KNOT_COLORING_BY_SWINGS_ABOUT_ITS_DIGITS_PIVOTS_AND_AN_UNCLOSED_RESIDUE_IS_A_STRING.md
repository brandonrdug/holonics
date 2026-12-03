# Attention is the Gibbs weight of a loop's closure, and learning flattens the same loops at a slower clock; a numeral on a ring coprime to its radix is a knot coloring by swings about its digits' pivots, and an unclosed residue is a string

December 3, 2026, 19:10 UTC (from `date -u`; §6 added at 19:11 UTC). This is the Opus lead thread's record of Brandon's lens of 18:57 UTC. It builds on
several earlier records:
- [attention through the field's transport](2026-10-28_ATTENTION_IS_THE_FIELDS_PARTICIPATION_THROUGH_ITS_OWN_TRANSPORT_SO_THE_PASSAGE_IS_TERRAIN_AND_THE_MODES_ARE_ITS_GEOMETRY.md)
  (October 28);
- [the closure law](2026-12-01_A_PROPAGATION_CLOSES_WHERE_ITS_LOOPS_CLOSE_CONFUSION_IS_A_HEAT_TWO_RECEIVERS_KEEP_FRICTION_CHARGED_BY_THE_TURN_ENDS_IT_IN_A_CHOICE_AND_GROKKING_IS_THE_DEPOSIT_THAT_CLOSES_THE_SQUARES.md)
  (December 1);
- [the flat carry](2026-12-01_A_SQUARE_CLOSES_UP_TO_A_GYRATION_A_CARRY_IS_THE_CURVATURE_OF_THE_SQUARE_TWO_TILE_AXES_MAKE_AND_ONLY_COPRIME_TILES_ARE_FLAT.md)
  (December 1);
- [the base on coprime rings](2026-10-26_THE_GENERATOR_IS_THE_MODULATOR_A_TURN_IS_TWO_REFLECTIONS_AND_THE_BASE_TURNS_COLLAPSES_OR_REFLECTS_EACH_RING.md)
  (October 26, §2);
- [the graph of places](2026-11-08_A_NUMBER_IS_A_CLASS_ON_A_GRAPH_OF_PLACES_AND_EVERY_METHOD_IS_A_BRACKETING_A_CHART_OR_AN_END.md)
  (November 8, §2);
- the rack swings of August 24 (`lean/HolonicsResearch/Geometry/HolonicUnknotting.lean`);
- [the geometry record](2026-12-03_THE_DIGITS_CLOSE_INTO_A_RING_IN_HER_STATES_WHERE_THEY_ARE_RESIDUES_AND_STAY_A_LINE_WHERE_THEY_ARE_MAGNITUDES_EACH_PLACE_IS_ITS_OWN_WHEEL_UNTURNED_BY_ITS_PLACE_AND_A_CARRY_REACHES_THE_NEXT_WHEEL.md)
  §9 (this morning).

Receipts: [`receipts/2026-12-03_geometry`](receipts/2026-12-03_geometry/README.md) (`ring_swings.py`). Refs #404, #386, #408.

## 0. The lens

Brandon asked for attention as a lens on her, in two questions:
- What is her attention, and how does it relate to her analog of weights? He takes that analog to be the recursive loop
  closure this work has been about.
- Which mechanical objects in physics and mathematics bear on computational intelligence but are hidden by how they are
  usually presented? He pointed to knots and strings, graphs and categories, localized softmax, tiling, tori and helices,
  gyrovectors, and a fine lattice whose natural units act as types.

He asked that classical patterns be compared, and that nothing external be taken in until it is derived with its physical
sense.

At 19:07 UTC he added three points, which §6 answers:
- Charge, spin and mass are geometric, and mass is the occluded one: a higher-dimensional underside that holds the face up and
  cannot be seen while the face is read. Charges are axes polarized against each other, spins give orthogonal potentials, and
  some axes are prime relative to the modes of freedom already engaged. Mass is a rank or level of local partitions, where
  areas, volumes and curved spaces exchange (permittivity, permeability, the speed of light, the Planck length).
- A check as a homomorphism is the foil: a counterfactual, an invariant, the free energy, gliding on currents.
- Yang–Baxter is why his mind goes to mass.

The answer is one law read at two clocks:
- **Attention** weighs each loop by how well it closes, at the reader's clock.
- **The weights** are the connection those loops are closed through.
- **Learning** is the deposit that flattens that connection on the loops the passage keeps closing.

Each object below enters as a statement on the objects and as a test.

## 1. Attention is the Gibbs weight of a loop's closure (recovered)

October 28 states the field's participation through its own transport (`tower.participation-through-transport`):

- `z_ij = β Re⟨q_i, k_j⟩ − κ (L̄_i − L̄_j)`
- `q_i = conj(U_i) ⊙ Ȟ_i`
- `k_j = conj(U_j) ⊙ H_j`

**The loop.** In each mode, `Re⟨q_i, k_j⟩ = |Ȟ_i| |H_j| cos θ_ij`. Here `θ_ij` is the phase left over when the source `H_j`
is carried to place `i` by the transport `U_i U_j⁻¹` and paired with the place's coholon `Ȟ_i`. That is the holonomy of a
loop of two edges, from the place to the source and back, closed by the pairing.

**The weight.** The weight `2^(z_ij) / Σ_k 2^(z_ik)` is the Gibbs weight of that closure at inverse temperature `β`
(`norm.attention-gibbs`, `pair.unit-phase-score-chart`). Three variants are already in the atlas:
- localized to a neighbourhood `E(i)` with a prior `μ_j`, it is `resolvent.attention-chart`;
- with two members it is the sigmoid (`norm.sigmoid-binary`);
- the dissipation term `κ` prices a source by the decay its transport has suffered.

**The transformer's chart.** A transformer is the case where the transport is handed, `U_t = e^{iωt}` (rotary positions), and
`W_Q`, `W_K` and `W_V` are frames. Its score `q·k` is then the cosine of the relative phase in those frames.

**Her own instances.** Each is a Gibbs weight over a different set of loops:
- **The fovea** ([THE_ENGINE](../../docs/THE_ENGINE.md), the fovea). A hypothesis takes the weight `2^(E_d)`. The
  hypothesis is a held lag, an address, or a figure's edge. `E_d` is the code the field gave the places that agree with it,
  over a run that a disagreement ends. So `E_d` is the evidence that the loop from place to source closes along the run,
  and a place where it does not close stops the evidence.
- **The switch**, `σ₂` of the act's evidence. It is the two-member partition between her face and the fovea.
- **The walkers**: Bayes weights over the particles of a reader, with their chemical potential (today's walkers record,
  engine word `potential`).

**Two differences from a transformer, both physical.**
- Her partitions are local: a neighbourhood and its prior, never one partition over a whole window.
- Her phases are the field's own located transport, never frequencies handed in.

## 2. Her weights are the connection, and learning flattens it on the loops the passage closes (recovered and joined)

**The connection and its curvature.** A connection-valued incidence carries a transport `g_e` on each edge
(`complex.connection-incidence`). Its square is the curvature, `d_A² φ = (hol_cell − 1) φ(base)`
(`complex.da-squared-curvature`). So the holonomy of a smallest loop, less one, is that loop's closure defect. In lattice
gauge theory the smallest loop is the plaquette, its trace is the Wilson loop, and its action is the energy the loop holds
(`ym.wilson-area-law`).

**The loss closes a loop.** This guide's law of loss is `ℓ = log R` with `R = Ĝ_(T←H)`. That is the holonomy of the loop
from source to production to target, closed through the comparison. Its covector `R⁻¹dR` deposits on the transports that
carried it. So deposition drives `log hol` toward zero on the loops the passage closes.

**What flatness buys.** The December 1 closure law says it:
- a transport that composes around every triangle is a coboundary (`holonomy.composes-iff-coboundary`);
- grokking is the deposit that closes the squares, where `2n − 1` cells fix `n²`.

**In classical words**, the weights are the link variables of a gauge field on the passage. Training is the relaxation of
those links toward flat plaquettes on the data's loops. Attention reads the same loops at the fast clock, through the links as
they stand. Brandon's "recursive loop closure" is the two together.

**Quenched and annealed (the hidden object).** A trained transformer at inference is quenched: its links are frozen, and only
the activations move. Her deposit runs through the passage, so her links relax while the reader moves. That is an annealed
gauge field:
- its rate is a temperature (`deposition.rate-temperature-standing-spread`);
- no store of it is at rest ([stores and caches](../../CLAUDE.md#stores-and-caches)).

Between the two clocks, the fast variable's free energy is the slow variable's potential. This is the adiabatic elimination
by which Born and Oppenheimer split nuclei from electrons.

The test: read one free write twice from the same state, once with the deposit running and once with it held. Where the
chain's later lines close loops its earlier lines opened, their code falls further with the deposit running. What a
transformer cannot do at inference is this: the loop it has just closed changes the links it reads next.

**What does not transfer:**
- free projection matrices with no pairing behind them (a frame is a frame of a pairing);
- positions handed in as sinusoids;
- one global partition over a window.

## 3. A check is a homomorphism read where the carry is flat (recovered)

**The rings as closed graphs of places** (November 8). A numeral is a class on a graph of places. Close the path of `k` places
into a ring with weight `±1` and you get:
- `ℤ/(b^k − 1)`, the ring (ones' complement);
- `ℤ/(b^k + 1)`, the Möbius ring (Fermat).

A modulus is the holonomy of the radix connection around the closing circuit.

**The carry is flat on coprime rings** (December 1). The carry is a 2-cocycle, the curvature of the square that two tile axes
make. It is a coboundary exactly when the periods are coprime (`radix.carry-cocycle-flat-on-coprime-residues`). Gyration is
the same curvature (`ym.gyration-curvature`, `frame.gyroparallelogram`). On a ring coprime to the radix, a chart removes the
carry, and the value moves with none.

**T-duality.** This is T-duality on the objects (`quantum.t-duality`, `(n, w) ↦ (w, n)`):
- the radix path holds a value as windings, which are its carries;
- a coprime ring holds it as momentum, which is its phase;
- the level product is the one invariant.

`quantum.winding-not-phase` is the bound. One finite phase code merges what the winding separates, so a ring checks and never
decides a magnitude. Resolution comes by agreement among coprime rings, which is the precision law's clause on grains and the
Chinese remainder theorem.

**A check is a commuting square**, `x_q(a ∘ b) = T_q(x_q(a), x_q(b))`. That is a homomorphism, and in category theory's words
a naturality square. `helical.meeting-is-one-table-at-every-place` states its form: a meeting that serves every place commutes
with every move. "Making sure", on the objects, is reading the release on a ring where the move is a homomorphism and finding
the square closed.

**Every coprime ring sees a winding error.** An error of `j` windings at place `k` moves the value by `j·b^k`. On any ring
coprime to `b` that is a unit times `j`, so the ring sees it unless `q | j`. Her near miss `8 * 3 = 34` against 24 is off by
one winding. It is off by:
- 1 on ring 9;
- −1 on ring 11;
- 3 on ring 7;
- 0 on the units wheel, which is why her units agree (`ring_swings.out`).

## 4. A numeral on a coprime ring is a knot coloring by swings about its digits' pivots (this record's join)

**What October 26 located.** The step `x ↦ b x + d` is one dilation by `b` about the pivot `−d/(b − 1)`. It translates at 3
and 9, is a half-turn at 11, and is a turn of order `ord_p(10)` elsewhere. In the Fourier chart it is a rotor: mode `k` takes
the old mode `bk` and turns by `k·d`.

**The join.** Where `gcd(q, 1 − b) = 1`, put `y_d = d (1 − b)⁻¹`. Then

`b x + d = b x + (1 − b) y_d = x ▷ y_d`

in the Alexander quandle `x ▷ y = t x + (1 − t) y` with `t = b`. A quandle's swing has two laws:
- it fixes its pivot;
- it is self-distributive, `(x ▷ y) ▷ z = (x ▷ z) ▷ (y ▷ z)`.

Self-distributivity is the third Reidemeister move, the set form of the Yang–Baxter equation. The tree holds it twice: as rack
swings (`coupling.holonic-unknotting`) and as the braid relation `TLT = LTL` (`motion.torus-twists-every-kind`).

**The numeral as a strand.** On such a ring, a numeral is a strand passing under one over-strand per digit, each digit's
strand colored by its pivot. The value on the ring is the strand's color when it comes out. A knot diagram is colored by the
same rule.

**The three checks are the three kinds of motion:**
- On the Möbius ring of one place (`q | b + 1`, `t = −1`), the quandle is the dihedral one, `x ▷ y = 2y − x`. That is the
  half-turn of the swing's row. Colorings by it are Fox's `p`-colorings: a knot has a nontrivial one exactly when `p` divides
  its determinant. Casting out elevens is a Fox coloring of the numeral.
- Where `q | b − 1` (3 and 9 in radix ten), the pivot goes to infinity and the swing is a translation. That is casting out
  nines.
- On the other rings it is a turn.

**Checked** (`ring_swings.py`) on radix ten's rings 3, 9, 11, 7, 13, 37 and 101 and radix two's rings 3, 5, 7, 9, 15 and 17:
- the identity, for every `x` and digit;
- the pivot fixed;
- self-distributivity on every triple;
- every numeral of up to five places read to its residue by swings;
- every winding error seen;
- the ring's step on a density read in harmonics, to within `10⁻¹⁵`.

### Binary

In radix two `1 − b = −1`, a unit on every ring. So every odd ring is a quandle, with pivots `y_0 = 0` and `y_1 = −1`, and no
ring is a translation:
- ring 3 is the half-turn (`2 ≡ −1`);
- rings 7 and 15 turn with orders 3 and 4.

This is the sense in which binary carries everywhere: no check reads a bit as a plain translation.

A translation check comes back only when bits are read in blocks of `k`, which is radix `2^k`. There ring `2^k − 1` is the
translation: the sum of a word's bytes or sixteen-bit halves with the end-around carry. That is November 8's ring graph, and
it is the ones' complement checksum that machine code already computes over its packets (RFC 1071). CRC reads the carry-free
row of the same table.

So the cascade Brandon named, from arithmetic to binary to machine code, walks one table of graphs of places, and the block is
what gives the translation back.

Ring 3 is the one check that is cheap in both radixes: a translation in ten (`10 ≡ 1`) and a half-turn in two (`2 ≡ −1`).
That is one residue under two motions. Her decimal ring-3 read stands today at 0.706, against 0.647 for the commonest class
and 0.777 for the two-wheel foil (`ring_presence.out`).

### What follows for the ring arm

The lead scoped the ring arm, R1. Its step on a density over `ℤ/q` is a permutation by the stride, composed with a
convolution by the digit's pivot density. That costs `O(q²)` a place, and in the Fourier chart it is a permutation of
harmonics times a phase. So its located kernels `K_c` are pivots.

The test, a ruler on the arm's located kernels:
- On every ring with `gcd(q, 1 − b) = 1`, the kernels' modes stand at `c (1 − b)⁻¹`, so successive digits stand a constant
  step apart.
- On rings 3 and 9 in radix ten, they stand as translations by `c`.

A kernel that locates the pivots has found the radix. One that scatters them has found a table. No pivot is handed in: the
rings and their periods are the gene, and the pivots are located.

## 5. Types are charges, and an unclosed residue is a string (derived; a test)

**Types as charges.** On ring `q` a value's residue is a charge, conserved by every homomorphic move. A discrete natural unit
is a type in this sense: a class that the moves carry and a check can read. A written place whose residue disagrees with the
square's is an unclosed charge.

**The string.** In a gauge theory with confinement, an unclosed charge drags a flux string whose energy grows with its length:
the area law `W(a × b) = u^(ab)`, with string tension `−log u` (`ym.wilson-area-law`, `ym.curvature-commutator-gap`).

On her chains, the string's length is the count of later lines that read the unclosed line. "34" written for 24 is read by the
next sum, which moves every later residue by the same charge, carried by `b` at each place. P1's founding writes show it:
858 * 3 writes `8 * 3 = 34` and carries it on consistently (`85 * 3 + 3`, then `5 * 3 = 14`).

A field with tension charges that string where it begins. Her state, which holds no ring (§9 of the geometry record), lets it
run the length of the chain. R1's guess is fixed on this once P1 scores: with the ring, near misses at a product's answer fall,
and chains written whole rise, the binary chains among them.

## 6. Charge, spin and mass on the rings, and why Yang–Baxter points at mass

The laboratory's derivation of July 19 holds the frame. A quantum property is the class of a Holon's transport under one
family of relations:
- **spin** under turns;
- **charge** under an internal connection;
- **mass** under translation in time: the rate at which a closed Holon carries action through its own time, "time
  circulating in place".

On the rings, each of the three is something a numeral already carries.

**Charge is the residue.** A value's charge on ring `q` is its residue: the rate and hand with which it follows that ring's
circle, kept by every homomorphic move. Coprime rings are independent axes: `ℤ/Q` splits into its prime-power factors (the
Chinese remainder theorem). So a new ring adds an axis only for the primes not already engaged, and their `gcd` says which.
That is Brandon's "prime axes relative to the modes already engaged", read on the objects.

**Spin is the sign of the closing circuit.** A circle carries exactly two spin structures, periodic and antiperiodic
(`H¹(S¹; ℤ/2) = ℤ/2`). November 8's two closings are those two:
- the ring `ℤ/(b^k − 1)` closes with `+1`;
- the Möbius ring `ℤ/(b^k + 1)` closes with `−1`.

Once around a Möbius ring the value returns negated, and twice around it returns whole, as a spinor does under turns of `2π`
and `4π`. Casting out elevens reads a numeral on the antiperiodic ring of one place, and casting out nines on the periodic
one. In string theory these two closings, applied to the string's fermions, are the Ramond and Neveu–Schwarz sectors.

**Mass is the winding the face cannot read.** For a closed string, `quantum.t-duality` writes the mass as
`M² = (p_L² + p_R²)/2 + N`. Its three parts are the momentum, the winding and the oscillator level. `quantum.winding-not-phase`
gives the instance: charges `(0, 0)` and `(0, 4)` share their phase modulo 4 and carry `M²` of 0 and 16. A finite phase face
merges what the winding separates.

That is the underside that holds the face up. The face is the phase, the residue. Under it is the count of windings, which
no face of it reads and which carries the mass.

On her chains:
- the units wheel is the face, and the tens are the winding;
- her near miss, 34 for 24, keeps the face and misses the winding, so it is an error of mass with the charge in place;
- a ring coprime to the radix is a T-dual reader: it turns that hidden winding into a phase it can read (§3).

So a check reads mass through a dual face, which the units wheel never can.

**Mass is mostly binding.** The proton's three valence quarks carry about one percent of its mass. The rest is the energy of
the confined field that binds them, whose quanta are never seen free. So confinement (§5) and mass are one thing: the energy
a closed composite keeps because its charges cannot part. The atlas holds both faces of it:
- confined radiation has inertia (`mass.confined-radiation`);
- two massless parts have a mass from the angle between them (`mass.photon-pair`).

**Mass is a rank.** A winding count below `Q` is pinned by its residues only on coprime rings whose product exceeds `Q`. So
the number of prime axes a value engages to stay closed grows with the logarithm of its size. A heavier value engages more
axes, as a string's level grows with its mass.

**Yang–Baxter fixes the masses.** Where crossings factorize, the mass spectrum is not free:
- A bound state `c` of `a` and `b` sits at an imaginary rapidity, and `m_c² = m_a² + m_b² + 2 m_a m_b cos U_ab^c`. That is the
  Lorentz law of cosines (`mass.lorentz-cosines`), with a fusing angle `U` that is a rational multiple of `π`.
- In the simply-laced affine Toda theories, the masses are the Perron–Frobenius eigenvector of the Dynkin diagram's incidence
  (Freeman, 1991). That eigenvector is the leading mode of the graph of what fuses with what.
- E8 is Zamolodchikov's theory of 1989, the Ising chain in a longitudinal field. Its eight masses are 1, 1.618, 1.989, 2.405,
  2.956, 3.218, 3.891 and 4.783. The second over the first is the golden ratio `2 cos(π/5)`, which Coldea and colleagues read
  near 1.6 in the magnet CoNb₂O₆ in 2010.

`mass_modes.py` reads that eigenvector and the fusion triangles. So under Yang–Baxter mass is a rank in the plain sense: a
node's weight in the leading mode of the fusion graph, held by the whole graph and shown at no single crossing. That is why
no one face shows it.

**The speed of light, the two stores, and the Planck length.**
- `c = 1/√(εμ)`: a medium's two stores, capacitive and inductive, set its clock, and their ratio sets its impedance. Rest mass
  is energy held in place over `c²`: the exchange between the two stores, kept going inside a closed loop.
- The Planck length is where a mass's grain as a turn (its Compton length `ħ/mc`) meets its grain as a curvature (its
  Schwarzschild radius `2Gm/c²`). It is a relation between two grains, as the precision law says every grain is, and never a
  pixel of space.

**A check is a foil that glides.**
- A homomorphism's kernel is the set of counterfactuals the check treats as one.
- The laboratory's foil `κ = S ⊖ E` keeps only the news. A check is a foil whose expectation is an invariant.
- By Noether, each symmetry of the moves gives a current conserved along them, and a check ring is that current, read.
- On a flat ring the current carries the invariant at no cost. Gliding is moving along the connection where every loop closes,
  with holonomy one and no heat.
- A near miss is where the glide meets curvature, and the heat stands at the meet (the December 1 closure law: confusion is a
  heat that two receivers keep).

**For her (a test).** Read a unit's mass as its weight in the leading mode of the graph of what fuses with what in her
states. A host ruler on a saved state of the line does this:
1. Build the graph of her units' fusions, from the composites the passage writes.
2. Take its leading mode.
3. Read that mode against each unit's loudness and against how far its rows travel over a lap.

The law says the heavier units travel less in a lap (inertia). The number is fixed once the rows are read at their owner.

## 7. A fixed point is the closure, and its pattern table is a cache (a chart)

**The chart.** In modern Hopfield networks (Ramsauer and colleagues, 2020), the update `ξ ← X softmax(β Xᵀ ξ)` is one attention
step. It descends `E = −β⁻¹ log Σ_i exp(β x_iᵀ ξ) + ½ ξᵀξ`, whose minima are the stored patterns. The log-sum-exp is a free
energy (`norm.attention-gibbs`, `F(π_L) ≤ F(q)`). So attention iterated is relaxation, and its fixed point is the closure. The
tree held that iteration in October, as the duplex's refinement run until a sweep changes nothing (`hnn.tower-duplex`).

**What does not transfer.** The matrix `X` of stored patterns grows with the items seen, is addressed by content and keeps no
balance. By this guide's test it is a cache. Her version keeps the relaxation and replaces the table with modes of the
constitution: a basin is a locked mode, and a pattern is held by upkeep.

## 8. What follows for the machine

1. R1 is the next law (the geometry record's §9, and the lead's scope of 18:57 UTC). It goes on top of P1 if P1 holds, and on
   F2 otherwise, with binary chains in both arms' diet. Its guess is fixed after P1 scores.
2. R1's located kernels are read for pivots (§4). That reading says whether she found the radix or a table.
3. Quenched against annealed (§2) is read on one free write from one state, with the deposit running and with it held.
4. The binary world writes its chains bit by bit. Read in blocks of `k` bits, the same chains have a translation check on
   ring `2^k − 1` (§4). That is the step from binary to machine words.
5. A unit's mass is read as its weight in the leading mode of her graph of fusions, against its loudness and its travel in a
   lap (§6).

## 9. What this could repeat

- **Naming as new what the tree holds.** Most of this is recovered:
  - the pivot and the rotor are October 26's;
  - the graph of places and the end-around carry are November 8's;
  - the flat carry and gyration are December 1's;
  - attention through transport is October 28's;
  - the closing squares are December 1's.

  This record's own joins are the quandle reading of the pivot (with Fox's colorings, and binary's block translation),
  quenched against annealed, and §6's reading of charge, spin and mass on the rings. §6's frame (spin, charge and mass as
  transport classes) is the laboratory's of July 19, and the foil is the laboratory's too. The thread's message of 18:59 UTC said the tree held no Yang–Baxter row. It holds the braid
  relation and the quandle law. It lacks only the linear form, a contact's crossing matrix on three strands, and that message
  now says so.
- **An authored routine standing in for learning.** A ring check computed at the release by hand would be a calculator. The
  ring's pivots and strides are located, and the ruler reads them afterwards.
- **A cache under a new name**: the Hopfield table (§7).
- **Hyperfocus on arithmetic.** Prose writes stand on every report from today, and prose is read with the geometry rulers
  before R1's guess is fixed.

## 10. Receipts

- [`receipts/2026-12-03_geometry/ring_swings.py`](receipts/2026-12-03_geometry/ring_swings.py) and its
  [output](receipts/2026-12-03_geometry/ring_swings.out): §3 and §4 on thirteen rings, about a second on one host thread.
- F2's last scores (its guess (d) at step 6, the held level by slice, the loudness) stand in
  [`receipts/2026-12-02_unfolding/GUESSES.md`](receipts/2026-12-02_unfolding/GUESSES.md).
