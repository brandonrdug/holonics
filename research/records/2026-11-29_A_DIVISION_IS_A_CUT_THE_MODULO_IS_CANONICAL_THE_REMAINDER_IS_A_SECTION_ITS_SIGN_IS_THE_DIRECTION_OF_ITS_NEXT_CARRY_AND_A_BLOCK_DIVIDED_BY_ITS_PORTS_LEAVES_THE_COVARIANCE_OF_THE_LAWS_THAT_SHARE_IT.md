# A division is a cut: the modulo is canonical, the remainder is a section, its sign is the direction of its next carry, and a block divided by its ports leaves the covariance of the laws that share it

Date: 2026-11-29. Refs #404, #405, #410, #1088. Grade: §2 and the identities of §3 and §5 `formal-checked`
(`Foundation/DivisionCut`, beside `Foundation/SectionGauge`); the reading of §3 as one law `interpretation`, 0.8; §5 to §7 carry their
own weights and two scored misses; §10 a third; §8 to §10 (the second pass of that evening: the disciplines as charts, a reader's own clock, and
the carry circle as a division of one unit along its chain, `HNN/CarryRenewal`) carry theirs.

Computational object: the helical pair interaction. Touches the helix (a class and its representative), faces and placement (which
representative a face reads; a block's ports), and the tower thread (a prime's tower against coprime rings); the pair, the cell
holonomy and the tube stay attached.

## 1. The occasion

Brandon's direction of 22:09 UTC (paraphrased): vectors, matrices and tensors have no standard division, and that absence is the
subject. The choice an intelligence makes is where it cuts and how it divides classes and units and normalizes the units. Numbers are
counts and counts of counts. Remainders are parametric and have directions. Number theory and primes address without metadata. Shear
and sheaf, in fluids and in knots, belong to the same thing. The mechanics are to be fixed in the theory firmly enough that the
engine is navigated from it, and a committed law that is wrong for an hour costs less than a run that decides nothing.

The lead had found three cuts in the engine that drop a remainder's sign (the deposit's step, the chain budget's remainder
`E = v − R Cᵀ/S`, the face's total) and asked for the law of the second.

## 2. What the tree held, and what it lacked

Recovered before anything was derived (atlas, Lean, records, the engine's source):

| Subject | Owner |
|---|---|
| Sections of `ℤ → ℤ/m` are one free orbit; a change of section moves a multiple of `m` between remainder and quotient and changes the carry by a coboundary; no section is additive; a sign is read whole only at an odd modulus; truncation toward zero is no section | Lean `Foundation/SectionGauge`; atlas `radix.section-gauge` |
| The carry is a 2-cocycle and no integer coboundary; the Bockstein of the phase | Lean `Compression/FacesOnCycles`, `Geometry/PhaseCarry`; atlas `face.carry-bockstein`, `winding.carry-cocycle` |
| A quotient commutes with a sum, a section does not | atlas `radix.release-quotient-or-section`; the record of November 15 |
| A lattice's cokernel with no section chosen; Smith's form | Lean `Foundation/LatticeTransport`, `Landmarks/SmithCokernel`; atlas `linalg.lattice-cokernel`, `linalg.smith-normal-form` |
| A rate splits into turn and boost under a metric; a matrix of `SL(2)` is turn · boost · shear | Lean `Geometry/Motion` (`turn_boost_unique`, `iwasawa`); atlas `motion.iwasawa-sl2` |
| The continued fraction's matrices; Euclid's walk and its cost | Lean `Geometry/Farey`; atlas `lock.run-word-address`, `lock.euclid-walk-cost` |
| Softmax forgets one common shift and keeps every pairwise ratio | atlas `norm.shift-fibre`, `norm.ratio-family` |
| Gluing is unique, plural or obstructed; the contact material is a sheaf Laplacian | Lean `Foundation` (tower gluing), `Holon/SheafLaplacian`; atlas `tower.gluing`, `contact.sheaf-cohomology-index` |
| A grain is a relation between grains; a unit is a loop that nearly closes and its comma is its remainder | the records of November 21 and 23; atlas `radix.grain-is-a-relation`, `ratio.comma-never-closes` |
| Two coprime rings a depth address the unit store | the record of November 28; `crates/engine/src/field/units.rs` |

Lacking: one statement that these are a single law; any division of a vector, a matrix or a tensor (the Euclidean chart was scalar);
that a cut with no carry splits the whole; Euclid's step as a shear; the prime tower against coprime rings beyond `ℤ/4`; and anything
on a block divided by its ports. `SectionGauge`'s own limits say "no lattice or matrix modulus".

## 3. The law

**A division is an exact sequence with a chosen section**, `0 → D → M → M/D → 0`, `s : M/D → M`.

1. **The modulo `M/D` is canonical.** It is the receiver's: what a reader that cannot see `D` keeps. It is a homomorphism, so it
   commutes with every sum in every order (the precision law's quotient).
2. **The remainder is the cut `s`**, one representative of every class, and `x = s(x mod D) + (x − s(x mod D))` with the second term in
   `D` (`rem_add_quo`, `quo_mem_ker`). The cut is a choice. Two cuts differ by a `D`-valued function `δ` on the classes, and every
   such shift of a cut is a cut (`cut_sub_mem_ker`, `isCut_shift`): a remainder is parametric in the cut. Over the integers the
   interval cuts `[a, a + m)` are the family, `a` the parameter; floor is `a = 0` and balanced is `a = −m/2`. Under the balanced cut
   the remainder's sign names the neighbour in `D` it leans to, which is the direction of its next carry. A cut that commutes with
   negation exists exactly at an odd modulus (`SectionGauge.exists_odd_section_iff`): at an even one the half has no sign under any
   cut, and the tie rules of rounding are choices at that one class.
3. **The carry `c(a, b) = s(a) + s(b) − s(a + b)` is what a cut owes.** It lies in `D`, is symmetric and is a 2-cocycle
   (`carry_mem_ker`, `carry_comm`, `carry_cocycle`); the remainder of a sum is the sum of the remainders less the carry (`rem_add`);
   a change of cut changes it by the coboundary `δ(a) + δ(b) − δ(a + b)` (`carry_shift`). Its class is what no cut removes.
4. **A cut with no carry splits the whole.** The carry vanishes exactly when the cut is additive, and then `M ≃ D × M/D`
   (`carry_eq_zero_iff_additive`, `splitOfAdditiveCut`): divisor and modulo stand side by side and nothing passes between them.

Counts of counts: the quotient part is a count in the divisor's unit, the divisor is itself a count, and Smith's form
(`linalg.smith-normal-form`) says every modulo of a lattice is a chain of circles `ℤ/d₁ × ℤ/d₂ × …`, `d₁ | d₂ | …`: counts whose units
are counts. The Euclid walk is the same statement on a pair: each division makes the remainder the next unit.

### 3.1 The charts of the one law

- **Primes and coprime rings.** Inside one prime's tower the carry cannot be cut away: for `p > 1` no additive relabelling makes the
  circle of `p²` residues into two circles of `p` (`prime_tower_does_not_split`; `Geometry/PhaseCarry` held `p = 2`). Across coprime
  rings it is zero: `ℤ/mn ≅ ℤ/m × ℤ/n` as rings (`coprime_rings_split`, Mathlib's Chinese remainder theorem). A positional value
  `d₀ + b d₁` vanishes exactly on the multiples of `(b, −1)` (`value_kernel_is_carry`): the kernel of a positional value is its carry
  relation, so a positional word needs a place for every digit (an exponent, a width, a point) and a chain that ripples through the
  places. Residues on coprime rings need neither: the ring is the place, and nothing ripples. That is the address without metadata,
  and it is why the unit store's two coprime rings a depth (November 28) read a unit with no table beside them.
- **Vectors.** Over a field the sequence splits, so a vector's division has no carry: under a pairing `B` with `B(b, b) ≠ 0`,
  `x = (B(b, x)/B(b, b)) b + r`, `B(b, r) = 0`, quotient and remainder both linear and the only such pair (`vrem_orthogonal`,
  `vrem_add`, `vrem_smul`, `vdiv_unique`). The freedom left is the pairing, and the remainders under two pairings differ by a multiple
  of the divisor (`vrem_change_of_pairing`): the gauge of a vector's division is a shear along the divisor, and a metric fixes it.
  The remainder of a vector has a direction in the full sense: it is the rejection, and in the plane its sign is the hand of the pair.
- **Lattices** have both: the linear part's shear and the integers' carry. A lattice's cut is a fundamental cell, parametric in a
  basis (up to unimodular moves, which are shears and swaps) and in a metric (the nearest-point cell is the balanced cut). Stated, not
  formalized here: rounding in the Gram–Schmidt frame (Babai) is a chain of scalar divisions whose carries are the off-diagonal
  entries of the triangular factor, and the Hermite form's diagonal is a mixed radix.
- **Matrices.** turn · boost · shear (`Motion.iwasawa`): the turn costs nothing, the boost is the units each axis is counted in, and
  the shear is the carries between coordinates. **Euclid's step is the shear by the quotient**: `[[1, −q], [0, 1]]` with
  `q = ⌊a/b⌋` carries `(a, b)` to `(a mod b, b)`, has determinant one, composes by adding amounts, and keeps the pair's common
  divisors (`euclid_step_is_shear`, `shear_det`, `shear_mul`, `common_divisors_kept`). Nothing of the pair is lost; its unit is
  re-based. A matrix that is not square or not invertible divides with both ends open (atlas `compression.exact-sequence`): the
  quotient is plural by the kernel and the remainder lives in the cokernel.
- **Tensors divide port by port**, each port in its own unit. §5 is this chart.
- **Normalization is the same sequence read from the other end.** Dividing by a group that acts (a common scale, a common shift)
  keeps the class (a direction, a family of ratios) and drops the group element (the scale, the total). Integer division usually
  drops the remainder and keeps the quotient; a normalization drops the quotient and keeps the remainder. Division by the sum, by the
  root of the power and by the peak are three cuts of one modulo.
- **A sheaf is what division becomes when every locale cuts for itself.** Each locale holds its own cut; on an overlap two cuts differ
  by an element of `D`, the transition; round a loop of overlaps the transitions sum to an element of `D` that no re-cutting of the
  locales removes: the comma of a loop of units, the winding of a phase, the linking number of two strands. The carry is the same
  class read along a sum instead of round a loop (the Bockstein, `face.carry-bockstein`).
- **Shear.** A change of cut is a shear (vectors, above); a division is a shear (Euclid, above); and the carry of an odometer is the
  shear of the torus, one lap of the fast circle advancing the slow one by one (the twist `TLT = LTL`, `motion.torus-twists-every-kind`).
  In a fluid the velocity gradient splits into turn and boost under the metric (`Motion.turn_boost_unique`,
  `phase.velocity-gradient-okubo-weiss`), and a simple shear is the two in balance, the parabolic case: it neither closes nor
  separates, it slides, and it carries a difference along the flow into ever finer differences across it until the grain's release
  drops them. That is the chart of diffusion this law gives (0.6): a shear moves information down the places and the cut at the
  grain is where it leaves. In a closed ribbon the linking number is the whole count and twist and writhe are the two remainders
  that trade under a change of cut (`winding.writhe-not-invariant`).

What does not transfer: no discipline's apparatus enters the machine. The law says what every cut in the engine owes: its modulo,
its section, and where its remainder goes.

## 4. The engine's cuts, read by the law

Read from the source at `96256a1f` (`crates/engine/src`). A remainder is lawfully dropped only into its receiver's kernel; inside an
ordered chain it is carried (the precision law).

| Cut | Section | Its remainder |
|---|---|---|
| `ratio::release`, `ratio::div_nearest` | nearest, half away from zero (balanced, symmetric) | dropped |
| `deposit::deposit_over`, `((m ≪ grain) ≫ rate) / root` | a floor shift, then a truncation toward zero: two different cuts in one expression, and truncation is no section | dropped, or carried sixteen bits under the grain where the state carries `remainder` (`learner::deposit_pass`; a floor remainder in `[0, 2^16)`) |
| `deposit::toward_carried` (the two moments) | nearest | carried, signed, inside half a grain |
| `deposit::stepped`, the lattice's `settle` | nearest | carried as a signed rest where the lattice is on |
| `ratio::ratio_to_power` (the lane chart) | division by the root of the block's power | the scale is kept beside the direction: both ends of the sequence |
| `face::tempered`, `unit_face::face_masses` | the peak subtracted, then the total | the total is used and not kept |
| `units` (cells on two coprime rings) | wrapping sums: a quotient | nothing dropped; units recovered by the peel |
| `units::rise_anchors` (the level's cut) | a pair `(Σ, N)` compared by cross-multiplication | never divided |
| `navigator::turn_phasor` | the residue of the pace | the whole winding stays in `tau` |

Three consequences, committed:

1. **The step's remainder is carried on every state of a line** (0.9). Without it the truncation is a dead zone one grain wide in
   which a step is released to nothing section after section (half of the face-grain steps on November 21, G-W4), and a section
   inside the sections' chain has nowhere else to put it.
2. **A cut whose remainder feeds a direction is balanced; one that feeds an address is a floor** (0.8). The floor's remainder in
   `[0, 2^16)` reconstructs the sum either way; the balanced one's sign is the direction of the next carry and its mean is zero.
3. **The face's total is the quotient of its division by the shift, and is kept** (0.7): the lead's cure, the count's weight carried
   in the slow count's unit, is this.

## 5. A block divided by its ports, and the deposit's divisor

**The port cut.** A block `v` of a constitution has a row port and a column port, which read `R_i = Σ_j v_ij` and `C_j = Σ_i v_ij`,
with `S = Σ v`. Its quotient by its ports is `R_i C_j / S` and its remainder `E = v − R Cᵀ/S` sums to zero along every row and every
column (`circulation_rowSum`, `circulation_colSum`): the ports cannot see it. A block that is one product has none
(`circulation_of_product`).

**The remainder is the covariance of the laws that share the block.** Write the block as the laws that share it,
`v = Σ_k S_k r_k c_kᵀ`, each law a weight and a row and a column profile of unit sum. Then

```text
E_ij = Σ_k S_k (r_k(i) − r̄(i)) (c_k(j) − c̄(j)),   r̄ = R/S,  c̄ = C/S              (circulation_mixture)
two laws:  E_ij = (S_a S_b / (S_a + S_b)) (r_a(i) − r_b(i)) (c_a(j) − c_b(j))        (two_laws_carry)
```

The port product does not add over laws, and `E` is the carry of that cut. For two laws it is their reduced weight times the product
of their profile differences, positive exactly where the row and the column differ in the same direction
(`two_laws_carry_pos_iff`): inside a law, and negative at a crossing of two.

**First answer, and its score.** Sent to the lead about 22:20 UTC, before any read: the divisor is the join of the two units,
`max(v, R C/S) = R C/S + E⁺` (`join_eq_port_add_excess`), the law's own unit inside a law and the chains' at a crossing, on the claim
that per-entry division writes cross-talk at the full rate there (0.65). The lead built it (e5si) and read it on W142b's state at
2,000 sections within ten minutes, no lap: over the whole material the gain kept 957‰ and the travel 913‰, 27.1% of entries
crossings; on the fine field's large maps 956 to 970‰ and 926 to 972‰; on the level face's two weight maps 914 to 918‰ and 810 to
818‰. **A miss.** A rate cut of 4.3% gives the same pair. Three faults in the claim and its read, each named:

- `E` is a statement about second moments. A step's direction is the first moment's, and the crossings step as coherently as the
  rest.
- The gain was read as `Σ m · step`, and `m` contains the section's own covector, so noise counts as gain.
- The bar set ("travel falls twice as far as gain") is what any rate cut gives: gain by `f`, travel by `f²`. The invariant is the
  held gain over the root of the travel, `Σ g(next section) · step / √(Σ step²)`, which a rate cut leaves fixed.

Beside it the two pooled arms had read flat on her forward code after 200 sections (control 1.1537, 1.1541 and 1.1530 nats a place),
which was derivable: their first-order gain stood at 999‰ and within 5% of the control's. A divisor of this family moves heat and not
drift, and a read of the mean cannot see it in 200 sections.

**The different quotient (0.7).** Divide the second moment by the first. The deposit's first moment moves by `α = 2^(−3)` of its
distance each section and the second by `2^(−8)`. A leaky mean holds `α/(2 − α)` of its input's variance
(`leaky_mean_noise_fixed`), a fifteenth at `α = 1/8` (`leaky_mean_noise_eighth`), so with a mean covector `μ` and a noise `s²` an
entry's moments stand at `m² = μ² + s²/15` and `v = μ² + s²`, and

```text
E′ = 15 m² − v = 14 μ²                                                              (signed_remainder_reads_mean)
```

in integers, with no division. Positive: a law reaches the entry beyond its noise. At or below zero: the entry stands at its noise
floor, and its step is a walk. The gain that follows is the positive part's, `K = (15 m² − v)⁺ / (14 m²)`, clipped at one, on the
step as it stands: `K · m / (⌊√v⌋ + 1)`. It is the shrinkage of a mean toward nothing by its own noise (James and Stein 1961; the
positive part, Baranchik 1964), and the factor the variance-adapted steps of Balles and Hennig (2018) arrive at. It is the cooling
law the rate lacked: read from the store's own two moments, with no temperature handed in, and its one constant is the first
moment's own window.

**Why the chain is the pool.** For an entry that is pure noise, `15 m²/v` is a chi-square of one degree: 31.7% of such entries stand
above their floor, and the entry's own gain removes 62% of their travel. Pooled over a row of 64, `(15 Σ m² − Σ v)⁺ / (14 Σ m²)`,
the gain removes about 98%. A host ruler that runs the two moments as the engine moves them reads 0.0675 for `m²/v`, 0.325, 0.627
and 0.989, and returns a planted mean (`15 m² − v` at 3.501 against `14 μ²` = 3.500;
[`noise_floor_sim.txt`](receipts/2026-11-29_division_cut/noise_floor_sim.txt)). The chain is the count that makes the decision sharp,
which is where the limb lens's budget belongs: the budget of a chain is its gain, and the port quotient of the second moment was the
wrong place for it.

**The read before any lap** (sent about 22:36 UTC, before any read): on W142b's state at 2,000 sections, entries with `v > 0`:
(1) the share with `15 m² > v` by part, against 31.7% for a part with no law beyond noise at this rate; (2) held gain over root
travel, plain against gated, with the entry's gain and the row's. Guess: the gate raises it by 10% or more (0.6); under 3% the law is
wrong and no lap is spent. A lap would show it first at lap end against lap mean, the standing spread's cost.

**The read, and its score** (the lead, relayed 22:50 UTC; `tools/gate_reading.py`, the next covector recovered from two states a
section apart as `g = m_a + 8(m_b − m_a)`). The share of entries with `15 m² > v`: whole material 33.7%, the face's weight maps 26.7%,
the fine field's large maps 37 to 39%, the opening and readout maps 42 to 50%. Held gain over root travel, gated over plain: whole
material 0.969 with the entry's gain and 0.784 with the row's; the fine field's large maps 0.82 to 0.90 and 0.64 to 0.73; the face's
maps 0.94 to 0.95 and 0.93 to 0.95. No map rises. **A decisive miss**, by the bar fixed before the read, and no lap was spent. The
lead's reading: the entries stand near their noise floor and the held gain is carried by them together, dense and weak.

**What the two misses say.** With a step `a · g` on a bowl of curvature `h` and a covector's noise `s²`, a store's standing state has
`var(w) = a s²/(2h)`, so the mean covector there has `μ²/s² = a h/2` at every entry: far under one. Entries at their noise floor are
the signature of a store standing at its temperature
(`deposition.rate-temperature-standing-spread`), and the gain they hold together is that walk's restoring pull, spent on the
travel's curvature. A gate by entry or by row removes pull with noise, the row's more, which is the order the read returned. A
slower first moment does not cool either: its travel a section falls, and its steps then stand correlated over `1/α` sections, so
the spread over many sections is the same. The level a mean reads is then traded by the rate alone (the reading of November 4), and
a rate sharpens last places and binds nothing. The read that confirms this at no lap: the fall the steps promise at first order,
`Σ g · step` over a lap in nats a place, against the lap's fall at its means. Guess, fixed about 23:00 UTC: promised over 20 times
realized (0.8). The divisor's family is closed here; what composes is §10's.

## 6. The level's face: one normalization over two classes

The lead's read of G-Z92 (a miss on both clauses): on the 16 long rows the held code moved 6.658 to 6.597 bits a unit; near units
5.438 to 4.928, new units 8.510 to 9.168, far units 7.089 to 7.011.

By class, the held bits are new 30,630 (49%), near 26,246 (42%) and far 5,132 (8%), and the count is a transfer: −2,716 bits at near,
+2,198 at new, −57 at far. A far unit's boost of about 3.3 bits is cancelled by the partition, because every met unit is boosted at
once and the near ones more: a far unit's code is its share inside the met class, and inside that class the count ranks by recency,
against it.

Two faults of division, each with its build:

1. **One normalization serves two classes** (0.55). The count's scale sets the split between met and new units and the ranking
   inside the met class at once, and the deposit overshoots the split: new units' mass fell by `2^(−0.658)`, so the met class stands
   near 0.775 where it is 0.645 of the held units, an overpayment of 0.063 bits a held unit. The split takes a lane of its own, as
   the escape has, and the count acts inside the met class alone. Guess: about −0.12 bits a held unit against the control, where the
   count bought −0.061.
2. **The count and the bank are the two ports of one table** (0.6). The count is the row sum of the passage's table of contexts by
   units and the bank its column sum. What tells which far unit returns is the table's remainder, §5's `E`, and no store holds it. It
   is held by a store charged at the pair (the read before the unit, times the unit's residues) with a fade, and read by the present
   read through the face's own lanes: a fast displacement of the face's two weight maps. Its bound is the far class's share: 8% of
   the held bits, at most 0.16 bits a held unit. The first build comes first.

The premise to read before either: new units' code against their unigram code. Within half a bit, the level's read tells the face
nothing of which new unit comes, and the term that matters is the level reading its own last unit's word.

## 7. A world added to a line

The sentence world cost her forward code +0.0371 ±0.0028 nats a place after 200 sections (marks +0.105, digits +0.040, inside
letters +0.039, first letters +0.026, spaces +0.012), read by the lead as the deposit pulling the entries the two worlds share. That
reading is §5's identity: the interference of two laws on a shared block is their reduced weight times the product of their profile
differences. Three consequences:

- A world added to a line differs from the line's law by the one law it adds. Sentences drawn from her own vocabulary by frequency,
  the lead's repair, take the profile differences to nothing at the letters.
- The world is addressed: its records alone in their region with their own opening, so the two laws share no context.
- Per-entry division hands a shared entry's step to the louder law, and a new world is the louder until it is learned. The cost at
  200 sections is a transient, read against the new world's own code as it falls and never as a level.

The lead's second read (relayed 22:51 UTC): with only the sentences' answer places compared, 200 sections, her prose cost
+0.0128 ±0.0021 nats a place, a third of the first. Two thirds of the cost was the compared toy places and a third the answers'
covector returning through the toy's states into entries her prose shares, which the second consequence removes. The terrain panel
read 54 and 53 lines whole under a scatter of 56 to 69: the place named above stands, and the transient is not shown either way.
The lead's verdict: not for the line, since a record's cost sits under the end state's spread (about 0.003).

## 8. The disciplines as charts of the one sequence

Brandon's second list of that evening named some twenty disciplines and asked where each stands. Each is the study of one kind of
carry. The table gives the object and the operation; a row with a Lean name is checked, the rest are the disciplines' own theorems
restated on the sequence `0 → D → M → M/D → 0` with its cut.

| Lens | What it is in the law | Owner |
|---|---|---|
| Microstates | A macrostate is a point of the quotient, its microstates the fibre, entropy the log of the fibre's count. Counts divide along the sequence; a change of bins moves every entropy by one common term. Mutual information `H(A) + H(B) − H(AB)` has the carry's form and vanishes where the whole splits as a product. | `count_divides` |
| Gibbs' `N!` | Counting orbits of a quotient by a permutation group. Division by `N!` holds where the action is free (no two particles in a bin); the orbits with a stabilizer are the difference between Boltzmann's count and Bose's and Fermi's, which count occupation numbers of bins. | atlas `thermal.ising-lee-yang` beside |
| String theory | A string's state counts are partition counts, `∏ (1 − xᵏ)⁻¹` a direction. T-duality exchanges the quotient (windings round a circle) with the dual of the remainder (momentum): the dual of the sequence is the sequence reversed. What does not transfer: the dimensions and the particle content. | `quantum.t-duality`, `fractal.string-counts` |
| Modular invariance | A count that belongs to the lattice and never to the basis that cut it. The group is generated by the shear and the swap, and Euclid's algorithm is a word in them. A fundamental domain is a cut of the upper half plane, and its edge identifications are the carry. | `euclid_step_is_shear`, `shear_mul` |
| Torus, Fibonacci | Euclid's step with every quotient one. It is his slowest case (Lamé), so the golden rotation fills a circle most evenly (three gaps, bounded ratio). | `fibonacci_matrix_pow`; `rotation.three-distance`, `winding.fibonacci-lattice` |
| Fermat | At a prime every nonzero residue divides, and every residue returns with a period dividing `p − 1`. | `prime_residue_returns` |
| Poincaré recurrence | A bijection of finitely many bins is a permutation, so every state returns. Kac: a bin's mean return time is the reciprocal of its measure, so the log of the return time is the bin's code length. | `bins_recur` |
| Liouville | Cuts of determinant one. The shear and the turn keep volume; an integer matrix's determinant is its count of remainders (Smith's form). Entropy rises for a coarse reader only: the flow shears the bins and keeps their count. | `shear_det` |
| Fourier, Mellin | The characters of the additive cut and of the multiplicative cut, one transform under the logarithm. Poisson's sum is the sequence read in the dual: sampling on one side is folding modulo on the other. The Euler product is the split across primes, each factor one prime's tower. | `coprime_rings_split`, `prime_tower_does_not_split`; `rh.mellin-horizon` |
| Lie groups | Division always exists and the cut is the logarithm. Its carry is the commutator series (Baker, Campbell, Hausdorff), zero exactly where the group is abelian. Iwasawa's factorization is turn · boost · shear. | `carry_eq_zero_iff_additive`; `screw.lie-bracket` |
| Volterra | Ordered division. A strictly causal operator always divides, `(1 − K)⁻¹ = Σ Kⁿ`, with no condition on a determinant; on the line the series converges by the simplex's volume `tⁿ/n!`. The product integral's derivative is `R⁻¹ dR`, the learning covector. | `causal_divides`; `ns.ordered-chronology-factorial` |
| p-adic numbers | A number as the tower of all its remainders, none discarded. Its distance is depth in a nested partition. A sign is an unending carry (`−1 = (p − 1)(1 + p + p² + …)`), and balanced digits put the sign in each remainder. | `tower.padic-plural`, `radix.floored-shift-push-pop` |
| Discrete calculus | The derivative is the difference, division by it is the sum, its kernel is the constant, and the fundamental theorem is the telescope. The binomials are its powers (Mahler's basis). | `difference_divides`, `difference_kernel`, `difference_of_choose` |
| Umbral calculus | The change of cut between the difference and the derivative. The Bernoulli numbers are the carry between counting and measuring, `D/(e^D − 1)`; the first of them is half a cell at the boundary. | `count_measure_first_carry`; `heat.caloric-polynomials` |
| Geometric calculus | Vectors divide once the remainder a projection drops is kept as a bivector: `b/a = (b·a + b∧a)/a²`, a stretch and a turn. Its fundamental theorem is Stokes' on cells, which asks for differences and no limit. | `plane_vectors_divide`, `vquo_smul_add_vrem` |
| Light cone | The quadrance factors, `t² − x² = (t − x)(t + x)`. The two light-cone coordinates split the hyperbolic product into two rings, and a null difference is a zero divisor: nonzero, with one coordinate zero. On two coprime rings it is two words that collide on one ring and differ on the other, whose difference the first ring cannot price. | `light_cone_split`, `null_iff_one_coordinate_zero`, `product_ring_has_null_pair`; `screw.klein-form-split` |
| Zero point | The first Bernoulli carry read as an energy: half a cell at each end of a cut (0.6). In the engine a floor cut carries half a grain with a fixed sign and a balanced cut carries none, §4's second consequence. | `count_measure_first_carry` |
| Holography | The division of a block matrix by its interior, `M/D = A − B D⁻¹ C`: the Dirichlet-to-Neumann map of the objects. A region's entropy is the size of its smallest cut. What does not transfer: the bulk's geometry. | `block_division_det`; `holarchy.pocket-min-cut` |
| Fibration | The sequence as geometry: fibre, total space, base, and a cut that exists only locally. Hopf's has no global cut and its class is the carry. A rotor in an excitable medium is a point round which the phase's cut winds once. | `helical.loop-geometric-phase-remainder` |
| Modular time, twist, chirality | Elapsed time is windings and phase. The carry's class is the twist a turn, and its negative is the mirror helix. A state's own clock is generated by its code length `−log ρ` (Tomita and Takesaki), and for a wedge that clock is the boost (Bisognano and Wichmann). | `carry_shift`; `aeon.closure-at-finite-grain` |
| Imaginary time | The real part of the logarithm of a ratio, `log(ψ_T/ψ_H) = ½ log(q/p) + iΔφ`: the turn is time and the boost its other side. A temperature is the circumference of the wrap on that side. | `quantum.evolution-kinds` |

**The continuum.** His point is that a notion nothing reads is no part of what is real, and that this is itself the proof. The
theory states it as the retention law: a difference that no admitted receiver distinguishes lies in every receiver's kernel, and the
kernel is the quotient's zero. The set-theoretic hypothesis is independent of the standard axioms (Gödel 1940, Cohen 1963), so
nothing is to be found for or against it there. What is shown is that no statement above uses a completed continuum: a real number
is an inverse limit of cuts, and each theorem is a statement about finite cells. The physical form carries a number: a region's
distinguishable states are bounded by its boundary's area in Planck cells over four (Bekenstein), so a continuum of independent
values inside it is not there (0.85).

## 9. A medium's two stores, a cut's own clock, and an interior that correlates through its port

His third message of the evening asked for the same reading of the vacuum's permittivity and permeability, of gravity beside quantum
theory at a black hole, and of an interior that correlates with its exterior on another time scale.

- **The two stores.** `ε` and `μ` are the vacuum's capacitive and inductive stores a cell (the constitution's `C` and `L`). Their
  product is the tick a cell, `c = 1/√(εμ)`, one cell an exchange. Their ratio is the impedance, `√(μ/ε) = 376.73 Ω`, and the fine
  structure constant is that impedance over twice the quantum of resistance, `α = Z₀/(2h/e²) = 1/137.036`: a ratio of two impedances.
  A ladder of such cells has a top frequency `2/√(LC)` and a wavenumber defined modulo the cell; `c` is its long-wave reading.
- **Gravity moves the product and keeps the ratio.** A static field acts on light as a medium with `ε` and `μ` raised together
  (Plebanski; the index `1 + 2GM/rc²` in a weak field). Ticks a cell stretch, so clocks slow and rays bend; the impedance stays
  matched, so nothing reflects and `α` does not move. At a horizon the index diverges for the outside reader.
- **A horizon is a cut.** The exterior is the quotient and the interior the fibre; the entropy is the log of the fibre's count, the
  cut's area in Planck cells over four. The exterior's own time is the cut's modular time, and its imaginary side is periodic, which
  is the Hawking temperature. Gravity is then the balance of counts crossing cuts (Jacobson 1995: heat as `T dS` on every local
  horizon returns Einstein's equation), and quantum theory is the counting; they meet where area counts states (0.8).
- **Two clocks.** The exterior's time is the logarithm of the infalling reader's, `U = −e^(−κu)`, so the exterior's Fourier modes are
  the interior's Mellin modes: §8's row. And the interior's `S` events leave through the horizon at a rate set by the crossing time,
  so the two correlate on a time that scales as `S · r_s/c`; what enters late returns after `(r_s/c) log S` (Hayden and Preskill).
  In the classical theory alone nothing returns: the count forces it.
- **The law.** A relatively complete region correlates with its exterior on the time *its count over its port's rate*. Its
  conserved charges cross at once, its detail at the port's rate. The objects' globe, the hole and a biosphere with a thin port are
  one statement.
- **For the machine.** A held unit is such a region: its places tick on the fine clock, and what it is reaches a far place only
  through its end, on the unit's clock. §10 is this, built.

## 10. The binding is the circulation, and a carry circle divides one unit along its chain

**The read** (the lead, relayed 22:45 to 22:58 UTC). In 1,600 sections of the sentence world the first answer place stood at 3.6 to
4.2 bits from section 100 on, and the gap of span 0 under the other spans stood within ±0.2 bits of zero at every save (bar: 0.5 at
two saves running). Copies write whole (15 of 16 digits). The class of the next word was taken at once and its binding to the head
word not at all, at every span, the shortest included.

**In the law.** The table of (head word × next word) divides by its ports. The class is the column sum. The binding is the
circulation, `joint − row · column / total`, and a face that is a product of ports toward the head word has none
(`circulation_of_product`). The bits that stood are the choice inside the class. A gap of zero at the shortest span says that a
function is missing and not a reach.

**The gate, from `carry.rs`.** With the kept share `g = 1/(1 + d)`, the move of a circle is

```text
Q(t) = g(t) · γ̂(t) Q(t − 1) + (1 − g(t)) · N₀ b(t),        g = 1/(1 + d₀ 2^ℓ)                      (keep_logistic)
```

so the friction `d = (1 − g)/g` is the odds of replacing the charge against keeping it and the leak's chart `ℓ` is their logarithm:
a logistic gate, with sensitivity `g(1 − g) = d/(1 + d)²` (`keep_mul_take`; at most a quarter, `CarryGate.leak_sensitivity_le`).
Unrolled,

```text
Q(T) = Σ_h π_T(h) · R(h → T) N₀ b(h) + (Π g) R Q(0),     π_T(h) = (1 − g(h)) Π_(h < s < T) g(s),     Σ_h π_T(h) + Π g = 1
```

(`charge_closed`, `stick_breaking`). **The gates divide one unit along the chain**: each place takes the quotient `1 − g` of what
reaches it and passes the remainder `g` on. The charge is the drive at the last replacement, averaged over where that was: a
reader's weight over the past set by the places' own content and never by the asker. The most recent setter wins, so a nest needs a
second circle's charge inside the first one's chart (the lead's 0 of 16 nests).

**The gate's covector.** `∂L/∂ℓ(h) = ln 2 · g(1 − g) · Re(ū(h) (N₀ b(h) − γ̂ Q(h − 1)))` with `u(h) = (Π_(h < s ≤ T) g(s)) R* u(T)`: the
reach, times the value of stopping at `h` less that of passing, times the gate's sensitivity. A drive's reach forward and its
covector's reach back are one product (`charge_sub`). Three things bound it:

1. Not the chart's range. Holding 20 places at 73% is `ℓ = −4` and a set at 89% is `ℓ = +5`, far inside the carriers.
2. The sensitivity. A plateau that is uniform over a circle's places cancels in the deposit's division by its root; one that is not
   silences the saturated places.
3. The signal. The binding's term is `π_T(head) · Re(ū(T) R b(head))`: the reach, times a pairing of the readout's covector with the
   head's drive that opens at zero. Three located things stand in a product, each one's covector the product of the other two.

**A hold that keeps its covector is a turn.** At `g = 1` the move is the turn alone (`held_tick`) and the covector passes whole. A
latch, a pump past its threshold into a saturating well, holds its bit and contracts everything else, its covector included, at the
rate `1 − 2εμ` it restores the bit (`latch_fixed`, `latch_contracts`); learning reaches through it only by a second run with the
bit turned. In a machine of integers a held word does not drift, so the well buys nothing. The bound
`|γ| + |η| + κ/N₀ ≤ 1` (`CarryGate.pumped_charge_step_le`) is kept; the parametron's bifurcation stays the theory's object for a
medium with noise.

**The sharper gate is a clock** (0.7; sent to the lead about 23:00 UTC). A circle ticks once a place, so a word's identity crosses
six to nine gates a word, and its reach in words is its reach in places over the unit's span. The part, a bank of circles beside
the line's, their readout founded at zero:

- *Clock.* The gate is applied at the level's unit ends only; between ends the move is the turn alone. The kept share across a span
  is then the product over the ends inside it (`clocked_reach`): a span of 20 places is three or four gates. `CarryGate.charge_le`
  holds as it stands, and a circle's quality is finite a tick of its own clock (`store.finite-quality` read at the store's reader).
- *Reach.* The founded frictions stand an octave apart across the bank (a hazard of a half, a quarter, an eighth, a sixteenth a
  unit), where every circle of the line was founded at one `d₀`.
- *Identity, and a readout of first order.* The drive at a unit's end is the held unit's own rows on its two rings, and the escape
  lane for a unit not held. The readout into the fine face opens at zero and its deposit, the covector times the charge, is linear:
  no product stands between the answer and the binding, so it can form as the class did.

This is the level's join to the fine field's writes, and it is §6's store of contexts against units: one part for the far units,
for agreement and for a carry across a crossing. With a readout standing, the leak's chart learns to set at a head and pass
elsewhere from a signal of first order.

Lessons read against it: a depth-limited window (September 29) would be a fixed count of places; here the reach is each circle's own
friction on the unit's clock, deposited. A cache keyed by content (October 26) would be a table of (head, answer) pairs by hash,
which binds and recites and is named below as a ruler only; the part's charge is a store with a balance, shared by every unit on a
residue. By the lead's note of 22:55 the level's row is out of the line and no join stands, so the level reaches none of her writes; this
part opens at zero and touches no shared row until its covector does.

**Reads fixed before any build** (about 23:00 UTC):

1. From the lead's ruler of `d` by circle and role: `π_T(head)` at the answer place, a circle. Guess: its largest over the circles is
   under 0.05 at spans of two words or more (0.7). Under that no readout binds from the charge; over 0.2 with no binding puts the slip
   on the drive or the readout.
2. A host fit, least squares from the octave moments of the held units' rows at the first answer place to the answering word, fitted
   on half the sentences and read on the other: guess, 3 of the 3.6 to 4.2 bits removed (0.8). A miss says the held units' rows do
   not tell the 24 head words apart, read by their Gram rank.
3. The part: a gap over 0.5 bits inside 200 sections (0.65).

**The reads** (the lead, relayed 23:16 UTC; receipts under
[`receipts/2026-11-27_founded_units/`](receipts/2026-11-27_founded_units/) with the lead's laps).

- *Promised against realized: held.* The fall the steps promise at first order on fresh sections, against the trend in their code, in
  millionths of a bit a site a section: 4,565 against 30.9 (W140b), 4,436 against 29.9 (W140t), 4,164 against 68.0 (W141b), 4,847
  against 9.4 (W142x), 5,097 against 5.6 (W142b). The ratio runs from 61 to 914 where the guess asked for over 20, and 98.4 to
  99.9% of the first-order fall is given back: the line is a walk at its rate's temperature (§5). The lead's arm lowers the rate
  beside its control.
- *The bank's premise: a miss* (3 bits guessed at 0.8). On 1,600 agreement and tense records, against a prior of 4.16 bits, the
  octave moments of the state's own rows remove 0.56 bits (0.80 after 1,600 sentence sections). A planted row a spelled unit removes
  1.45, a one-hot spelled identity 1.62, units cut at words with distinct rows 1.70: the ceiling of any fixed hazard. A gate that
  sets at the head word and passes the rest removes 3.24, and 3.99 with the time word on a second circle. Two faults in the guess.
  It was fixed on the level's units without reading them on this world: 2 of the 24 head words are one held unit, epochs average
  five bytes and cut the head words into shared pieces, and 37% of epochs escape to one row. And the superposition of a head with
  its attractors under a fixed hazard was named and not priced.
- *What the rulers order.* The content gate is worth 1.5 bits, a spelled identity 0.9 to 1.1, the second circle 0.75 and a cut at
  words 0.08. So the clock is not the term and the cut is not the defect: a word in two epochs is two ticks once each epoch has its
  own word.

**The escape is a remainder thrown away.** The division of the stream by the held units has a quotient (which held unit) and a
remainder (an epoch no held unit divides), and one escape row for every such epoch discards the remainder on the reading side. It
prices twice: about a bit of the 4.16 here, and the face's new class in §6 (49% of the held bits). The repair keeps the remainder's
spelling: an epoch not held reads its residues on the two rings from its own bytes, with rows founded at zero at the residues not
yet held; the escape lane stays on the writing side alone. The lead's gate build does not wait on it, since its drive is the fine
field's composed word.

**The kept share on the clock of news** (0.55; sent about 23:20 UTC). `g(t) = 2^(−n(t)/τ)`, with `n(t)` the place's news in bits
and `τ` the circle's span in bits of news, an octave apart across circles. Then `Π g = 2^(−N/τ)` with `N` the news crossed since:
the past is discounted by the news that has crossed the circle's section and not by the places, which is the objects' elapsed time
(flux through the receiver's section) and the news clock of October 27 and November 15. Low-news places pass and high-news places
set. It is the leak's chart at `ℓ(t) = log₂((2^(n(t)/τ) − 1)/d₀)`: a founding of the chart, or the news as one operand of it with
its weight founded at zero, and no new part. It cannot tell a head from an attractor of its own class; that stays the learned
chart's and the second circle's. Ruler before any build, in the lead's harness: that gate at `τ` = 4, 8, 16 and 32 bits with
spelled rows on the 1,600 records. Guess: 2.6 of the 4.16 bits; under 2.0 the news clock adds nothing to a fixed hazard and is
dropped.

**Scored (the lead's ruler, November 29 about 23:40 UTC): a miss, and it is dropped.** The news clock removed 1.32 and 1.49 bits
against 1.43 and 1.45 for fixed hazards. The misread term: her news runs 2.9 bits a place (1.9 after the sentence world), so a
five-byte unit crosses 10 to 15 bits and every `τ` up to 32 forgets inside one to four units; news does not tell a head word from
other content. The gate ruler's guess held, and the content gate is built as `holonics_engine::field::unit_bank`
([the record of November 30](2026-11-30_A_SECTION_OF_THE_DEPOSIT_IS_ONE_MOVE_ON_AN_ENTRYS_PLACE_AND_ITS_CARRIED_STEP_ITS_CROSS_RATIO_SAYS_TURN_OR_CREEP_ONE_GRIP_FITS_THE_RATE_ARMS_EIGHT_READS_AND_THE_RATE_RESTS_WHERE_THE_SWING_TURNS_WITHOUT_WORK.md) §7).

## 11. Owners

- Lean: `HolonicsResearch/Foundation/DivisionCut` (§2 to §5 and §8's charts) and `HolonicsResearch/HNN/CarryRenewal` (§10), each
  built from source against the pinned toolchain; the names in backticks above. Beside `Foundation/SectionGauge` and
  `Holonics/HNN/CarryGate`. The whole research library's build was not run for this record; each module's own build passed.
- Atlas: `ratio.division-is-a-cut`, `ratio.vector-division-shear-gauge`, `motion.euclid-step-is-a-shear`,
  `radix.carry-inside-a-prime-none-across`, `deposition.port-cut-circulation`, `deposition.divisor-join-of-units`,
  `deposition.first-moment-noise-floor`, `receipt.interior-correlates-at-its-ports-rate`, `contact.carry-circle-divides-one-unit`,
  `contact.hold-is-a-turn-latch-contracts`, `tower.carry-clocked-by-unit-ends`, `ratio.count-divides-along-the-sequence`,
  `ratio.causal-operator-divides`, `screw.light-cone-split-null-zero-divisor`, `motion.block-interior-vectors-divide`.
- Code read: `crates/engine/src/deposit.rs` (`deposit_step`, `deposit_root`, `deposit_over`, `toward_carried`),
  `crates/engine/src/learner.rs` (`deposit_pass`), `crates/engine/src/ratio.rs`, `crates/engine/src/field/unit_face.rs`,
  `crates/engine/src/field/units.rs`, `crates/engine/src/carry.rs` (`carry_friction`, `carry_coupling`, `carry_gate`,
  `carry_gate_return`, `carry_gate_pumped`). This record changes no code; the builds of §5, §6 and §10 are the lead's.
- Receipts: [`receipts/2026-11-29_division_cut/`](receipts/2026-11-29_division_cut/) (`noise_floor_sim.py`, a host ruler, and its
  output). The reads of §5 to §7 and §10 are the lead's, relayed between 22:29 and 22:58 UTC; their receipts stand with the lead's laps.
