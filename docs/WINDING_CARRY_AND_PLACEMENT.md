# Winding, carry, faces and placement

[definition] This guide states the general objects that the
[helical pair interaction](HOLON.md#the-helical-pair-interaction-unit) is built from and
continues into: the carry that turns a circle into a helix, the modular address of a pair, the
faces that phase carriage conserves, the holonomy that a cell reads, the tube between two
cross-sections and the tower through which an object continues. Each entry gives the law, its
checked Lean statement, its Rust owner and the boundary between theorem and correspondence.
The [helical guide](HELICAL_GEOMETRY.md) owns the pair geometry, the
[September 21 record](https://github.com/brandonrdug/holonics/blob/fd10fe83/research/records/2026-09-21_WINDING_CARRY_FACES_AND_PLACEMENT_GENERALIZE_THE_HELICAL_PAIR.md)
the source recovery behind this synthesis, and [THE_REBUILD](https://github.com/brandonrdug/holonics/blob/fd10fe83/docs/plans/THE_REBUILD.md) the order. A
**navigator** is the object with an initial configuration, its own clock and carry, and address
words ([elementary objects §3](ELEMENTARY_OBJECTS.md#3-navigator)); **generator** here keeps its
algebraic senses (a group generator, the Lie generator of a helix). The navigator's owners carry
its name (`Transport/NavigatorTraceFaces`; in Rust `holonics_engine::navigator`, and the October library's
`holonics::navigator`, retired at [`d5ed4adc1`](https://github.com/brandonrdug/holonics/blob/d5ed4adc1/crates/holonics/src/navigator/mod.rs)).

[project-postulate] These objects are one picture. A design or a worker brief states which of
them it touches and keeps the others attached: phase with its carry, a pair with its address,
material with its conserved faces, a field with its cell holonomy and retained class, a tube
with both of its readings, and a continuing object with the level it lifts from. Arithmetic,
physical and learning applications are instances; none of them owns a private version.

## 1. Helix = circle + carry

[proved-derived; formal-checked] A phase modulo `n` is a reading on a circle, `x % n`. The
winding is `x / n`, and `phase + n·winding = x`. Adding phases digit-wise fails by the **carry**
`⌊(a%n + b%n)/n⌋`, a staircase taking the values 0 and 1.
[`Geometry/PhaseCarry.lean`](../lean/Holonics/Geometry/PhaseCarry.lean):

```text
winding_add              winding(x+y) = winding x + winding y + carry(x,y)
carry_cocycle            carry(a,b) + carry(a+b,c) = carry(b,c) + carry(a,b+c)
carried_circle_is_not_the_split_product      ℤ/4 is not ℤ/2 × ℤ/2
digits_succ, odometer_iterate                +1 in the digit chart is the odometer; after k steps
                                             the lower rotor reads (a+k)%n and the upper level has
                                             advanced by the winding (a+k)/n
closed_loop_has_integer_winding              increments closing mod n sum to n·w
zpow_add_mul_carry       S^(d+n·k) = S^d · C^k            when Sⁿ = C
phaseTransport_add_carried_period            `Transport/HelicalPairInteraction`: carried material returns after a turn when C commutes with it
```

[definition] The carry is the defect of additivity of the winding. It is the 2-cocycle
that glues one level of a tower onto the next, and it is content: two towers with the same
levels and different carries are different objects. The universal-cover case is
`0 → ℤ → ℝ → S¹ → 0`; choosing a phase section produces the floor cocycle. Carried
material factors through the phase modulo closure when the carried-period element commutes
with that material, while the state retains the winding: the torus chart of the material forgets what the helix of the state keeps.
`RationalPhase { parameter, extra_turns }` retains a rational Cayley circle point and extra turns
per passage: `parameter` is a tangent half-angle, not a turn count or rational angular rate.
Its `chart_winding`/`lifted_winding` require a separately checked finite closure. A rational
Cayley point closes at a positive period only at `q ∈ {0, ±1}`, by Niven's values; every other
rational parameter never closes (`HolonicsResearch/Geometry/CayleyTurnClock`, which states the
checked lifted winding and the joint closure at the least common multiple). `winding::Odometer` is the mixed-radix cascade
for declared finite levels; a nonclosing phase retains its rational transport or enclosure and
unreduced lift instead of acquiring an invented radix. `Foundation/IwasawaTower` owns the
compatible-section tower over a prime and `Geometry/PlaceLedger` the product over places. A screw dislocation is the same
object in a lattice: one step along the axis per circuit, the Burgers step, is the carry of the
loop. The [August 13 record](https://github.com/brandonrdug/holonics/blob/fd10fe83/research/records/2026-08-13_THE_DEPOSITED_MAP_IS_READ_BY_RATIO_AND_WINDING_THE_ARCHETYPE_IS_A_FINITE_TYPE_WITH_INFINITE_MODULI.md)
set aside cascade decompositions because irreducible factors discard the gluing; the carry
cocycle supplies that gluing in the cyclic extension example. A general cascade retains its
full dependency and decoder maps as in §6.

[interpretation; agent-inferred] A packet is an oriented group of crossings with its own incidence,
clock, unit and contact relations, not a fixed hardware octet. Distinct packets can return the same
face at a common receiving interaction while continuing to carry different internal relations. The odometer holds a declared grouping; the tower's news clock changes when its
sections are crossed, and selecting a contact's radix and packet width through the field remains a
research join. In base 7, a digit is one of seven phases and its carry turns the next ring; a
prime's last-place phase and a base's place-winding on a seven-ring are two different readings.
The [counting-faces record](https://github.com/brandonrdug/holonics/blob/fd10fe83/research/records/2026-10-28_COUNTING_FACES_VARIABLE_PACKETS_AND_THE_THERMODYNAMIC_GEOMETRY_OF_CONTACT.md)
joins these to odd-contact frustration, color, thermodynamics and the field's consuming contact.

## 2. Pair = torus with a modular address

[proved-derived; formal-checked] Two periodic phase charts form a torus. At a supplied contact configuration, a rational
synchronized direction satisfies `q·v_a=p·v_b`. Periodic closure and dynamical attraction to a
locked orbit are further properties of the actual motion, not consequences of this local equation.
The pair-contact lock laws are owned by
[`Transport/HelicalPairInteraction.lean`](../lean/Holonics/Transport/HelicalPairInteraction.lean);
the address and mediant laws remain in
[`Geometry/PairResonance.lean`](../lean/Holonics/Geometry/PairResonance.lean):

```text
HelicalPairInteraction.lock_iff_zero_power  with positive weight and null-definite response, zero power ⇔ q·v_a = p·v_b
HelicalPairInteraction.lock_is_a_line       every multiple of a lock is a lock
```

```text
neighbours_iff_unimodular                 p'q − pq' = 1 ⇔ det [[p',p],[q',q]] = 1
mediant_neighbours_both, mediant_lies_between        cross inequalities; ratio reading needs positive denominators
between_neighbours_costs_at_least_the_mediant   a/b strictly between neighbours ⇒ b ≥ q+q'
unimodular_rechart_is_invertible, unimodular_rechart_conserves_intersection
diagonal_step_generates_the_coprime_torus       k·(1,1) reaches every joint phase of coprime circles
```

[definition] A kinematic lock is a zero-slip direction of the pair. For symmetric `D_f⪰0` and
positive weight, zero power means `D_f J_f u=0`; it implies zero slip only when `D_f` has no
null direction on `im J_f`. `pair_lock` checks the kinematic equation at the retained initial
configuration, independently of material. A persistent lock must satisfy it along the admitted
trajectory. Zero velocities, a stationary partner and opposite signs retain their kernel
directions even though `LockAddress` currently represents only strictly positive ratios.
A positive rational lock's address is a word in the modular group, already owned by `Geometry/Farey`: Euclid's algorithm on the rate
ratio is divide (`Tᵃ`), invert (`S`), repeat, and the resulting `L`/`R` word is the lock's path
in the Farey tree. Neighbouring locks have determinant one; their mediant is the cheapest lock
between them, so a nonempty rational tolerance interval has a least-denominator representative.
The interval contains infinitely many rational addresses: a finite candidate sweep also needs a
declared denominator/word bound. The denominator is a period only in a declared normalized
commensurate clock chart. A rate approximation retains its phase-drift and receiver-error
bound over the engagement horizon; it does not establish physical closure. A unimodular
word recharts the pair's two windings without changing any intersection number. Independent
coprime phases admit the toroidal chart, and the act-and-advance step is its diagonal winding.
The modular step/inversion representation and a finite rotor step/reflector each supply
ordered group actions; identifying them requires a homomorphism respecting their relations.
An arbitrary reflector is not a modular inversion merely because both are involutive. The
Farey determinant also gives the tangency law of Ford circles (`a/b`, `c/d` tangent iff
`|ad−bc|=1`), read by `Foundation/FractalPacking` as packing by mediants. Rust owner, retired at [`d5ed4adc1`](https://github.com/brandonrdug/holonics/blob/d5ed4adc1/crates/holonics/src/navigator/address.rs): `holonics::navigator::address::LockAddress`.

[interpretation] Mode-locking staircases provide an analytic instance for specified driven
circle-map families ([Alsedà–Borrós-Cullell](https://arxiv.org/abs/2012.03340)); transferring that
instance to an HNN pair requires its actual evolution and rotation-number map. The first
obligation is to exhibit a stable periodic orbit and its drive interval. The rigid rotation
family `x ↦ x+α` has rotation number `α` and no plateaus, refuting a universal staircase claim
for driven pairs. The local lock theorem above remains independent of that analytic question.

## 3. Navigator faces, rotation–dilation and placement

[proved-derived; formal-checked] Carrying material to another phase conjugates it, so every class
function of the material is conserved along the winding.
[`Transport/NavigatorTraceFaces.lean`](../lean/Holonics/Transport/NavigatorTraceFaces.lean):

```text
phaseTransport_pow                                   (S⁻ᵈPSᵈ)ᵏ = S⁻ᵈPᵏSᵈ
carried_material_conserves_determinant
carried_material_conserves_trace_sequence            tr(Mᵏ) at every phase, for every k
carried_material_conserves_transfer_determinant      det(1 − T·M) at every phase
machine_transfer_determinant                         det(1 − T·⊕M_g) = ∏ det(1 − T·M_g)
machine_factor_of_companions                         = ∏ (1 − a_g T + q_g T²)
machine_trace_sequence                               tr((⊕M_g)ᵏ) = Σ tr(M_gᵏ)
```

[definition] A real two-by-two material has trace `a` and determinant `q`.
`Geometry/LocalFactor.companion a q` realizes those faces. When `a²<4q` it is similar over
ℝ to a rotation scaled by `√q` in an adapted metric; `TraceSequence.theRootHasSquaredModulusQ`
and `LocalFactor.companion_preserves_scaled_metric` own these readings. `a²=4q` permits a
nontrivial Jordan shear; `a²>4q` gives distinct real eigenvalues, including negative or zero
ones when admitted. `holonics::navigator::trace::SiteKind` (retired at [`d5ed4adc1`](https://github.com/brandonrdug/holonics/blob/d5ed4adc1/crates/holonics/src/navigator/trace.rs)) named these branches (the sign of `q` first: `Reflection`,
`Degenerate`; then `Rotation`, `Null`, `Boost` by the discriminant), not a universal Euclidean polar decomposition. A `SituatedScrew` does not determine
a `SiteFactor`: the model must supply the represented two-dimensional material block. Larger
or coupled blocks retain their own operator and faces.

[proved-derived; formal-checked] For **block-diagonal** sites, the transfer determinant is the
product of their factors and the trace sequence is the sum of theirs. Rust owner, retired at [`d5ed4adc1`](https://github.com/brandonrdug/holonics/blob/d5ed4adc1/crates/holonics/src/navigator/trace.rs):
`holonics::navigator::trace::{SiteFactor,Machine}`. Trace powers count weighted closed walks
when the material is an adjacency representation; for a general matrix they are trace readings.
Newton's identities check spectral consistency. They do not prove source/receiver equivalence:
`I₂` and `[[1,1],[0,1]]` both have trace powers `2` and transfer determinant `(1−T)²`, but the
receiver `(1,0)` after one step from `(0,1)` reads `0` and `1`. Compression additionally supplies
`D E=ρ` and `E_next T_g=U_g E` for the admitted actions, or retains the separating remainder.
A coupled HNN may use the site product as the uncoupled reference; its full operator generally
has a different determinant.

[conditional] **Placement** asks whether specified spectral modes lie on a circle after a
common positive dilation, or on an axis in a generator chart. The applicable operator,
pairing and bridge between these readings must be declared. For a nondegenerate form `G` with
signature `(p,q)`, the Pontryagin arm (realized by the prototype's `StructuralPlacement::PontryaginBounded` in
[`holonic_interaction.rs`](https://github.com/brandonrdug/holonics/blob/13f8c734/crates/holonics-cuda/src/holonic_interaction.rs)) requires
`A*G+GA=0` and bounds open-right-half-plane modes by `min(p,q)`; its spectral symmetry is
`λ ↦ −conj λ`. `Hodge/HodgeIndex` and `Coupling/ReflectedPositivity` give related signature
constructions, and the Lean lift is `HolonicsResearch/Transport/PontryaginBound` (`pontryagin_bound`,
`gSkew_eigen_reflect`, `onAxis_finrank_ge`). A general dissipative
`A=(Ω−M_contact)G` does not satisfy that equality. Signature alone neither makes it a rotation
nor transfers the conservative bound to all of its off-axis modes. The rate identity
`A*G+GA=−2G M_contact G` selects the applicable arm.

## 4. Face = holonomy around a cell

[proved-derived; formal-checked] The face read at a two-cell is the holonomy of the edge
transports around it.
[`Transport/CellHolonomy.lean`](../lean/Holonics/Transport/CellHolonomy.lean):

```text
triangleHolonomy_regauge             regauging conjugates the holonomy by the base frame
pure_gauge_has_trivial_holonomy
abelian_holonomy_is_gauge_free       a phase flux is a face of the field, not of the frames
holonomy_trace_is_gauge_free, holonomy_determinant_is_gauge_free
cell_flux_is_gauge_free              d₁(A + d₀φ) = d₁A
dormant_mode_is_locally_silent       harmonic ⇒ no flux through any cell, no divergence at any node
dormant_mode_is_not_a_potential      a harmonic gradient is zero
HodgeReceiver.harmonic_meets_every_class (existence); closed_field_retains_unique_harmonic_mode (uniqueness)
```

[definition] For matrix transports the gauge-free faces are the class functions of §3, which
is why a matrix is the natural unit of a face. For proper rigid edge transports the holonomy lies in `SE(3)` and admits a screw reading
(Chasles, `Geometry/Motion.chasles`).
`winding::triangle_holonomy` accepts general affine maps, including shear and singular maps;
those need not be rigid screws. `burgers_step` returns the translation only when the linear
part is identity. For a rotating affine holonomy `(R,t)`, closure of a based point is
`(R−I)x+t=0`; closure of the whole frame is `R=I, t=0`. For `R≠I` translation alone is not
the test; for `R=I` it decides, every point closing or none (`HolonicsResearch/Transport/MoveConventions`,
`translation_is_not_the_test`, `flat_closes_all_or_none`).
The `followed_by` convention of `holonics::geometry` (retired at [`d5ed4adc1`](https://github.com/brandonrdug/holonics/blob/d5ed4adc1/crates/holonics/src/geometry/mod.rs)) applies maps left to right, whereas standard column
matrices/permutations multiply right to left. Its formal realization uses the opposite group
or reverses the represented word; a noncommuting triangle checks the convention. In the tree the
left-to-right composition is `Transport/SerialScrewChain`'s `compose` (Motion's `move_comp` composes
right to left), and `HolonicsResearch/Transport/MoveConventions` states the opposite-group isomorphism, the column
matrices' reversed product and the triangle whose two readings differ by the carry `2e₂`.
Faraday induction additionally supplies the constitutive/time law and orientation
`circulation(E)=−∂_t flux(B)`; the spatial cochain identity alone is not that evolution. `Foundation/HodgeReceiver` already proves the full
decomposition of an edge field into a potential part, a circulation part and a harmonic part.
**A harmonic mode is a realization of standing relative to node-divergence and cell-flux
receivers.** A nonzero such mode is not a potential and a suitable cycle receiver separates
it. Harmonic dimension may be zero or greater than one; each cohomology class has one harmonic
representative for the declared positive metric. General `Foundation/Standing` also retains
nonharmonic directions whenever an admitted future distinguishes them. The HNN binding must
state its present receivers, future separator and transport; silence alone does not select the
harmonic quotient. Multiplicative nonabelian holonomy and the additive Hodge complex require
their declared representation/linearization before their fields can be identified: they agree on
a commutative carrier and at first order at the identity, and part at second order by the
commutators (`HolonicsResearch/Transport/MoveConventions`, `holonomy_first_order`, `holonomy_second_order`,
`heisenberg_cell_holonomy_ne_one`); the linearization itself is not built.

[proved-standard] An integral flux class is the first Chern class of a line bundle; the divisor
of a section is its zero locus, and local section winding around the divisor is related to curvature by the Poincaré–Lelong
current identity, with its metric and normalization. For a smooth projective complex variety, an integral degree-two `(1,1)` class is a
line-bundle Chern class and hence a divisor class (Lefschetz (1,1)); `Hodge/HodgeDivisorExponentialPassage` owns that passage. On the unit Hodge circle, a component of type `(p,q)` has character `z^p z̄^q`,
so the net winding is `p−q`; a `(p,p)` class has zero net winding.
Index invariance supplies another face: the Fredholm index of a Toeplitz operator with
continuous invertible matrix symbol is minus the winding of its determinant (Gohberg–Krein).
The Lefschetz number `Σ(−1)ⁱ tr(M | Hⁱ)` reads graph/diagonal intersection with the applicable
compactness, orientation and intersection multiplicities
(`Geometry/GraphTrace`, `Fluid/Crossings`, `Geometry/WindingLedger`).

## 5. Tube = transfer between cross-section charts

[definition] A tube carries action between two cross-sections, each a chart with discrete
modes. It is one object with two readings: a map from one section to the other,
`|out⟩⟨in|`, or a pairing of the two sections, `⟨·|·⟩`. A declared nondegenerate pairing identifies a section with its dual and relates the map
and pairing readings. In a heat/Euclidean specialization, propagation is `e^{−tH}`; after
supplying units, `t` can be an inverse-temperature parameter. A trace-class closing gives
`tr(e^{−tH})`. A torus or exchange of its clock cycles requires the additional periodic
geometric and boundary structure; a general tube does not supply it automatically. **Integration by reflection** eliminates
the interior to the boundary; that Schur complement is the discrete Dirichlet-to-Neumann map
and the reflection coefficient of `Geometry/Horizon.smith` (`Physics/ReflectedBoundaryMemory`;
the prototype realized it in [`diffusion.rs`](https://github.com/brandonrdug/holonics/blob/13f8c734/crates/holonics-cuda/src/diffusion.rs) and
ordered transfer matrices in [`traversible_chain.rs`](https://github.com/brandonrdug/holonics/blob/13f8c734/crates/holonics-cuda/src/traversible_chain.rs)).
`Transport/ContinuingTube` and `WorldTube` own the continuing tube,
`Zeta/FosterTanks` the lossless reading in which every zero pair is an LC tank.

[proved-standard] The cusp of the modular surface is such a tube: the wave
`y^s + φ(s)y^{1−s}` with `φ(s) = ξ_c(2s−1)/ξ_c(2s)`, where
`ξ_c(s)=π^(−s/2)Γ(s/2)ζ(s)` is the meromorphic completion (without the entire-ξ factor
`s(s−1)/2`), has circular cross-sections with integer modes,
`s ↦ 1−s` is reflection off the interior, `|φ| = 1` on `Re s = ½`, and the poles of `φ`, its
resonances, sit at `s = ρ/2` for each nontrivial zero `ρ` of `ζ` ([Gelbart–Miller, §4](https://sites.math.rutgers.edu/~sdmiller/gelbart-miller-zeta.pdf)). Riemann's proof of the functional equation splits the
Mellin integral at the self-dual section and folds it by `x ↦ 1/x`, which is integration by
reflection.

## 6. Continuing, and compression of functionality

[definition] A Holon continues; a tensor or matrix is a sample of it. Analytic germs, well-posed evolution and compatible towers supply distinct instances with
their own hypotheses. A germ continues along admissible paths; singularities or a natural
boundary can obstruct extension, and monodromy records path dependence where continuation
exists. Slice data has a unique development only for the specified well-posed equation and
boundary/gauge conditions. A coherent thread through a tower lifts level by level, uniquely
when the required lifting condition holds (Hensel; `EllipticCurve/FamilyTunnellBrandtPadicHensel` for one correction,
`HolonicsResearch/Foundation/CarryTower` for the thread: a simple root modulo `pᵏ` is the face of exactly one root in
`ℤ_[p]`, `hensel_thread_unique`, `hensel_padic_root_unique`, while where the condition fails a root lifts twice or not
at all; `Foundation/ContinuingTower` gives existence under surjective restriction). The finite carry charts are that
tower's faces: words of `n` digits with their adder are `ZMod (bⁿ)`, the top carry released, and over a face at level
`m` the lifts at level `n` are the `bⁿ⁻ᵐ` free upper digits (`chartEquiv_addCarry`, `fibre_card`).
Holon : tensor : matrix is a section with its navigator : its value in a chart : its components
in a frame. An admitted [D-finite function](https://math.mit.edu/~rstan/pubs/pubfiles/45.pdf) is an algorithmic instance: a navigator (an annihilating
operator) with finite initial data, closed under sum, product and integral, with a supplied annihilator and sufficient unrounded initial data deciding equality on the
admitted germ/domain. Creative telescoping constructs differential/recurrence relations for
specified sums and integrals, with their boundary terms; it is the target class of the [identity atlas](https://github.com/brandonrdug/holonics/blob/13f8c734/docs/plans/THE_IDENTITIES_OF_A_CONFIGURATION_ARE_THE_KERNEL_OF_ITS_FACE_MAP.md),
the landmark search of rebuild step 3.

[definition] Compression of functionality keeps what admitted futures can distinguish and the
gluing between levels. Minimal realization (Myhill–Nerode, Kalman) is future-distinguishability,
which is `StandingLaw` and `ReceiverHistoryCompression`'s `D E = ρ`, `E_next T = U E`. The
[holonomy decomposition of finite transformation semigroups](https://arxiv.org/abs/1508.06345)
uses permutation/reset cascades with state-dependent interlevel dependencies and a covering
map. General permutation groups need not be cyclic rotors; reset maps have no group inverse.
The carry cocycle is a concrete instance of such gluing, not a classification of every cascade.
An HNN use supplies the covering/decoder and its action square. `TransportWord` owns optimal
words. Tying, fingering and composition are words in generators with relations read through
these same owners.

## 7. Arithmetic instances and their grades

| Statement | Grade | Owner |
|---|---|---|
| `n ↦ (n mod p)_p` is diagonal winding on a finite product of residue circles (CRT); a growing sieve removes multiples of admitted primes, with coverage through `√n` needed to decide primality | proved-standard (CRT, sieve); §2 `diagonal_step_generates_the_coprime_torus` | `PlaceLedger`, `FamilyGauss`, recursion law of `THE_MACHINE` |
| At good reduction, elliptic Frobenius has characteristic roots of modulus `√p`; after a complex embedding their normalized phases include the real boundary cases. Hasse bounds its trace by `2√p` | proved-standard (Hasse; Weil) | `LocalFactor`, `TraceSequence`, `HeightLattice` |
| Weil's placement for curves is the Hodge index theorem on `C×C` | proved-standard | `HodgeIndex`, `LorentzianPerp` |
| On simple-zero branches of the declared backward heat flow, `ż_k = 2Σ_{j≠k} 1/(z_k−z_j)` with the source's convergence/regularization; collisions need their limiting law. The pair potential reads `−log Q`; separately `Λ_DN ≥ 0` | proved-standard (de Bruijn; Csordas–Smith–Varga; Rodgers–Tao) | `Zeta/HeatFlowStackedSeam`; helical guide `U=Φ(Q)` |
| Zero count in a finite strip rectangle is the winding of `ξ` on its positively oriented boundary, when that boundary has no zeros; multiplicities are retained | proved-standard (argument principle) | `WindingLedger` |
| `x^ρ` is a helix on `ℂ^×` with advance `σ` and angular rate `γ`; the functional equation pairs `(σ,γ)` with `(1−σ,γ)`; RH is the collapse of each pair onto advance `½` | interpretation | see below |
| Primes as knots: Legendre symbols as linking numbers | interpretation (Mazur; Morishita dictionary) | `Crossings`, `TopologicalReceiver` |
| Hodge classes beyond divisors are cycle classes | conjecture | `HodgeReceiver`, Hodge route |

[interpretation] **The zero pair as a helical pair.** Source map: a nontrivial zero `ρ = σ+iγ`
to the generator `(advance, angular) = (σ, γ)` of the one-parameter subgroup `u ↦ e^{ρu}` of
`ℂ^×`, with `u = log x`. Target: a `SituatedScrew` on the cylinder chart, the pair
`(ρ, 1−ρ̄)` as a `ScrewPair` with equal angular rates. Preserved diagram: the functional
equation's reflection is the exchange of the pair with advances reflected about `½`; the
`FosterTanks` pair identity is its contact reading. Limits: no operator realizing the zeros as
carried material is known, so §3's placement mechanism has no carrier here. Falsifier: a
reflected pair with distinct advances that reads zero power on the declared face, or a locked
pair whose tank is not lossless, would break the correspondence.

[proved-derived; formal-checked] The first derivation target is returned by
[`Zeta/ZeroPairLock.lean`](../lean/HolonicsResearch/Zeta/ZeroPairLock.lean):
on the isotropic unit face the reflected pair's power is the squared advance defect
`(2σ−1)²` (`reflectedPairPower_eq`); the pair is locked exactly when `σ = ½`
(`reflected_pair_locked_iff_on_seam`); and for `γ ≠ 0` that is exactly when the `FosterTanks`
inductance of `ρ′` is a positive real (`locked_iff_foster_inductance_positive`). The lock of the
helical pair and Foster losslessness of the tank are the same locus. This is an algebraic
statement about the pair's generators; it says nothing about where zeros lie. Next target: the finite
Foster sum `flux_eq_tankSum` as a `contactForm` over a population of pair faces.

## 8. Using the picture in a design

[project-postulate] Before implementing an operation on the helical pair interaction, state:

1. **Phase and carry.** Which phases close, at what period, and where the winding is retained
   (`RationalPhase`, `Odometer`, a tower level). A phase-only chart can forget the nontrivial extension carried by its lift.
2. **Address.** The local rate relation and its sign/stationary cases, positive lock address when
   applicable, tolerance/horizon and any separate finite search bound; prove closure if used.
3. **Conserved faces.** The represented material block, class functions preserved by frame carriage
   (trace sequence, transfer determinant), and placement hypotheses. Material learning may
   change these faces; functionality still uses the source/receiver descent equations.
4. **Cell holonomy and retained class.** The cells of the incidence complex, the flux each
   reads, and any harmonic class retained by those receivers; state other future separators too.
5. **Tube reading.** Whether a passage is consumed as a map or as a pairing, its reflection at
   the boundary and its clock.
6. **Continuation.** The level the object lifts from, the condition under which the lift is
   unique and the fibre retained when it is not.

Each Rust packet lands with the Lean statement of the law it adds under the matching
`Framework` entry point, or names the obligation it leaves in #62.


## 9. Finite solenoidal charts and their physical consumer

[definition; implemented-exact] `geometry::solenoid::{FiniteSolenoidalTower,SolenoidalChart}`
(retired at [`d5ed4adc1`](https://github.com/brandonrdug/holonics/blob/d5ed4adc1/crates/holonics/src/geometry/solenoid.rs)) joined the October library's `Tower`/`CompatibleSection` restriction law to the longitudinal carry.
The caller declares positive moduli `N_i | N_(i+1)`, a normalized rational phase `s`, signed
winding `w`, and compatible transverse residues `z_i`. The circle face is
`theta_i=(s+z_i)/N_i`. Advance by `a` uses `c=floor(s+a)` and publishes
`(s+a-c, w+c, z_i+c mod N_i)`. Restriction commutes with addition and advance; the current
also keeps the longitudinal lift `w+s`. Equal finite faces do not erase different windings.
A supplied finer continuation must restrict to the retained section; it is not guessed.
Negative motion uses Euclidean floor rather than truncation. The finite chart contains no
occurrence archive. Its Rust controls checked these equations and genuine incompatible inputs.
Lean `Geometry/SolenoidChart` (November 18) proves the joined operator: `lift_advance` (the lift
`w+s` advances by `a`), `advance_advance` (an action of the rationals), `charge_advance` (`z-w` is
kept), `restrict_advance` and `restrict_add` (restriction commutes with advance and addition),
`Compatible.advance`, `face_returns_iff` (the face `(s,z)` returns exactly when `a` is a whole
multiple of `N`, with `w` advanced by it) and `same_face_different_winding`.

[proved-standard] The additive universal solenoid uses all positive moduli indexed by
**divisibility**: for `m|n`, `[x]_(nZ)` maps to `[x]_(mZ)`. In unit-circle coordinates this is
the degree-`n/m` covering. Its character group is the discrete additive group `Q`.
A single prime-power chain instead has character group `Z[1/p]`; arbitrary unbounded moduli
do not imply divisibility-cofinality. An actual inverse limit needs the unbounded compatible
family and real-circle completion that this finite rational implementation does not supply
([Burgos–Verjovsky, §2](https://arxiv.org/html/1603.05676v4)). The finite implementation is a
chart with a retained longitudinal lift, not an implementation of the completed compact group.

[proved-derived] The natural translation flow on that full additive solenoid has no nonzero
return period: return at time `t` means `t in nZ` for every positive integer `n`; the level
`n=1` makes `t` integral, and choosing `n>|t|` forces `t=0` (Lean `Geometry/SolenoidChart`:
`no_return_of_unbounded` and `flow_eq_self_iff`, over the reals for any unbounded set of moduli,
a prime-power chain included; atlas `solenoid.no-return-period`). Thus `log(p)` is not a primitive
closed-orbit period of this particular flow. Prime-power terms in an explicit formula require
a different specified carrier/action, archimedean and pole terms, and convergence conditions.
The noncommutative adele-class trace constructions are substantial existing mathematics;
they are not supplied by an arbitrary finite rotor ([Connes](https://arxiv.org/abs/math/9811068),
[Connes–Consani–Marcolli](https://arxiv.org/abs/math/0703392)).

[interpretation] The surface counterpart is a lamination with leafwise Riemann-surface
structure. For a chosen torsion-free cocompact Fuchsian group `Gamma`, the universal
hyperbolic solenoid uses `(H x Gamma_hat)/Gamma` with the **full** profinite completion and
its actual diagonal action. `SL(2,Z_hat)` describes a congruence completion, and the modular
base has cusps; those are not automatically the closed-surface universal object
([Šarić, §2](https://msp.org/pjm/2007/233-1/pjm-v233-n1-p09-s.pdf)). Identifying an HNN
parametron with a branched sheet additionally owes the covering/branch map, holomorphic
charts and compatible transition maps. LC coefficients alone do not construct them.

[definition; implemented-exact] `physics::solenoidal::flow::SolenoidalWave` is an executing
consumer. Its retained current is the finite chart plus the existing `WaveChain` state.
The caller supplies turns per physical time. Each actual wave tick advances the chart by
`rate*tick`, returns the existing energy balance, and publishes both successors only
when both succeed. A source/chart refusal leaves both unchanged. The constructor checks the
**strict** condition `tick^2 * courant_bound < 4`, rather than silently using the existing
non-strict convenience predicate. Transverse restriction preserves the physical state and
commutes with the actual dissipative wave tick. The wave law, storage, source power and heat
remain owned by `physics::wave`; no LC mode certificate substitutes for its evolution.
The exterior `solenoidal_wave` example runs these operators and reports every balance in rationals.

[definition; implemented-exact] `physics::solenoidal::{ContactReading,LcMode,ReflectedPair}`
consumes the existing contact, port and parametron owners. A contact return carries slip,
its actual resistive bond, dissipated power, both kernels and definiteness on attainable
slips. The bond's power is checked to be the negative dissipated power. Zero power is
material silence; no-slip is checked separately. A declared rational reflected pair has
power `(2*sigma-1)^2`; a positive Foster LC certificate requires `sigma=1/2` **and**
`gamma!=0`, and yields `L=2/gamma^2`, `C=1/2`, `omega_squared=gamma^2`. The constructor
accepts no assertion that these coordinates are zeros of a function. Existing Lean
`ZeroPairLock`/`FosterTanks` prove the scoped algebra, not the location of actual zeros.
The equal-angular reflection and the analytic `rho -> 1-rho` pairing need their conjugation
symmetry map before they are identified.

[formal-checked] Simultaneous primitive ring ticks close at their LCM, and the product is the
closing length exactly when the positive periods are pairwise coprime (Lean
`Geometry/RingClosure`: `nsmul_diag_eq_zero_iff`, `closing_eq_prod_iff`,
`zmultiples_diag_eq_top_iff`; atlas `lock.rings-close-at-lcm`). For `[7,11,33]` the LCM is
`231`, whereas the product is `2541`; `11` divides `33`, so these periods are not pairwise
coprime. The same three rings chained by carries return only at the product
(`digits_eq_iff`, `cascade_231_2541`): the two numbers belong to the two tick laws, and the
residue word and the digit word separate the same counts exactly when the periods are pairwise
coprime (`same_reading_iff`).

[conditional] An HNN's carried clock cascade
must be read through its actual tick/carry law rather than ticking every ring once per cell.
A mounted pump does not by itself certify attraction, stable lock or invariance across cuts:
consume its executed monodromy/Floquet bound and nonlinear lock domain. Linear pump
reflections and affine point half-turns are different representations. Fluid interpretation
additionally owes its velocity/pressure/divergence, viscous/thermal balance and time advance;
classical circulation is not universally quantized. The local joins above are
subclaims used to build that bridge, not substitutes for these missing maps.

[definition; implemented-exact] `ratio::places::PlaceReading::of` is the executable arithmetic
place receiver from §7's `PlaceLedger`. It consumes the existing integer factorizer and returns
the sign, ascending prime valuation series, rational factors `p^(-v_p(x))`, and `|x|`.
Its constructor checks both signed reconstruction from the finite factors and the
product-one identity before returning. Zero and raw zero denominators are typed refusals;
valid raw ratios are normalized. Factoring cost remains operand-dependent trial division
owned by `ratio::surprisal`, not a new constant-cost or probabilistic owner. The wave example
reads its actual declared longitudinal step through this receiver; the arithmetic identity
is reported separately from the wave's own physical energy balance. No physical conservation
law is inferred from product-one.


## 10. Actual HNN clock faces and plural holding contacts

[definition; implemented-exact, combined acceptance pending] `geometry::solenoid::field`
(retired at [`d5ed4adc1`](https://github.com/brandonrdug/holonics/blob/d5ed4adc1/crates/holonics/src/geometry/solenoid/field.rs)) read the October `Field`, `Current::step` and `Odometer`. Only the ordered Lock rings enter
its mixed-radix face; Own rings remain individual leaves. For radices `r_i`, the Lock modulus
is their product, and class increment is derived from the actual field fits and native carry
law. It is not an independent simultaneous-tick model and its modulus is not an LCM.
The retained signed lift distinguishes equal finite faces with different windings.
Refinement reads a declared finite face restriction; a new fine declaration cannot guess
missing historical winding. Character phases are rational turns on this finite group.
No infinite solenoid, real-circle completion or general continuation theorem is inferred.

[definition; implemented-exact, combined acceptance pending] `receiver::coupling` reads two
supplied cell strands: `lambda` is the longest order-consistent equal-cell coupling and
`F_star=|H|+|T|-2*lambda`. Prefix and suffix recurrences keep every optimal contact and
maximal contiguous diagonal plateau. Their union can contain crossing alternatives, so it
is never presented as one selected alignment. Actual supplied `LockPhase` paths annotate
plateaus with mixed-radix differences, signed lifts, whole windings and both carry series.
A constant plateau phase follows from matching successive native increments; no content
identity follows from phase alone. Equal multisets with the same key cancel at the terminal
group sum, while intermediate plateaus can have nonzero differences. In particular `[a,b]`
and `[b,a]` have terminal difference zero but their contact on `a` can read `-A(b)`.
The optimal-contact/phase join remains a Lean obligation in #62.

The listener's `--diagnostic-solenoidal-lock` reads actual currents before each emitted class
and at the accepted terminal section. It is off by default. A change of field declaration
returns a typed unavailable reading; it never substitutes a guessed key or zero origin.
Targets enter this acceptance receiver after the release. They do not condition prediction,
locating keys or deposition. Historical logs lacking actual anchor currents admit class
coupling reads but do not establish either strand's absolute winding or phase path.

[definition; implemented-exact, combined acceptance pending] `geometry::solenoid::pump`
(retired at [`d5ed4adc1`](https://github.com/brandonrdug/holonics/blob/d5ed4adc1/crates/holonics/src/geometry/solenoid/pump.rs)) read the October `ResonatorOperands` and displacement through `ring::sheets`. Each node
returns its own half-turn bit and projection; zero in-phase projection keeps both fibre
digits unresolved. A common instantaneous sheet is reported only when all node projections
are nonzero and agree. Absent or zero-strength pump leaves the base clock alone. The actual
standing, saturated pump has period-one fixed sheets: a two-element fibre over the clock is
not evidence of a subharmonic orbit or a new carried cover digit. Scheduled-axis readings
need an actual schedule witness. Stable locking requires the existing nonlinear ball,
Floquet and executed tube certificates, rather than a mounted-pump flag.


## 11. Source precision and the actual represented move

[definition; implemented component law] The normal epoch already retains
`R=B-WH`. With fresh gain `gamma`, the recurrence is `H+=H+F`,
`R*=R+gamma*G`, `D=R* S^-1`, `W+=W+P`, `R+=R*-P H+`. Thus
`W+ H+ + R+ = W H+ + R + gamma G`. Another displacement accumulator would count
unapplied news twice. A fixed source lattice can nevertheless erase every material move:
with scalar `g=2^-15`, `H_n=n+1`, `R_n=n*g`, the Jacobi direction remains below `g`
while the lattice is `2^-11`. Retaining news alone does not cure that representation.

For a SourcePort with admitted positive fresh gain and nonzero dyadic direction, choose
`L+ = min { l>=L : 2^l max|D_ij| >= 1 }`, then
`P_ij=trunc_toward_zero(2^L+ D_ij)*2^-L+`. One bit-length calculation derives the
refinement. It never coarsens, changes the source clock or releases a residual. Zero fresh
gain holds source material; cancellation, absent support, budget and admission refusals
remain possible. Source row factors must be dyadic. Receiving and contrast keep their
existing projection until their own crossing law is supplied.

[proved-derived, scoped algebra] Componentwise `sign(P)=sign(D)` where nonzero and
`|P|<=|D|` give `<P,R*> >= sum_j S_j P_ij^2`. The same Jacobi/Gershgorin bound gives
`tr(P H+ P^T) <= sum_j S_j P_ij^2`, so the normal quadratic fall is at least half
that positive sum. This statement concerns the normal objective. It does not certify
current comparison descent when retained `R` differs from the fresh covector.

Every nonzero represented normal move would need admission using its actual `P` as a unit ray. Producing samples supply its actual
alignment and feature moves; receiving retains its odometer and partition defects. The
existing shared tightened reader enforces curvature, joint triangle and executed pump tube
bounds. Fresh `G S^-1` certification alone cannot authorize a different carried move.
All candidates stage before publication, and any failure leaves the live resident intact.
The current bounded implementation admits only a receiving-map move on the fixed actual
feature trajectory, with every upstream represented SourcePort/Contrast move and every
physical factor displacement zero. Reach, chart and tube records do not authenticate an
affine executed source transport: chart splits/carry feedback and loaded dynamics can have
nonzero second variation. Source-only, contrast and mixed source/readout moves therefore
refuse before any publication, including any source refinement. They need an actual affine
executed-transport witness or a full second-variation bound; no default `J=0` is supplied.
The existing shared Gauss–Newton bound omits `grad(loss) dot y_second` and remains a necessary
proposal bound on those routes. A normal quadratic fall does not fill that gap. The signed
source precision and cold-opening operators above are component laws, not a claim that the
closed source-learning route is now admitted. The implementation also refuses physical
nonlinear factor moves whose rounded or backtracked ray has not been joined to that check. Refinement also refuses a
same-locus pair remainder outside the finer half-cell; silently moving its pair factor
would need that additional ray certificate. These are explicit remaining consumer joins.

`ContinuingState::from_text(text, budget)` requires the caller's declared read budget.
All law readers share it: grouped exponents/integers and derived dense maps are admitted
before materialization, and noncanonical zero/reducible words are rejected before a large
denominator can be constructed. This logical bit/read-view budget is separate from process
RSS. Every saved active lattice is checked against its actual founding declaration and budget
before material placement, including sources without an adaptive epoch; lattice plus clock
precision is checked before its shift too. There is no unbounded reader fallback.

The active SourcePort lattice, its normal map lattice and checkpoint v3 must agree. The
checkpoint retains the active exponent and the whole `W/H/R`, checks the founding lower bound
and dyadic shape, and accepts no old epoch decoder. Census charges the precision metadata;
allocation and total state budget are checked before publication. CUDA publishes the map at
the admitted active exponent while unchanged pair factors keep their own exponents.
Material coordinates still use signed i64: a width refusal happens before a large shift or
acknowledgement, with no host fallback or rounding back to the old grid. Wider auxiliary
arithmetic is not a wider material carrier. General formal proof of the refinement, actual
ray composition, finite-budget limitations and full backend continuation remains in #62.

### Finite comparison consumer and local research boundary (October 20)

The observed grouped epoch now stages its actual SourcePort/Contrast candidate and probes the
same batch from the immutable opening, with the original target phases and a prequential tree
rebuilt from the opening tree. Negative joint class-plus-phase change admits, equality
is neutral, and a mathematical refusal restages receiving only. Physical-factor
displacements still refuse; an executor fault remains a fault. The probe is transient inside
the transaction. Direct normal close still needs its once-linear receiving witness.

The exterior `solenoidal_alpha` consumer (the October harness, retired with the examples at
[`8a77b7755`](https://github.com/brandonrdug/holonics/tree/8a77b7755/crates/holonics/examples/solenoidal_alpha)) used the existing ArrivalContext per-cell finite
comparison law for all cells, preserving ordinary continuation at arbitrary source cuts. It
reports that law's actual strict/neutral receipts and halving count separately from the new
grouped probe. Its unplaced closing-crib codec joins the complete native ContinuingState for
cold restart; source provenance is exterior metadata. Neither corpus ingestion nor a query
reading establishes semantic research answers.


### Native rational normal statistics (bounded CODE owner)

The explicit native receiving policy separates numerical denominators from semantic
phase rows while preserving the map lattice and represented-delta news identity.
Its owner is `hnn/constitution/epoch/rational.rs`; its scoped evidence and incomplete
connected qualification are recorded in
[Native rational moments keep phase and represented news](https://github.com/brandonrdug/holonics/blob/fd10fe83/research/records/2026-10-22_NATIVE_RATIONAL_MOMENTS_KEEP_PHASE_AND_REPRESENTED_NEWS.md).
The legacy grouped carrier and device admission remain separate.

The subsequent [working-set and port-reference record](https://github.com/brandonrdug/holonics/blob/fd10fe83/research/records/2026-10-22_NATIVE_RATIONAL_WORKING_SET_AND_PORT_REFERENCE_BOUNDARY.md)
qualifies real width-six cold arithmetic without changing the caps. Its single
connected control reaches a distinct continuation guard: a retained Word carry's
reference versus the actual-ingress-advanced Current. That join remains unfinished;
reference transmission belongs to the carried opening owner, not a scalar R guard.

The [original-final-Word publication record](https://github.com/brandonrdug/holonics/blob/fd10fe83/research/records/2026-10-22_NATIVE_R_PUBLISHES_AT_THE_ORIGINAL_FINAL_WORD.md)
places the R-only update before final source ingress, retaining the original Word,
carry, prepared cut and lag. Its first R publication passes. The subsequently found
legacy Gram-lattice cold mismatch has a scoped compile-checked correction; full
post-R cold/contact/next-R/source30/frozen execution remains unqualified.

[measured; October 22] Native rational receiving cold continuity now passes first R and a genuine new contact; the next control-coordinate bound remains unresolved. [Scoped control and its limits](https://github.com/brandonrdug/holonics/blob/fd10fe83/research/records/2026-10-22_NATIVE_RATIONAL_COLD_CONTINUES_TO_A_NEW_CONTACT.md).

[measured; October 22] An authentic native M/context/source packet separates physical work from numerical coordinate extent: the source12 control needs 1,803 bits while the work (≈1.7502) is below 65,536. [Control refusal and joined carrier obligation](https://github.com/brandonrdug/holonics/blob/fd10fe83/research/records/2026-10-22_NATIVE_CONTROL_REFUSAL_IS_REPRESENTATION_GROWTH.md).


The [represented native contact record](https://github.com/brandonrdug/holonics/blob/fd10fe83/research/records/2026-10-22_REPRESENTED_NATIVE_CONTACT_FIRST_VARIATION.md) separates a physical-reference material first variation at the original held opening from differentiation of chart selection or a finite represented score claim. Both actual/fresh paths, component radii, original return and reverse-rounding discrepancy stay source-bound. The connected control passed first R/cold but refused its fresh contact bound; the later component-radius source is data-qualified only, and native contact/next-R/close/frozen/card readiness remains open.
