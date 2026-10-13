# The hourglass: a pinch is a Ratio's nonunit fibre, and the Kasner circle reads its shear on the `j`-line

**Date.** October 9. **Issues.** #62, #63, #32, #73. **Grade.** Each claim carries its own grade.
The repaired `Geometry/KasnerShear`, `Objects/RatioRiccati` and `Objects/RatioRiccatiFlow` owners and independent importers passed at exact source `a52b80f296c0b77f70e384b7ee9817eeb0032c58` (63 distinct selected declarations, standard axioms). The unchanged `Mathematics/Comma` owner and five-selector importer passed at predecessor `b9b58c41b8bfd7ae526eb424d3f729c48ab56062`. These source-bound historical receipts and original failures are preserved in `receipts/2026-10-09-lean-source-checks/`; the scoped canonical join passed. Of the 54 local imported source files, 51 match byte-for-byte, two have documentation-only edits, and only the staged `HigherDifferenceTransport` proof repair changes Lean code. The rational identity script is finite consistency evidence, not a polynomial proof: it certifies neither distinct valid points nor degree bounds.
The physics of §5 and §6 is recovered from its primary sources and graded as such; §9 is an
interpretation.

## 1. The lens

Brandon, October 9: a singularity is an hourglass, a pinch or squeeze, read from its interior as
convergence; black-hole and Navier–Stokes singularities belong together, with the complex
Navier–Stokes ideas paired in; and the notation should be formalized from the composition of
stories and music, with Epime. This continues two records of the same day: the
[singularity record](2026-10-09_A_SINGULARITY_IS_READ_BY_ITS_RECEIVERS_CLOCKS_AND_MARKS_THE_EPOCHS_THAT_ACCUMULATE_AT_IT.md)
(a singular aeon A11 is a relation between receivers' clocks, and a diverging clock's epochs
accumulate at the singular time) and the
[song record](2026-10-09_A_SONG_IS_HOLONS_PER_EPOCH_JOINED_INTO_A_HOLARCHY_OF_ITS_AEONS.md)
(overture, ballads and coda read on existing objects). This record supplies the formal joins those
two left owed, and corrects the conflations an earlier draft made (§10).

[definition; agent-inferred] **The hourglass in the objects.** Two cones meeting at a waist: the
null cone of a quadratic form, on which a Swing's generator neither turns nor boosts (§4), and the
pinch at the waist, where a Ratio's denominator reaches its nonunit fibre while the undivided pair
stays regular (§2). Which receiver reads the waist as singular is part of the singularity (the
singularity record, §3).

## 2. The pinch is a Ratio's nonunit fibre

[proved-standard; derivation] For `ẋ = c x²` retain the undivided pair `(p : q)` with `ṗ = 0`,
`q̇ = −c p`. Wherever `q ≠ 0` the face `x = p/q` solves the Riccati equation; the pair itself is a
linear flow, regular for all finite time. The face diverges where `q` reaches `0`; the carrier does
not. More generally `ẋ = a x² + b x + c` lifts to `ṗ = b p + c q`, `q̇ = −a p`. Projectively
`[p : 0]` is infinity for `p ≠ 0`, not the value `p`: a receiver that wants `p` at the pinch reads
the pair, not the face. This is the [Ratio](../../docs/ELEMENTARY_OBJECTS.md#9-ratio)'s inversion
with its nonunit fibre, kept as data rather than deleted.

[proved-standard] For matrices, `B = Ẏ Y⁻¹` obeys `Ḃ + B² = Ÿ Y⁻¹`; the two logarithmic
derivatives are conjugate, `Ẏ Y⁻¹ = Y (Y⁻¹ Ẏ) Y⁻¹`, equal only when they commute with `Y`, and
neither is `d(log Y)/dt` without commutation. A finite-time caustic of `B` needs `Y` to reach a
singular matrix with `Y, Ẏ` bounded, under its actual forcing: the pressure Hessian and viscous
term for a fluid (`D_t A = −A² − Hess p + νΔA`), the curvature for a Jacobi field. The common
interface is the matrix Riccati law with that forcing, never a scalar slogan.

- Existing owners: `coupling.riccati-passage` (`Geometry/Navigation.riccatiPassage`, the bounded
  Möbius step `R_h(x) = (x + hT)/(1 + hx)` with `det = 1 − h²T`); `motion.quadratic-three-kinds`
  (`Geometry/Motion`, §10).
- **Historical focused kernel/importer pass at exact `a52b80f…`; proposed canonical joined importer passed (#62):** the lifted Riccati relation at the Ratio owner: a pair
  flow `(ṗ, q̇)` linear in `(p, q)` whose face solves the Riccati equation off `q = 0`
  (`RatioRiccati.hasDerivAt_div_riccati`), with the nonunit fibre returned at `q = 0` (the
  reciprocal chart `ẏ = −(c y² + b y + a)`, `hasDerivAt_reciprocal_pinch`; the scale the face
  forgets and the crossing rate reads, `pinch_reads_scale`; the log chart's refusal,
  `logFibre_empty_at_pinch`), the pole of `ẋ = k x²` as the face of a determinant-one shear
  (`pole_time`, `pole_passage_group`), `riccatiPassage` as the face of the first-order pair passage
  (`riccatiPassage_eq_face`), and entire solutions through every nonzero pair
  (`RatioRiccatiFlow.exists_global_solution`). Atlas rows `ratio.riccati-lift`,
  `ratio.riccati-pinch`. The pole's residue `−1/a` as a limit is not proved.

## 3. Restricted Euler: an elliptic chart, its cusp and its pole

[proved-derived; historical focused receipt, canonical joined importer passed] A traceless rate evolving by `Ȧ = −A² + (tr A²/3)·1` carries
`Q = −tr(A²)/2`, `R = −det A` by `Q̇ = −3R`, `Ṙ = (2/3)Q²`, and conserves
`D = Q³ + (27/4)R²` (`KasnerShear.reDiscriminant_hasDerivAt`). With `x = −Q/3`, `y = R`:

```text
y² = 4x³ + 4D/27,     ẋ = y,     ẏ = 6x²                     (re_weierstrass)
```

a Weierstrass chart with `g₂ = 0`, so `j = 0` wherever `D ≠ 0`. `D = 0` is its cusp, the
repeated-eigenvalue branch `Q = −3λ²`, `R = 2λ³`, which the flow keeps with `λ̇ = λ²`
(`re_repeated_branch`). The chart is an algebraic bridge to the elliptic-curve lane, not a BSD
result. A repeated eigenvalue does not make a rate diagonalizable, and `Q = R = 0` admits nilpotent
rates. Primary source: Cantwell (1992), [DOI 10.1063/1.858295](https://doi.org/10.1063/1.858295).

[proved-standard; historical focused receipt, canonical joined importer passed] For `λ₀ > 0`, `λ(t) = λ₀/(1 − λ₀t)` solves `λ̇ = λ²` with a pole at
`T = 1/λ₀` (`pole_hasDerivAt`), and the rescaled face `(T − t)λ = 1` is constant
(`pole_rescaled_face`). In the receiver clock `τ = −log(T − t)` the rate reads `λ = e^τ`, without
bound: the singular aeon A11 for the rate receiver, regular for the rescaled one. Its exact linear
fluid realization is `A = λ·diag(1, 1, −2)`, `F = diag(f, f, f⁻²)`, `f = (1 − λ₀t)⁻¹`, with
`det F = 1` at every regular time: two singular values diverge and one collapses, so there is no
bounded singular-matrix endpoint, and the flow (zero vorticity, spatially linear) is outside the
finite-energy BKM hypotheses. Navier–Stokes claims consume the repository's own continuation owners
(`ns.bkm-continuation`, `ns.rescaling-clock`, `ns.rescaling-endpoint-maximality`).

## 4. The two cones: the Swing's null generator and the Kasner circle on the `j`-line

[proved-standard; formal-checked, existing owner] A traceless `2 × 2` generator `X` satisfies
`X² = −det(X)·1`, and its quadratic form classifies the Swing's three kinds: a turn (`det X > 0`), a
boost (`det X < 0`) and free fall (`det X = 0`). On the null cone `X² = 0` and the exact steps
`1 + sX` compose additively (`Motion.quadraticGenerator_sq`, `quadratic_fall`): a null generator is
a shear group of determinant one, never a singular evolution. In the chart `X = aH + yK + zJ`
(`H = diag(1, −1)`, `K = [[0, 1], [1, 0]]`, `J = [[0, −1], [1, 0]]`) the form is
`−det X = a² + y² − z²`. This algebraic classification is distinct from the Iwasawa factorization
(`Motion.iwasawa`); an elliptic step of irrational angle is not periodic.

[proved-standard] The Kasner exponents satisfy `Σp = 1`, `Σp² = 1`, hence the DeWitt null
condition `Σp² − (Σp)² = 0`: in log-scale velocity space the isotropic direction is timelike and
the shear directions spacelike.

[proved-derived; historical focused receipt, canonical joined importer passed] **The Kasner circle modulo axis relabelling is the Legendre
`j`-line, and the normalized shear's restricted-Euler invariant is affine in `1/j`.** Parametrize
`p = (−u, u + 1, u(u + 1))/d`, `d = u² + u + 1`, and read the shear `s = p − 1/3` (so `Q = −1/3`
on the whole circle, `kasner_shear_Q`). With `λ = −u` and the Legendre `j` that
`Geometry/EggModular` already owns (`egg.legendre-j`):

```text
(p₁ − p₂)(p₂ − p₃)(p₃ − p₁) = u(u + 1)(u + 2)(u − 1)(2u + 1)/d³          (kasner_vandermonde)
D(−1/3, R) = −¼ · (that)²                                                (kasner_discriminant)
j(−u) · (27R + 2) = 6912 = 2⁸·3³,   so  R = 256/j − 2/27,  D = −256 (j − 1728)/j²
                                                                         (kasner_legendreJ)
```

The six anharmonic maps of `λ` permute the exponents (`u ↦ 1/u` exchanges `p₂, p₃`; `u ↦ −1 − u`
exchanges `p₁, p₂`; `kasner_inv`, `kasner_reflect`), which is why `j` is the relabelling-invariant
coordinate. Over the reals `j ≥ 1728`, so `D ≤ 0` (three real exponents) and `|R| ≤ 2/27`. The
repeated-exponent points are the two ends: LRS (`u = 1, −2, −1/2`; `j = 1728`, the harmonic points
where `j − 1728` vanishes; `R = 2/27`) and Taub (`u = 0, −1, ∞`; `j = ∞`, the cusps; `R = −2/27`)
(`kasner_LRS_taub`). `R = 0` is `j = 3456 = 2·1728`, where `D = −1/27` is least.

[definition] **The two dynamics are not identified.** Restricted Euler moves `Q`; Kasner holds
`Q = −1/3`. The join is the shared invariant `R` of one normalized shear, read by both, and the
restricted-Euler curve (`j = 0`) is a different elliptic curve from the Legendre curve whose `j`
coordinatizes the Kasner circle: the identity ties the parameter `R` of one to the `j` of the other.

[proved-standard; source-recovered] **Orientation.** For expansion, the LRS shear
`s = (−2/3, 1/3, 1/3)` has `R > 0` and Taub `p = (1, 0, 0)` has `R < 0`; a crunch reverses both
signs. So the positive forward restricted-Euler pole branch (`R = 2λ³ > 0`, two stretching
directions and one collapsing) has the normalized shape of a Taub crunch, not of Schwarzschild's
LRS crunch. Flat Taub (Milne) has a coordinate waist without curvature divergence.

[open] **The BKL chain.** The era map relates to Gauss continued-fraction digits only through
Einstein dynamics → asymptotic hard-wall billiard → symmetry quotient and unfolding → modular
geodesic coding → return map, and the full flow carries the natural extension, the permutation and
orientation data and a suspension roof. `kasner_legendreJ` supplies the symmetry-quotient step's
exact coordinate. Accumulation of epochs in finite proper time needs a summable roof (or an
equivalent logarithmic-time growth law), which no symbolic word supplies. Sources:
Damour–Henneaux–Nicolai [hep-th/0212256](https://arxiv.org/abs/hep-th/0212256) §5.2;
[arXiv:1011.5797](https://arxiv.org/abs/1011.5797); Series
[DOI 10.1112/jlms/s2-31.1.69](https://doi.org/10.1112/jlms/s2-31.1.69).

## 5. Focusing and the Kruskal clock

[proved-standard; source-recovered] Null Raychaudhuri for a twist-free congruence,
`θ̇ = −θ²/2 − σ² − R_kk`, focuses under null convergence; in the shear-free vacuum case `x = −θ/2`
obeys `ẋ = x²`, the scalar pinch of §2, with the square root of the area following the affine
denominator. Flat spacetime already has caustics. Penrose's theorem adds global hypotheses and
concludes null geodesic incompleteness, not curvature divergence
([DOI 10.1103/PhysRevLett.14.57](https://doi.org/10.1103/PhysRevLett.14.57)).

[proved-standard; existing owner] In Kruskal exterior coordinates `t = 2M log(−V/U)`, and time
translation by `Δ` is the boost `(U, V) ↦ (e^(−Δ/4M) U, e^(Δ/4M) V)`: the log-ratio clock of an
undivided pair, exact (`Physics/Spacetime/Boost.boost`, `boost_interval`, `clockReading_boost`). A
fixed nonzero `UV` orbit never reaches `(0, 0)`. On the future horizon `U → 0` with `V` finite, the
exterior clock diverges; at the bifurcation sphere, with both to zero at fixed ratio, it stays
finite. Curvature `48M²/r⁶` is singular at `r = 0`, not at the horizon
([DOI 10.1103/PhysRev.119.1743](https://doi.org/10.1103/PhysRev.119.1743)). Euclidean continuation
turns the boost into a turn and smooth-tip regularity fixes the period `2π/κ = 8πM`; Euclidean
Schwarzschild (Gaussian curvature `2M/r³` on its radial-time section, topology `ℝ² × S²`) is not the
Hamilton cigar (`2 sech²ρ` normalized), though both cap smoothly
([DOI 10.1103/PhysRevD.15.2752](https://doi.org/10.1103/PhysRevD.15.2752),
[DOI 10.1103/PhysRevD.44.314](https://doi.org/10.1103/PhysRevD.44.314)). The Smith chart
(`Geometry/Horizon`) is a chart of the half-plane, not an identification of these metrics.

## 6. Complex Navier–Stokes: Li–Sinai's support, and the Newman–Burgers bridge

[proved-standard; deduced from the source] Li–Sinai's initial Fourier support lies in a strict
additive half-space; the heat and Leray multipliers preserve support and convolution adds it, so
the support stays one-sided at every regular time and never meets its negative. Bilinear Parseval
then gives `∫ u·u = 0` and `∫ ∇u·∇u = 0`: for `u = a + ib`, `‖a‖² = ‖b‖²` and `⟨a, b⟩ = 0`. The
support law, not nullness of the initial energy, is the invariant; divergent norms at blow-up are
not evaluated as a difference of infinities ([Li–Sinai, §§2 and 7](https://ems.press/content/serial-article-files/31623)).
A Li–Sinai field need not carry conjugate spatial singularities; Schwarz reflection is an extra
real-slice symmetry.

[counterexample] In infinite dimension positive definiteness does not bound the norm:
`q(x) = Σ |x_j|²/j²` with `x_n = n e_n` keeps `q = 1` while `‖x_n‖ → ∞`. Coercivity is what makes a
bounded quadratic reading force the normalized state toward the null cone.

[proved-derived; checked exactly on jets] With Newman's convention `H_t = −H_zz`, wherever `H ≠ 0`,
`v = 2∂_z log H` satisfies `v_t + v v_z = −v_zz`: the zeros of the entire `H` are the poles of the
Burgers field, and a zero collision is a multiple zero of `H`, not a singularity of `H`
([Rodgers–Tao, §4](https://arxiv.org/abs/1801.05914)). The repository's own heat clock runs forward
with `u = −2G_s/G` (`rh.complex-burgers-source`), and its reflected-quartet control
(`rh.burgers-quartet-control`) shows that the Burgers law with its symmetries cannot alone place the
zeros: the sign of the clock is explicit data. **Open:** a Navier–Stokes ↔ Newman intertwining map
with its source kernel, forcing, clocks and receiver; none is claimed.

## 7. Composition: the affine residual, the modular quotient and the word's tail

[proved-standard; formal-checked, existing owner] A linear wave passage with carrier and residual
acts by `x ↦ Px + r`, and passages compose as `(P₂, r₂)∘(P₁, r₁) = (P₂P₁, P₂r₁ + r₂)`
(`Motion.move_comp`; `motion.affine-move-pivot`). Residuals may cancel by interference; phase and
provenance are retained only where an admitted future distinguishes them (the retention law), never
as an event ledger. A state-dependent passage composes through its actual intermediate state.

[definition] **The modular quotient is earned, not assumed.** A passage word projects to
`PSL(2, ℤ)` only where `S² = (ST)³ = 1` holds on the retained physical and receiver state;
otherwise the lift stays. The central extension through `B₃` (the trefoil's group) keeps the full
turn as central data, and choosing a section introduces a 2-cocycle, so lifted windings do not add
as independently chosen integers (Ghys,
[Knots and dynamics](https://perso.ens-lyon.fr/ghys/articles/knotsdynamics.pdf)). A spin chart is a
declared representation, `U(β) = [[cos(β/2), −sin(β/2)], [sin(β/2), cos(β/2)]]`, `U(π) = S`,
`U(2π) = −1`; an arbitrary modular move is not thereby a physical spin operation.

[proved-standard; formal-checked, existing owner] Continued-fraction steps are
`A(a) = [[a, 1], [1, 0]] = Tᵃ E`, `det = −1`, acting by `x ↦ a + 1/x` (`lock.continued-fraction-word`,
`Geometry/Farey`); `TᵃS` acts by `a − 1/x` and is another convention. The convergent product
carries the exact tail
`α − p_n/q_n = (−1)ⁿ/(q_n(q_n α_next + q_(n−1)))`, the receiver's unresolved fibre; a stop reads the
actual approximation against a declared denominator or grain budget. Quadratic irrationals are
eventually periodic (purely periodic only when reduced: `α > 1` with conjugate in `(−1, 0)`). Digit
count, digit sum and encoded length are three readings: `[0; N]` has denominator `N` and unary
length `N`. A hyperbolic step with eigenvalue ratio `K > 1` has `K + K⁻¹ + 2 = tr²/det`
(`Motion.multiplier_trace_det`), attracting projective derivative `1/K` away from the repelling
fixed point, and `log K = 2η` for eigenvalues `e^(±η)`.

[open] A word of `S` and `T` is not a story or a song. Its semantics needs the wave, phase,
receiver-conditioned relation and transported remainder of each step, then a faithful quotient and
an exact grain receipt (the recitation failure, lesson 2 of September 29).

## 8. Torus transport and the temperament kernel

[proved-standard; formal-checked, existing owner] On a torus a trajectory's winding transforms by
`v ↦ Av` and a wave covector by `k ↦ A⁻ᵀk`, and their pairing is covariant
(`HolonicTorusMonodromyReceiver.cyclePairing_covariant_of_inverseTranspose`). A covector `(p, q)`
has phase-level direction `(q, −p)`, not the same winding. A coprime `(p, q)` trajectory is an
embedded circle on the torus; calling it a knot in space needs the torus's embedding
(`Geometry/HolonicTorusKnots`); a noncoprime trajectory retraces.

[proved-derived; historical focused receipt, canonical joined importer passed] The twelve-tone val `v(x, y, z) = 12x + 19y + 28z` on monzos
`2ˣ3ʸ5ᶻ` tempers out the syntonic comma `(−4, 4, −1)`, the Pythagorean comma `(−19, 12, 0)` and the
diesis `(−7, 0, 3)` (`Comma.twelveVal_commas`). The first two are a basis of the kernel
(`twelveVal_kernel_basis`): their cross product is `(12, 19, 28)`, the val itself, whose entries are
coprime; the diesis is the Pythagorean comma less three syntonic commas. The fifth/third pitch map
`φ(a, b) = 7a + 4b mod 12` has kernel `{(12m + 4n, −n)}`, index `12` (`fifthThird_kernel`), because
`7` is a unit modulo `12`; its dual is the finite torus subgroup `H = {m(1, 4)/12}`, which the
candidate `Geometry/FiniteTorusSubgroupReceiver` (lane A of the
[Lean integration](https://github.com/brandonrdug/holonics/issues/62)) reads as a receiver's
annihilator. The temperament quotient and that receiver share this exact interface.

[proved-derived; historical focused receipt, canonical joined importer passed] `log₂ 3 = [1; 1, 1, 2, 2, 3, …]` with convergent denominators
`1, 1, 2, 5, 12, 41, 53, 306, 665, …`; its remainders are `3:2`, `4:3`, `9:8`, `256:243`,
`531441:524288`, and `9:8 = (256:243)²·(531441:524288)` (`tone_two_leimmas_comma`) places the digit
`2`: the tone against the leimma, not the comma. Exact power inequalities certify the prefix; a
decimal reading of the logarithm is not the certificate. The existing `Comma.timaeus_fourth` has
`(9:8)²(256:243) = 4:3`.

[proved-derived; historical focused receipt, canonical joined importer passed] **The comma pump is a cell holonomy.** Under the declared policy of
pure 5-limit triads that hold each common tone, the roots of `C–Am–Dm–G–C` move by `5:6`, `4:3`,
`4:3`, `2:3` modulo octaves, through `1, 5/6, 10/9, 40/27`, and return at `80:81`
(`comma_pump`), the inverse syntonic comma, monzo `(4, −4, 1)`. The loop closes in the tempered
quotient and not in its just lift; the chord names alone do not force the policy. This is a
concrete consumer for the cell-holonomy reading of a passage
([winding guide](../../docs/WINDING_CARRY_AND_PLACEMENT.md)); a general cocycle identification is
not proved. A two-against-three clock winding on an embedded torus is the `(2, 3)` trefoil, the
[egg record](2026-09-27_EGG_PACKING_THE_MOIRE_OF_TWO_HELICES_IS_A_TORUS_KNOT_AND_THE_TREFOIL_IS_THE_HALF_TURN_WITH_THE_THIRD_TURN.md)'s
anchor.

## 9. The notation, read on these objects

[interpretation; agent-inferred] Brandon's passage `[prelude, overture] → ballads → coda`
(the song record) reads on the joins above:
- **overture**, a surface wrapping an interior: a relatively complete region, whose boundary
  carries the opening's pair `(p : q)` undivided;
- **ballads**, dances, swings and spins: the Swing's three kinds, classified by the null cone of
  §4, composed as affine residual passages (§7) with their remainders carried;
- **coda**, the tail, pinch and squeeze: the waist of §2, where the face's denominator reaches its
  nonunit fibre while the pair stays regular, and where a diverging receiver's epochs accumulate
  (the singularity record, §3); the continued fraction's exact tail (§7) is its arithmetic chart,
  and the comma pump (§8) is a coda that returns displaced.

**Falsifier:** if a declared composition's passages, composed by `move_comp` with their carried
remainders, do not reproduce the receiver's reading at the coda (the residual is not the tail's
reading), this reading fails for that composition. The angular coordinates are the existing Motion and PhaseCarry readings stated in the song record: `θ` an exact unit turn point, `α` a positive boost multiplier, `u` shear, and `φ` the receiver's elapsed lift. Their physical consuming maps remain owed.

## 10. Corrections to the earlier draft

- `Ẏ Y⁻¹` and `Y⁻¹ Ẏ` are conjugate, not one derivative (§2).
- The restricted-Euler cusp `D = 0` is not the quadratic null cone; the bridge is
  `Q = −3λ², R = 2λ³` (§3, §4).
- The unscaled rate is not steady at the pole; the rescaled face is (§3).
- The positive forward restricted-Euler pole branch has a Taub-crunch shape, not LRS (§4).
- The fluid realization has no bounded singular-matrix endpoint (§3).
- `9:8` is two leimmas and a comma, not a comma relation (§8).

## 11. Obligations carried to #62

1. The check of the lifted Riccati relation at the Ratio owner, with its nonunit fibre at `q = 0`
   (§2): the constant-coefficient owners and independent importers passed at exact `a52b80f…`; the scoped canonical dependency join passed. The residue of a pole as a limit stays owed.
2. The matrix Riccati law with its actual forcing, for the fluid (pressure Hessian, viscosity) and
   the Jacobi field (curvature) (§2).
3. The BKL roof: a summable proper-time roof or logarithmic growth law for epoch accumulation (§4).
4. A Navier–Stokes ↔ Newman intertwiner with source kernel, forcing, clocks and receiver (§6).
5. The modular quotient's condition on retained state, and the section's 2-cocycle normalization
   (§7).
6. Consume the historical source-bound `Geometry/KasnerShear` and unchanged `Comma` receipts at the canonical join. The new HigherDifferenceTransport proof and SongPassage/moving-site joins passed their focused checks; no whole-library formal acceptance is inferred.

**Recorded failures checked.** An analogy recorded as an identity: restricted Euler and Kasner are
joined only through a shared invariant, the two elliptic curves are kept apart, and the two
Euclidean metrics are kept apart. Recitation counted as generation: no word is claimed to be a
song (§7). An authored routine standing in for learning: nothing here enters the HNN; these are
charts of the target laws. Floats: every reading is exact (`6912 = 2⁸·3³`, `80:81`, `2/27`).

## Scoped local integration check (October 13 UTC)

[formal-checked, scoped] The three changed owners and both actual NS source consumers passed, followed by the notation importer and the joined Kasner/Riccati/NS importer, with standard axioms. Historical repaired owner work was reused. Two preparation refusals (importer outside the source root; an omitted copied EggModular provider) remain in the [receipt](receipts/2026-10-13-notation-and-ratio-local-join/RECEIPT.json). No owner or passed importer was repeated and no deadline or memory limit was raised. This proves the stated mathematical charts and supplied-map composition, not a physical flux/cell or causal Holarchy map, retention, generation, forced matrix Riccati law, real-valued complex-coefficient flow, BKL/BSD/NS completion, or a new full Framework/device grade.
