# Every executing medium implements the one Holon law, with a descriptor mass, a charted solve and its declared scheme

Refs #73 #63 #62. October 11. The first part of L5 in
[the library endgame](2026-10-11_THE_LIBRARY_ENDGAME_ONE_CATEGORY_OF_HOLONS_ONE_MOTION_AND_NOTHING_FROZEN.md)
(§4 G9, §6 L5): every executing medium implements `holon::law::HolonLaw`. Brandon, October 7: "we are not
doing well with using Holons as literal data structures and mathematical objects … I can't tell if it is
drift or if you are reflecting a rejection of the defined data types because they are insufficient and need
further development"; October 1: "enforcing the library abstractions that should be composing". Grades follow
[the epistemic grades](../../docs/canon/EPISTEMIC_GRADES.md); source at the branch
`claude/holon-law-media-20261011` from `8021fbfbb`.

## 1. What the source said

[definition; source-inspected] `HolonLaw` had one implementation, `ReferenceHolon`. The HNN tick re-implemented
the ring element and the contact transit, and two tests equated them with `ReferenceHolon` at shared operands.
`hnn/propagation.rs` gave two reasons the tick did not call the law:
- (i) `C_a = c_a c_aᵀ` may be singular, a descriptor midpoint step that the unit-mass law does not state;
- (ii) a word's solves are charted once at the cut, while the law solves its whole Dirac system exactly.

`physics::wave::WaveChain` stepped by a staggered telegrapher scheme beside the law. Both reasons were
insufficiencies of the law, not of the tick, so the law now states both.

## 2. The law, extended additively

[proved-derived; implemented-exact] **A descriptor mass** (`Holon::with_mass`). The storage port's flow is
`−M ẋ` and its effort `Q x`, so the step is `M Δx = h((J − R + L)ē + B u)` and the energy is
`E = ½⟨x, QᵀM x⟩`. With `ē = Q x̄` and `QᵀM` symmetric:

```text
⟨ē, M Δx⟩ = ½⟨x⁺, QᵀM x⁺⟩ − ½⟨x, QᵀM x⟩ + ½(⟨x, QᵀM x⁺⟩ − ⟨x⁺, QᵀM x⟩) = E(x⁺) − E(x)
          = h(−⟨ē, Rē⟩ + ⟨ē, Lē⟩ + ⟨ē, B u⟩)          (Dirac power neutrality)
```

Backward Euler carries `−½⟨Δx, QᵀM Δx⟩`. `M` may be singular. The only hypothesis is the symmetry of `QᵀM`
(for every pumped `Q`); the sign of `QᵀM` is the constitution's own claim [agent-inferred: the balance needs
no more, and passivity is certified where it is consumed]. `ReferenceHolon` solves the descriptor step
exactly, and the unit-mass numbers are unchanged. A join carries the masses blockwise, and a loaded quartic
element refuses a mass. `JointLaw` refuses one until it reads `QᵀM` [agent-inferred: it reads each
participant's energy from a storage block].

[proved-derived; implemented-exact] **A declared scheme and solve** (`HolonLaw::declaration`,
`HolonLaw::declared_advance`, `holon::law::{Declaration, StepSolve, DeclaredAdvance}`, and
`Scheme::Staggered`). Each law declares its scheme, step and solve. Its word reports two storage-equation
residuals: the scheme's own `r_s` and the executed chart's `r_c`. The bond with storage flow
`−M Δx/h + (r_s + r_c)/h` lies in `D`, so

```text
E(x⁺; Q⁺) − E(x; Q) = −h⟨f_R, R f_R⟩ + h⟨u, f_P⟩ + h⟨f_A, L f_A⟩ + ½⟨x⁺, (Q⁺ − Q)ᵀM x⁺⟩
                      + [⟨ē, r_s⟩ + ⟨Q x̄ − ē, M Δx⟩]   (discretization_defect)
                      + ⟨ē, r_c⟩                       (residual, |·| ≤ the chart's certified bound)
```

- For the midpoint and backward Euler, `r_s = 0`. The backward Euler defect is the effort's offset from the
  midpoint.
- For the staggered tick, `r_s = (h/2)ΣΔē`.
- An exact solve has `r_c = 0`.

`holon::conformance::check_declared_advance` checks every term against what produced it.
`check_reference_agreement` claims equality with `ReferenceHolon` only for a declared midpoint or backward
Euler law with an exact solve. The default trait methods refuse, so no existing implementer or signature
changed.

## 3. The three media

[proved-derived; implemented-exact] **The ring element** (`hnn::propagation::RingElementLaw`). The element step
is the implicit-midpoint word (`h = 1`) of the medium `ẋ = (Ω − R)x + W_c c`:
- the storage is the wave `b`, with `Q = 1`, `Ω = K − W_s` and `R = −W_s`;
- the input is the contrast `c`;
- its chart residual is `r_c = (s′ − b) − K x̄ − W_c c`, the equation residual that `element_step` already
  paired into its chart term.

[proved-derived; implemented-exact] **The contact transit** (`hnn::propagation::ContactTransitLaw`). The
transit on its channel is the midpoint word of the descriptor medium on `x = (u, w)`:
- `M = diag(1, C_a)`, `Q = diag(K_a, 1)`, `J = [[0, 1], [−1, 0]]`;
- `R = diag(0, D_a + (2/G_a)1)`: the contact's dissipation and the two wave ports' resistance;
- `B α = (0, α_g − α_h)`.

Its `w⁺` block is `½M_a ⪰ (h/G_a)1`, so the step is unique for every `C_a ⪰ 0`. At `C_a = 0` (pure
transmission) the rate is `ω = (G_a/2)(α_g − α_h)`. Where `C_a ≻ 0` the descriptor word is the momentum chart
`(u, p = C_a w)` with storage `(K_a, C_a⁻¹)`, with an equal balance. Its chart residual is
`r_c = (0, m_a ζ̂ − right)`.

The transit's core is now stated on its channel (`channel_right` and `channel_update`), and the junction's
selections embed it. Both laws call the word's own `element_step` and transit, so the word's numbers are
unchanged.

[proved-derived; implemented-exact] **The wave chain** (`physics::wave::WaveChain` as `HolonLaw`, declaring
`Scheme::Staggered`; this is Codex's review constraint, binding). Its word on `q = (CV, LI)` at the midpoint
effort `ē = (V̄, Ī)`:
- has the scheme residual `r_s = (h/2)(Dᵀ ΔI, D ΔV)`, because each family advances at the other's time
  midpoint;
- has the defect `⟨ē, r_s⟩ = (h/2)(⟨I⁺, D V⁺⟩ − ⟨I, D V⟩)`;
- keeps `E − (h/2)⟨I, D V⟩ = ½ΣCV² + ½ΣL I I⁺`, the staggered energy.

[counterexample] It is not the midpoint in other coordinates. Take the three-node open chain with unit `C`
and `L`, no leakage, `V = e₀`, `I = 0` and `h = 1/2`:
- the midpoint reaches `V′ = (287, 34, 2)/323`, where `323 = 17·19`, so its far node reads `2/(17·19)`;
- the staggered tick reaches `(3/4, 1/4, 0)`.

A midpoint solve would therefore change the propagation's support. The chain keeps its scheme and its
one-neighbour cone.

## 4. Consumer and receipts

The consumer is `holon::conformance::tests::every_executing_medium_conforms_to_its_declared_scheme`. One
generic reader runs every law through `check_declared_advance`:
- the reference law: midpoint, backward Euler, and a singular descriptor mass;
- the ring element, exact and charted;
- the contact transit: stored, singular storage, and charted;
- the staggered wave chain.

The exact `(defect, residual)` readings per word:

| Law | Readings |
|---|---|
| Exact midpoint words | `(0, 0)` |
| Backward Euler | `(−1/2, 0)` twice |
| Charted ring element | `(0, −7709741539343963/(2⁷⁰·3⁴))`, with `7709741539343963 = 7·491·4889·458817791` |
| Charted contact transit | `(0, −778808023826636875/(2⁷³·3⁴))`, with `778808023826636875 = 5⁴·19·47·149·823·11379229` |
| Staggered wave chain | `(137/(7²·19), 0)`, then `(15936078797/(3⁴·7⁵·19³), 0)`, with `15936078797 = 197·80893801` |

Each charted residual lies within its certified bound.

The other tests:
- `a_misdeclared_scheme_is_refused`: the staggered word declared as a midpoint word is refused, its bond with
  the scheme residual dropped is not admitted, and a charted element declared exact is refused.
- `descriptor_holons_interconnect_with_their_masses_blockwise`.
- In `hnn/tests/propagation.rs`, the two equality tests became `the_ring_element_law_is_the_reference_holons_midpoint_advance`
  and `a_stored_transit_is_the_reference_holons_midpoint_advance`. These are conformance plus reference
  agreement, and the transit test keeps the momentum-chart square.
- Also in `hnn/tests/propagation.rs`: `the_charted_ring_element_reports_its_chart_term_as_its_residual` and
  `a_singular_storage_transit_is_the_descriptor_reference_advance`.
- In `physics/wave/tests.rs`: `the_staggered_tick_is_its_holons_declared_word_and_keeps_the_staggered_energy`
  and `the_midpoint_reaches_the_far_node_where_the_staggered_tick_does_not`.

Atlas rows:
- new: `holon.descriptor-midpoint-balance`, `holon.declared-advance-residuals`,
  `wave.staggered-scheme-defect` and `wave.staggered-not-midpoint`;
- extended owners: `holon.midpoint-balance-exact`, `hnn.element-balance`, `hnn.contact-transit-balance` and
  `holon.native-contact-element`.

The run receipts (gate, test times, memory) are in the branch's verification receipt.

## 5. Decisions and refusals (agent-inferred, each with its reason)

- **The mass is an element relation of the Holon,** like the pump. It belongs to the storage relation
  `(−Mẋ, Qx)`, not to an integrator. The Dirac structure is unchanged.
- **The two residuals are kept apart** because the balance keeps them apart. The scheme's term is declared and
  exact (the defect). The chart's term is executed and bounded (the residual).
- **Each stage law's Holon is the medium in the word's scattering variables.** The mount chart
  `Field::holarchy` is the continuous Holarchy of the same constitution, and the two charts are not claimed
  equal. The junction Swing, the scattering form of the gluing, is the missing law. **Corrected by
  [L5b](2026-10-11_THE_TICK_IS_A_WAVE_DIGITAL_NETWORK_OF_HOLON_WORDS_AND_NOT_THE_MIDPOINT_OF_ITS_HOLARCHY.md):**
  with the junction as a Holon law (`JunctionLaw`) the tick is the ordered composition of the Holons' midpoint
  words, and it is not the midpoint advance of the field's Holarchy.
- **The three new laws refuse `interconnect` and `receive`.** The join of two stages is not a stage; its law is
  the reference law on the joined Holarchy. Reception joins a receiver into one Dirac solve. The wave's
  reception remains the midpoint joint law in `WaveReceiver`, a different integrator.
- **The word's split onto its transients' lattice is outside the stage law.** It is the state's carrier, and
  `TickBalance` reports it.
- **`WaveChain` stores its Holon,** built once at `new`. The inherent `holon() -> Result<Holon, _>` was
  retired in favour of the trait's `holon() -> &Holon`, with no alias.

## 6. Lean obligations for #62

1. Beside `Holon/Law.advance_law`: the descriptor midpoint balance. For `QᵀM = MᵀQ` and `Jᵀ = −J`,
   `M(q′ − q) = h((J − R)Q q̄ + Bu)` implies `E_M(q′) − E_M(q) = −h⟨ē, Rē⟩ + h⟨ē, Bu⟩`, with
   `E_M = ½⟨q, QᵀM q⟩`. Its backward Euler defect is `−½⟨Δq, QᵀM Δq⟩`.
2. Beside it: the declared-residual balance of §2. For a bond admitted with `f_S + (r_s + r_c)/h`, the defect
   is `⟨ē, r_s⟩ + ⟨Q q̄ − ē, MΔq⟩` and the residual is `⟨ē, r_c⟩`.
3. Beside `HNN/LatticeWord.cayley_chart_energy`: the charted balance of the full element, with its passive
   part and contrast port, at an executed chart:
   `½|s′|² − ½|b|² = ⟨x̄, W_s x̄⟩ + ⟨x̄, W_c c⟩ + ⟨x̄, r_c⟩`, with `|⟨x̄, r_c⟩| ≤ ‖x̄‖₁ δ ‖2b + W_c c‖∞`.
4. `Physics/Wave/Energy`: the staggered scheme residual `r_s = (h/2)(DᵀΔI, DΔV)`, with
   `⟨ē, r_s⟩ = (h/2)Δ⟨I, DV⟩`, and the witness of `wave.staggered-not-midpoint`.

## 7. Recorded failures checked

- **An authored routine standing in for learning.** None. The laws are the executed stages and touch no
  learning.
- **A located cause carried unrepaired.** G9's two causes are repaired at `holon::law`, the owner. The
  mount-chart and junction gap is named in §5, not hidden.
- **A design thought in the programming language.** The transit's ring-coordinate selection was replaced by
  its channel two-port, and every term is an equation on the objects.
- **A fixture as the goal.** The pinned readings witness the declarations. They do not define the law, and
  the misdeclaration test shows that the checks refuse.
- **A sum replacing its series.** Each word reports its defect and residual apart, never one number.
- **A refusal answered with a larger limit.** No limit was raised.
