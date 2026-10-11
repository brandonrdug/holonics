# The cross-medium passage: a fluid torus drives a globe that learns through their joint return

Refs #73 #63 #62. October 11. The join that makes the
[library endgame](2026-10-11_THE_LIBRARY_ENDGAME_ONE_CATEGORY_OF_HOLONS_ONE_MOTION_AND_NOTHING_FROZEN.md)'s
separate pieces one continuing process ("ear in the air"): L6's fluid medium with its pressure port, L7's globe
receiver, L5a's media under the one Holon law, L1's never-stopping deposition and the grain that follows a move,
G13's closed second law, and G14's producer-bound owners. Grades follow
[the epistemic grades](../../docs/canon/EPISTEMIC_GRADES.md). Source on `claude/cross-medium-20261011`; its base is
the integration branch at `ed75a4fb3` merged with G14's unsealed tip `f6e99bda0` (`492768b2f`).

## 0. Brandon's request, and what this join is not

[project-postulate] Brandon wants one continuing process traced end to end: arrivals change the field,
comparisons return through the actual dynamics, learning changes the dynamics, and later perception and generation
use the changed field, with phase, clocks and fibres kept. "We actively want the models to learn from failure and
**never** be frozen." "Never the same, ever … none of the fires will be the same fire."

[definition] The library is the subject. The fixture applies it: a 6×6 torus, a three-ring bank, a two-mode
arrival. No owner reads the fixture, and no routine computes what the globe reports.

## 1. The law, as built (owners and their equations)

[definition; agent-inferred; implemented-exact] Each owner extended, with the concrete term it lacked.

| Owner | What it lacked | What it now states |
|---|---|---|
| `holon::parametron` (`loaded::ring_port_holon`, `Parametron::holon_behind`) | a ring had one port per node, so a bank could meet a medium only nodewise | the ring behind a boundary incidence `P` (nodes × ports): `e_x = C f_ẋ + e_R + P e_P`, `f_P + Pᵀ f_x = 0`; power neutral (`f_ẋᵀC f_x − f_xᵀC f_ẋ = 0`) and Lagrangian, so the kernel form certifies it Dirac; `P = I` is the old ring |
| `physics::fluid::medium` (`Couplings`, `FluidMedium::acoustic`, `PortTick`) | the medium had one law, the full one, whose transport and face ticks are bilinear in the state, and no transpose | the **acoustic law** declared beside it: every tick the shears, linear in the state; what it omits is named (the transport `B(u, s)`; the face couplings, which move nothing on exact-gradient flows) |
| `physics::fluid::medium::port` (`PressurePort`) | one vertex and a one-port ring; the parts' check read the raw advance | a boundary of distinct vertices joined to a bank with one port per vertex, `(⊔_j N_(v_j)) ⋈ bank` by `Holon::interconnect`; the whole's and the bank's advances are the checker's issues (`check_declared_advance`, G14); an arrival at a boundary vertex enters the boundary's inflow |
| `receiver::globe` (`CausalChord::second_order`, `GaussianChart`, `PhaseSeries`) | the globe of a bank behind a boundary was built only inside `hnn::wave`; a mode had no chart in which to read its phase and whole turns | the chord of `C ẍ + D ẋ + K x = P u` read at the boundary; a simple line whose residue field is `ℚ(i)` reads a state as `φ(α r + β A r) = α + βλ ∈ ℚ(i)`, `φ(Av) = λφ(v)`, anchored at the mode's response to its first boundary channel; the series of points, quadrances and the windings of `log(φ_t : 1)` continued through the passage (`ratio::LogRatio::continued`) |
| `holon::deposition` (`land_on_grain`, `GrainLanding`) and `hnn::constitution` (`Lattice::levels_to_land`, `Lattice::finer`) | the grain that follows a move existed only for the HNN's contact channels, with its law inline in `refined_below_grain` | the refinement law is one `Lattice` method, read by the HNN channel (unchanged behaviour) and by a holon locus's landing: `r + δ = q·u + r′`, and a nonzero move that takes no coordinate refines the locus's grain by the least `j` with `u·2^(−j)/2 < |r + δ|` |
| `receiver::reception::continuation` (`IssuedComparison`, `ComparisonReturn`; `JointProducer::{compare, recompare, answer, return_storage_under}`) | the producer bound a continuation to its source and clock, and left the comparison, its covector and the material selection to each consumer | **one issued comparison**: the producer issues it from its own law, source and clock identities, the receiver chart, the consumer's declaration of the producing law (a value), the baseline `φ` and the consumer's differential payload; it issues the return for it (same baseline, same chart); it publishes a storage successor only under a return it issued, on its present law, consuming the return by value (neither type is `Clone`: once per issued binding value) after the public check `check_publication`; and it re-issues a comparison of an equal declaration afresh (`recompare`, the current-producer comparison). **Its first and only consumer today is the acoustic passage.** The HNN keeps its own sealed, Field-specific `ComparisonCore` with asynchronous issuer staging (G14), and shares with the passage only the lobe/grain halving law below. The HNN's adoption of `IssuedComparison` is open; its missing term is that `ComparisonCore`'s provenance core would hold an `IssuedComparison` Joined on the integration branch (19c273148): the binding is the common owner `receiver::reception::comparison` (`Issuance` over a producer's `Provenance`, `check_publication`, and the staged `check_witnessed_publication`), of which these are the joint-producer instance; its second consumer is the HNN's `Comparison` (resident occurrence and commit as provenance, its deposit carrying the witness that `Constitution::published` checks). |
| `holon::deposition` (`halved_while_landing`, `CertifiedStep::halved_while_landing`) and `hnn::constitution` (`Constitution::lobe`) | the halving of a step had its end inline in the HNN's lobe, and a literal (64) in the passage | the one rule both call: a step halves while its halved widest move still reaches half a lattice unit, and is dropped where it would land nothing |
| `physics::fluid::medium::passage` (new submodule of the medium owner: `Bank`, `CrossMediumPassage`, `ReceivingFamily`, `Continuation`) | nothing ran the pieces as one continuing Holarchy | the passage below |

[definition; agent-inferred] **The passage.** The medium under its acoustic law and the bank behind its boundary are
one Holarchy at the port. Each tick, the medium's shears run with the boundary's divergence shear solved by the
Holarchy and checked against its parts (C1). The bank's continuation is bound to its producer: each tick it is
advanced by `JointProducer::interact` at the boundary's midpoint pressures, and checked equal to the port's checked
bank advance. Its material changes only through `JointProducer::return_storage`, which certifies `Q′ ⪯ (1 + ε)Q` and
reads the work at the held state. Nothing steps a medium by a second rule.

[definition; agent-inferred] **The consumer equations**, each checked exactly where it is consumed:

```text
C1    advance(⊔N ⋈ bank)(inflow + a) = (q⁺, bank(p̄)),  K q⁺ = node update(a + s),  s_j = −(bank port rate j)
C6    ΔE_s + ΔE_bank = P_arrival − (bank dissipation + viscous heat),  interface power = 0,  residual = 0
news  executed − free = forced passage from rest, state by state and face by face
G14   bank's bound step (JointProducer::interact) = the port's checked bank advance
return  the chart's forward = the executed forced tick, every tick;  S J_k⁺ = R J_k + (h/2) G′_k (W + W⁺) + (the map's own terms);  g_k = Σ_t ⟨n_t, ∂n_t/∂w_k⟩
finite  φ(θ′) − φ(θ) = ⟨g, Δθ⟩ + Σ_t ⟨n_t, e_t − J_tΔθ⟩ + ½Σ_t |e_t|²,  e_t = n′_t − n_t,  ⟨g, Δθ⟩ = Σ_t ⟨n_t, J_tΔθ⟩
source  the borrowed source is the object the comparison was issued for (weak pointer identity, before any probe), and streamed under the producing law reproduces its φ and g (finite_return: both perceptions' φ and full g), or the read is refused
step  ηC₀ ≤ a, ηc ≤ 1, then admits(C_η) at the landed θ′: φ(θ′) ≤ φ(θ) − ½ηa exactly;  halve while (η/2)·w ≥ ½ (w the widest |Δ_k|/u_k)
issue  a perception is an issued comparison: returned/deposit read it only on the producer that issued it, on its present law; deposit publishes under the return the producer issued for it
later  the later arrival's score = the certifying probe's φ(θ′), exactly
C5    continuing, warm and cold remounts: equal perceptions, deposits and continuations
C8    torus translated, rings permuted: equal balances, news, mode readings, steps; covector and landings permuted
```

[definition; agent-inferred] **The declared comparison.** The face is the rate the globe returns at its boundary,
`n_t = Pᵀ(v_t + v_(t+1))/2` (the midpoint rate the bank's bond carries). The comparison is the news against the
Holarchy's own free continuation, and its score is `φ = ½ Σ_t |n_t|²`: the surprise of a Gaussian chart, what the
participant's continuation did not carry. On a linear globe the news is the forced response, so descending it lowers
the globe's response on the lines the arrival excited: the later identical arrival is less surprising to this
receiver. That is habituation, not prediction: a receiver whose own free continuation carries the arrival would
predict it, and no such participant is built here (§4).

[definition; agent-inferred] **The forward-mode stream** (join 3). The return is not a reverse sweep over stored
states. `receive` is one streaming pass: the executed ticks, the free continuation, the forced passage from rest, the
return chart's stream and the modes' readings advance together (§1, "Constant space"), and beside the primal the
stream advances one tangent column per stiffness weight (three on the fixture) by the executed midpoint map with the material sensitivity as its source:
`S J_k⁺ = R J_k + (h/2) G′_k (W + W⁺) + (the map's own medium, shear and source terms)`, `G′_k = −C⁻¹ b_kᵀ b_k` on
`(v, x)`. It accumulates, tick by tick and with no history, `φ = ½ Σ_t |n_t|²` and `g_k = Σ_t ⟨n_t, ∂n_t/∂w_k⟩`. The
primal and its columns are replaced at each tick (the columns by the one owner of live columns,
`holon::variation::TickColumns`, all or none): no state array, no multiplier and no inverse of `R` is kept or taken.
- **Retained across a comparison:** the continuation (point, material, declaration identity) and the perception's `φ`,
  `g` and declaration identity. **Never** a state per tick, a news series or a multiplier. The bounded immediate
  evaluation is the streaming forward passage during `receive` and the probe (a fresh forced passage from rest under
  the candidate law, streaming its score). The receipt (`TickReading`, `ModeReading`, `PhaseSeries`: the executed
  balances and each mode's points, quadrances and turns per tick) scales with the span; it is valid receiver output,
  kept beside the comparison and excluded from the learning operands. Nothing here claims that only `φ` and `g` are
  retained.
- **The source is an identity, not a copy** (Codex's source-identity finding, October 11). The retained
  `(φ, g, declaration)` cannot supply a candidate-law rest probe or a later re-comparison; those need the arrival.
  The arrival is an explicitly declared, immutable external terrain object shared as `Arc<Arrival>`. The comparison
  holds only a `Weak<Arrival>`, a non-owning identity that keeps neither the waveform nor the object alive.
  `deposit`, `recompared` and `finite_return` take `&Arc<Arrival>` and, before any probe or mutation, refuse unless the
  source lies on the torus and is that very object (a source reconstructed with equal values is another declared
  object and is refused, an `Arc` clone passes, a dropped source is named unavailable). Reproducing the issued `φ`
  and `g` is not identity: Codex's arrivals `A = [1, −1/2]` and `B = [2, −4]` on the one-node passage (torus `[4, 4]`,
  `h = bulk = C = P = 1`, density `20`) give the same `φ = 5/72` and `g = −13/270` at stiffness `w = 1`, and
  `17669/480200` against `19856/480200` at `w = 2`, `4409/204800` against `6596/204800` at `w = 3`
  (`a_source_with_equal_first_jet_is_refused_by_identity`). The operation then streams the source under the producing
  law and also requires the numerical reproduction as a second guard: `deposit` and `recompared` check the issued `φ` and
  the full `g`, and `finite_return` checks both perceptions' `φ` and full `g` (it streams the unit columns beside the
  column along `Δθ`). The identity binds the provenance of an exterior object; it is not a decoder or a retention
  theorem. An arrival off the torus is refused with `FluidError::Shape` at the same admission seam, not a panic
  (`an_out_of_range_arrival_is_refused_with_a_typed_error`). Delayed source re-reading is not admitted in this passage.
- **Constant space** (October 11). `receive` no longer builds three trajectories and re-drives a stream afterwards. The
  executed, free and forced passages and the chart's stream advance in lockstep with only the current states held; at
  each tick `executed − free = forced` for the pressure, velocity, bank state and face, and the chart reproduces the
  forced tick exactly. The executed passage is staged and adopted when every check of the pass has held. The receipt's
  outputs (the executed ticks' balances and each mode's points, quadrances and whole turns, now read state by state
  through `receiver::globe::PhaseReader`) grow with the span and are kept apart from the learning operands. The
  readings of this section's tests equal those of the pin `2a427d819` (`join3_tests.log`) exactly.
- **Statistics are not retention.** `φ` and `g` are fixed-law comparison statistics. A comparison after a material
  update is re-read at the contemporary material with its residual, never by reusing an old `g`;
  `returned`, `deposit` and `recompared` refuse the predecessor law's perception, and `recompared` admits only
  equivalent openings under unchanged material (equal producing weights in the declaration, equal baseline and
  equal covector).
- **The finite return, streamed.** The two passages (before and after weights) run forward in lockstep from rest over
  the borrowed source (the very object, by identity), the before-passage with its column along `Δθ`: `Δφ = Σ⟨n_t, e_t⟩ + ½Σ|e_t|²`,
  `⟨g, Δθ⟩ = Σ⟨n_t, J_tΔθ⟩` and the cross term `Σ⟨n_t, e_t − J_tΔθ⟩`. The identity is algebra, so a wrong `J` paired
  with a matching `g` would still cancel. The independent evidence is the equality, on one 16-tick fixture and before the
  reverse sweep was deleted, of the streamed gradient with the reverse sweep's covector, of the streamed curvature
  `C₀` and pairing with the tangent passage's, and of the streamed cross term with the reverse sweep's
  `Σ(h/2)⟨μ_t, ΔG(e_t + e_(t+1))⟩` (all exact; `join3_equality.log`). Those two paths then agreed term by term, and the
  reverse path was deleted with its multipliers, its stored trajectory and the chart's transpose.
- **Why not the exact inverse step.** Reversing the executed map was the first design and is refused. The map
  `T = S⁻¹R` can be singular: with `h = 1`, bulk `1`, one boundary node and one bank node, `C = K = 1`, `D = 3`,
  `P = 1`, `G = [[0, 0, −1], [0, 0, 1], [1, −1, −3]]` has eigenvalues `0, −1, −2`, `S = I − G/2` is invertible and
  `R = I + G/2` is singular (its kernel contains `(1, −1, 2)`), with positive-definite storage and positive weights,
  and the Courant condition does not prevent it. The test `the_executed_midpoint_map_can_be_singular` is a matrix-only
  test of that block `G`; it is not an execution of the passage with `D = 3`. And keeping the terminal state, the arrival and the old law for later
  replay re-encodes the archive; reversing an old endpoint under a new law reconstructs a changed opening, not the
  contemporary comparison from rest. The stream uses `S`, never `R⁻¹`.
- **Owners consumed, and what stays specific.** The column law `J_next = T J + b` is held by the one owner of live
  columns, `holon::variation::TickColumns`, which also advances the HNN's contact columns in the Word's live tick
  (`hnn::word::variation::HeldContactVariation`, see
  [the streaming-variation record](2026-10-11_THE_CONTACT_VARIATION_STREAMS_IN_THE_LIVE_TICK_THROUGH_ONE_COLUMN_OWNER.md)).
  What stays specific to the passage is its adapter law, `PassageColumns`: the acoustic chart's sensitivity rows
  (`ReturnChart::directed`) and the medium's own map. With `z = (n, J_1, …, J_p)`, `φ` and `g_k` are selected
  contractions of the second moment `Σ_t z_t z_tᵀ` (Lean
  `Holon/QuadraticMoment.contract_quadraticMoment_eq_enumerateQuadraticReceiver`). That is a reading of them, not a
  certificate for variable-stiffness probes, a nonlinear `B(u, s)`, moving charts or delayed material credit.
- **The remaining term, named.** The closed moment form of the source: the resolvent of the executed map against the
  geometric source family (the arrival is a sum of `Re zᵗ`), with the pair and quadratic moments for the all-tick
  score, the material covector and the finite cross term (Lean `Transport/SourceMoment.position_adjoint_is_tape_free`,
  `hnn::moment::SourceMoment::encoder_covector`). It would compute `φ` and `g` without ticking the span, and it must
  not be read from terminal moments alone: arrivals `[1, −1]` and `[0, 0]` share the terminal moment `0` and differ in
  `Σ|n|²`. It is the larger join, and this passage does not make it.

[definition; agent-inferred] **The deposit's choices, each with its reason.**
- Direction `Δ = −g` in the stiffness weights' own coordinates: the weights carry no Gram, so the identity metric is
  the declared one.
- Covector scale `c = max_k |Δ_k|/w_k`: `ηc ≤ 1` keeps every weight's move within its own value, so a step never
  crosses a weight's zero.
- Curvature: `C₀`, the Gauss–Newton term `Σ_t |δn_t|²` of the tangent passage, sets the first step. The score along
  the ray is a rational function with no certified global bound, so the curvature is then read where the step
  would publish. Each weight's move `ηΔ_k` is landed on its grain, a probe passage runs at the landed material
  `θ′`, and `C_η = 2(φ(θ′) − φ(θ) + ηa)/η²` is its secant on the step's quadratic model (`CertifiedStep::admits`,
  the fixed point the owner already names). The certificate is the exact descent at what is published:
  `φ(θ′) ≤ φ(θ) − ½ηa`.
  - The first version probed the ray's own point `θ + ηΔ`, and its stiffness carried the covector's thousand-bit
    digits into every probe tick. That run passed its projection and is reported incomplete (§7).
- Halving ends by the lobe law, with no literal bound. A step not admitted at the material it publishes is halved by
  `holon::deposition::halved_while_landing`, the rule `Constitution::lobe` also calls: the halved step is kept while
  its widest move in the units of the weights' grains, `η·max_k |Δ_k|/u_k`, still reaches half a unit, and otherwise
  it lands nothing at the bank's grains, is dropped, and the deposit is refused. Each halving halves `η·w`, so the
  search ends within `⌊log₂(2ηw)⌋ + 1` halvings of the certified step, a count derived from the step and the grains.
  The certified step itself is not subject to the rule: a certified step below every grain lands by the grain's
  refinement, so learning continues at convergence, and the rule bounds only the search for a smaller admitted step.
  [agent-inferred; reason: the lobe law is the existing owner of this ending, and the passage's grain follows a move,
  so a literal bound had no derivation. The 64 it replaces was never reached on this fixture.]
- Grain: each weight's grain is the coarsest dyadic lattice holding its founding value, the declaration's own, not a
  tuned one.
- F9's first branch: the founding storage form `blockdiag(K, C)` is declared full rank and checked by exact inertia,
  and every successor is certified again, so no deposit has a silent direction to reopen.
- Thermal unit: the reservoir's Clausius entropy `Q/T` is booked in bits under the declared unit `k_B ln 2`. The
  passage's mechanical state is one point, so its ensemble entropy does not change.


## 2. Acceptance (fixed before the build) and the readings

[definition] **The fixture** (`physics/fluid/medium/passage/tests.rs`). The 6×6 torus is under its acoustic law with
`K = ρ₀ = 1`, `ν = 0` and `h = 1/2` (`h²β = 2 < 4`). The boundary is `(5, 0)` and `(1, 0)`, mirror images under
`x ↦ −x`. The bank has three rings with `C = 1`, `D = 1/4` and stiffness weights `65/64`, `145/64` and `257/64`, so
its lines are `(s + 1/8)² + ω²` at `ω = 1, 3/2, 2`. The rings at `ω = 1` and `ω = 3/2` (S₁, S₂) are joined to both
boundary vertices with one orientation. The ring at `ω = 2` is joined with opposite orientations: a pair contact
between the two vertices. The arrival enters at `(3, 3)`, five hops from each boundary vertex and on the mirror axis:
`a_t = Re z₁ᵗ + Re z₂ᵗ` for `t < 12`, with `z₁ = (15 + 8i)/17` and `z₂ = (55 + 48i)/73` (the Cayley images at `h` of
`i` and `3i/2`), then silence, over 24 ticks. The reservoir is at `T = 3`.

**Reading at a grain.** Exact values run to about a thousand bits within 24 ticks. The full exact values are in the
receipts (`main.log`). Where a value is quoted here as `[lo, hi)`, it is read at a declared grain: its octave `2^e`
and its mantissa class at grain 16, an enclosure with exact endpoints. Every equality and order below was decided on
the exact values.

**(a) Composition and thermodynamics** (C1, C6, C9). Every tick of every passage closes:
- the joint residual is exactly `0`, and the interface power is exactly `0`;
- the closed second law is `Certified`, the reservoir's `Q/T ≥ 0` beside a zero ensemble change;
- the Holarchy's checked advance equals its parts' on every shear tick, checked inside the tick.

Over the first passage, the arrival delivered `[13/4, 27/8)`, stored as `[21/8, 11/4)` and heated as `[21/32, 11/16)`.
The equality `delivered = stored + heat` is exact. The deposit's commit books the work `−[29/128, 15/64)` at the held
state, with storage `[31/64, 1/2) → [1/4, 17/64)`, `after − before = work` exactly. It books no heat, because every
remainder is carried, so its closed account is `0 + 0`, `Certified`. F9: the founding storage form's inertia is
`(6, 0, 0)`.

**(b) Perception through the medium.**
- **The cone.** The arrival vertex is 5 hops from each boundary vertex. The forced bank state is exactly zero through
  tick 5 and first nonzero after tick 6 (`reached = distance + 1`): one hop per tick, then the boundary's own tick.
- **The silence.** The globe's three lines are `s² + s/4 + 65/64`, `s² + s/4 + 145/64` and `s² + s/4 + 257/64`
  (modes 0, 1, 2). The news excites modes 0 and 1. Mode 2, the contact, is silent: every state's part on it is
  exactly zero at every tick.
- **The silence is the arrival's** (the discriminating contrast). The same arrival entered at `(2, 3)`, off the
  mirror axis, excites `[0, 1, 2]`.
- **The first points** (tick 6, exact, in each mode's own chart; `1727057` is prime, the boundary block's
  determinant per tick):
  - mode 0: `203445/(2⁴·1727057) + i·6165/(2·1727057)`, quadrance `43822330425/(2⁸·1727057²)`;
  - mode 1: `190245/(2⁴·1727057) + i·17295/(2²·1727057)`, quadrance `40979032425/(2⁸·1727057²)`.

  From tick 7 the arrival's own `17·73` enters every denominator.
- **Magnitude and phase with their carry.** Each tick reads as `[octave of the quadrance, its class at grain 16]`,
  then the exact octant of the point (`o0`–`o7` counterclockwise), then the winding of the lift.
  - mode 0: 6 `[−15,14] o0 w0`; 7 `[−9,8] o0 w0`; 8 `[−5,0] o0 w0`; 9 `[−3,0] o0 w0`; 10 `[−3,12] o0 w0`;
    11 `[−3,8] o1 w0`; 12 `[−3,7] o2 w0`; 13 `[−3,13] o3 w0`; 14 `[−2,2] o4 w1`; 15 `[−2,12] o4 w1`;
    16 `[−1,4] o5 w1`; 17 `[−1,3] o5 w1`; 18 `[−1,1] o6 w1`; 19 `[−1,7] o7 w1`; 20 `[−1,7] o0 w1`;
    21 `[−1,4] o0 w1`; 22 `[−1,5] o1 w1`; 23 `[−1,5] o1 w1`; 24 `[−1,3] o2 w1`.
  - mode 1: 6 `[−15,12] o0 w0`; 7 `[−9,6] o0 w0`; 8 `[−6,13] o0 w0`; 9 `[−4,10] o0 w0`; 10 `[−3,4] o1 w0`;
    11 `[−3,2] o2 w0`; 12 `[−3,8] o3 w0`; 13 `[−2,1] o4 w1`; 14 `[−2,3] o5 w1`; 15 `[−2,5] o5 w1`;
    16 `[−2,3] o6 w1`; 17 `[−3,15] o7 w1`; 18 `[−2,12] o0 w1`; 19 `[−1,5] o0 w1`; 20 `[−1,4] o1 w1`;
    21 `[−1,2] o2 w1`; 22 `[−2,10] o3 w1`; 23 `[−2,0] o4 w2`; 24 `[−2,5] o5 w2`.
  - mode 2: zero at every tick, with no lift (`None`).

  No lift restarted. Mode 1 turns faster than mode 0 (2 turns against 1 by tick 24), as its line's frequency `3/2`
  against `1` says.
- **The score.** `φ = ½ Σ_t |n_t|² ∈ [13/2, 27/4)`.

**(c) Learning changes the dynamics.**
- **The return.** The covector is exactly `0` on the contact's weight. The loci it reached are `[0, 1]` (sparse
  binding: the contact's displacement is zero on the forced passage, so `G′₂` meets nothing). The check
  `⟨g, Δ⟩ = Σ_t ⟨n_t, δn_t⟩` holds exactly on the tangent column along the descent direction. The covector is
  now streamed forward (§1, "The forward-mode stream"); it equals the earlier reverse sweep's covector exactly on
  the fixture (receipt `join3_equality.log`).
- **The certified step.** `a = |g|² ∈ [18, 19)`, `C₀ ∈ [50, 52)` (`a/C₀ ∈ [23/64, 3/8)`) and
  `c ∈ [15/4, 31/8)` (`1/c ∈ [1/4, 17/64)`). Both bounds give `η = 2⁻²`. The first probe was admitted: at the
  published material the score reads the curvature `[19, 20)`, so `ηC_η ≤ a`.
- **The landing.** Every weight landed on its own grain `2⁻⁶`, with no refinement: no move lay below its grain on
  this fixture. The refinement branch is checked at its owner instead
  (`a_move_below_its_grain_refines_the_grain_and_lands`): a move of `1/1000` at `2⁻⁶` takes no coordinate,
  refines 3 levels, lands `1/512` at `2⁻⁹` and carries `−61/64000`.
  - weight 0: `65/64 → 3/64` (landed `−31/32`);
  - weight 1: `145/64 → 175/64` (landed `15/32`);
  - weight 2 (the contact): `257/64` unchanged (landed `0`, carried `0`).

  The carried remainders are exact (about 1100 bits, in the receipts). `ε = 6/29` (weight 1's growth `30/145`), and
  the producer certified `Q′ ⪯ (1 + 6/29)Q` by exact inertia.
- **The scores, on the same declared comparison.** `φ(θ) ∈ [13/2, 27/4)`. The certified bound is
  `φ(θ) − ½ηa ∈ [17/4, 9/2)`. The published material reads `φ(θ′) ∈ [21/8, 11/4)`, with
  `φ(θ′)/φ(θ) ∈ [25/64, 13/32)`. The order `φ(θ′) < φ(θ) − ½ηa < φ(θ)` is exact.
- **The later identical arrival.** A new occurrence: the Holarchy still carries the first arrival, and its executed
  balances differ tick by tick from the first's. Its news equals the forced passage under `θ′` (checked state by
  state), and its score equals the certifying probe's `φ(θ′)` exactly.
- **The finite return identity.** `Δφ = ⟨g, Δθ⟩ + cross + quadratic` closes exactly:
  - `Δφ ∈ −[4, 17/4)`;
  - `⟨g, Δθ⟩ ∈ −[9/2, 19/4)`;
  - `cross ∈ −[31/32, 1)`;
  - `quadratic ∈ [25/16, 13/8)`.

  The cross term the frozen-operand transpose omits lies between `31/152` and `2/9` of the first-order term's size
  here, with the same sign.
- **The order on each mode** (read through the founding charts, tick by tick, the later quadrance against the
  first's; counts below, equal, above):
  - mode 0: `[10, 5, 9]`, sums `[15/2, 31/4) → [25/4, 13/2)`, ratio `[13/16, 27/32)`;
  - mode 1: `[7, 5, 12]`, sums `[21/4, 11/2) → [17/2, 9)`, ratio `[25/16, 13/8)`. **The order does not hold on
    mode 1.** Its content grew while the face's surprise fell: the deposit raised its line toward `175/64` and
    lowered mode 0's to `3/64`, and the face reads their sum at the boundary;
  - mode 2: `[0, 24, 0]`, zero throughout, untouched.

  The five equal ticks on modes 0 and 1 are the ticks before the arrival reached the bank, where both readings are
  zero. Final windings: mode 0 `1 → 1`, mode 1 `2 → 2`.
- [definition] **What it is.** On a linear globe this is habituation, the surprise lowered by detuning the excited
  lines, not prediction (§1).

**(d) Generation from the changed field.**
- **The prelude.** Every ring is displaced by `x = 1`, at rest, with the medium at rest. The learned Holarchy and,
  separately, a founding one each release 16 ticks with nothing arriving. Every tick closes as in (a).
- **The exact consequence.** The release's odd part at the boundary, `p(5,0) − p(1,0)`, is equal under the learned
  and founding laws at every section. The contact lives in the mirror's odd subspace, and the deposit moved only
  even-subspace material. The even part differs: at section 1, `p(5,0) + p(1,0)` is `778856/1679245` learned against
  `989320/1727057` founding.
- **The independent globe** (a separate occurrence of the founding bank, at rest, receiving the released boundary
  pressures as its port efforts). It reads the contact line identically on both releases: 16 `[octave, class]`
  readings with octants and windings, ending `w2`. It reads the S lines differently:
  - learned release: mode 0 ends `[−2, 14] o2 w1`, mode 1 ends `[−2, 14] o5 w2`;
  - founding release: mode 0 ends `[−1, 10] o0 w1`, mode 1 ends `[−5, 7] o3 w1`.

  The full series are in the receipts.
- **The chord residues against the learned modes.** The learned bank's lines are `s² + s/4 + 3/64`,
  `s² + s/4 + 175/64` and `s² + s/4 + 257/64`. Their residues on the boundary's four entries, in `ℚ[x]/(p_k)`, are:
  - `2x + 3/4` on every entry;
  - `(2/87)x + 175/348` on every entry;
  - `±((1/64)x + 257/512)` with the contact's signs.

  The founding lines `65/64` and `145/64` had `(1/16)x + 65/128` and `(1/36)x + 145/288`; the contact's is
  unchanged. The learned S₁ line `(s + 1/8)² + 1/32` has an irrational frequency, so its residue field is no longer
  the Gaussian field. This is why the declared receiving family keeps the founding charts.

**(e) Continuation (C5).** After a first reception and deposit (the 16-tick span with an 8-tick burst), the
continuing passage, a warm remount (its in-memory continuation) and a cold remount (its exact text, 19917 bytes
with the founding declaration below, read back) each received the arrival again and deposited. All three gave equal perceptions (every tick's balance,
news, mode reading and score), equal deposit readings (covector, step, probes, landings, `ε`, storage return) and
equal continuations. The second deposit's weights are `1/64`, `61/16` and `257/64`.

Each remount opens the bank's state through a producer declared at the continuation's clock reading
(`JointProducer::open` refuses another commit), and re-founds the port's Holarchy from the founding declaration
with the carried material on its grains. The persisted continuation carries no producing-return data, and
neither does a perception: it keeps `φ`, `g` and its declaration (§1, "The forward-mode stream").

**Consumer boundaries, repaired after Codex's source review** (October 11):
- **Remount** checks the continuation whole. The medium point lies on the torus's vertices and edges. The bank
  state has two coordinates per node. Under the acoustic law every tick is a shear tick that advances the bank
  once, so the bank's commit equals the medium's clock. `Bank::certify` requires exactly one grain and one carried
  remainder per stiffness weight. Before this, an empty grains or carried row was accepted, and the next deposit
  could index past it.
- **The perception is an issued comparison** (October 11, after Codex's source review and its common-owner review).
  Every field of `Perception` and `Covector` is private. The passage issues the comparison at the end of a
  reception through `JointProducer::compare`, with the baseline `φ` and the forced passage as its payload; `score`
  is the issued baseline, not a field a caller can replace. `returned` and `deposit` read it only on the producer
  that issued it, on its present law (`JointProducer::issued`, by the law, source and clock identities); the
  deposit publishes its successor under the return the producer issued for it
  (`JointProducer::return_storage_under`, which calls the public `JointProducer::check_publication` and takes the
  return by value). Neither `IssuedComparison` nor `ComparisonReturn` is `Clone`, and both are owned values with no
  borrow, so a consumer that stages its deposit at another call (the HNN's asynchronous issuer staging) carries the
  binding into the staging and calls `check_publication` where it publishes. The one-time claim is exactly: a
  return is consumed once per issued binding value, by value at `return_storage_under`; a cloned producer issuing
  an equal replacement is a new issuance, refused only where the occurrence identity (the law, source and clock)
  differs; `finite_return` reads only the return issued for the comparison it compares
  (`ComparisonReturn::answers`). Before this, a caller could replace `score` and have the step admitted against a
  baseline that was not the produced `φ`, and could pass any covector to the finite return. The interim `authentic`
  check is deleted.
- **What the common owner guarantees, and what it does not.** `JointProducer::compare` accepts a caller's baseline
  and payload, `answer` a caller's return payload, and `return_storage_under` checks the issued identity and
  delegates to `return_storage`. Those are provenance guarantees (which producer, law, source, clock and receiver
  chart issued what) and the same-chart storage certificate. The numerical relation between `φ` and `g` is owned by
  the passage's private `Perception` and its executed accumulation. The declared trust boundary is the consumer's
  declaration value, baseline, payload and receipt law; the consuming checks are the `Arc` identities of the law,
  source and clock, equality of the receiver chart, equality of the baseline in `answer`, and for `recompare` equality
  of the declaration, chart and baseline.
- **The binding keys on the producing law's declaration, not on the occurrence.** Equal primal trajectories do not
  identify a coordinate return (Codex's counterexample, in `equal_primal_trajectories_do_not_identify_the_coordinate_return`):
  one node, incidence `[1; 2]` against `[2; 1]`, capacities and stiffness weights `[1, 1]`, no dissipation, `P = [1]`.
  Both give `C = K = 5` and the same trajectories, news and score `φ = 30957184357351857409 / (2²³·43¹⁰)`, and the returns
  `[a, 4a]` and `[4a, a]` with `a = 85920207917975613903 / (2²³·43¹¹)`. A perception of the one is refused by the
  other, directly and by `recompared`, because the declarations differ (the incidence coordinates are in the
  declaration, by value).
- **The current-producer comparison.** A perception produced elsewhere under an equal declaration (the medium,
  placement, incidence coordinates, receiving family and producing weights, by value) is refused by direct
  consumption and consumed through `CrossMediumPassage::recompared`: this passage runs its **own** forced response
  from rest under its present law and issues its own comparison for it (`JointProducer::recompare`), whose baseline
  must equal the foreign one's. This is an equivalence of openings under the linear acoustic law, checked at every
  reception (the news is the forced passage from rest whatever the Holarchy carried) and under unchanged material:
  it is not the HNN's opening/commit rule, which the passage does not copy, and no endpoint of the foreign passage
  is reversed. A comparison after a material update is read afresh at the contemporary material, never by reusing
  an old covector: a perception of the predecessor law is refused by `returned`, `deposit` and `recompared`.
- **A continuation carries the identity of its founding declaration** (join 2, after Codex's review). It stores the
  point, weights, grains, carried remainders and clock, but a remount overlays the weights on a caller-supplied founding
  bank. With only the founding stiffness changed (the same incidence, `C`, `D` and `P`), the carried weights fit and the
  restored running dynamics are identical, yet `ReceivingFamily::of` builds a different founding chord, so later modal
  perception differs. The continuation now carries the founding declaration by value, as an exact keyed text: the
  torus's extents, the material's bulk modulus, density and viscosity, the fibre's width and the tick, the boundary
  vertices in port order, the founding bank's incidence, capacities, stiffness weights, dissipation and boundary, and
  the reservoir's temperature. A remount whose supplied declaration differs is refused before any state is opened
  (the pattern of `Constitution::continued`). The test
  `a_remount_refuses_another_founding_declaration` remounts the same declaration in memory and from its exact text,
  and refuses a founding that differs only in its stiffness, and one of another incidence, placement, reservoir or
  tick. The text grows from 19644 to 19917 bytes; every reading of (a)–(f) is otherwise line for line unchanged.
- **A learning bank's stiffness weights are strictly positive.** This is the consumer's own hypothesis: the
  deposit's trust scale divides by each weight. Full-rank storage does not imply it. Codex's counterexample is one
  node with incidence `[1; 1]` and capacities and stiffnesses `[1, 0]`, where `diag(K, C) = I` with a zero
  branch.

**(f) Faces (C8).** The torus translated by `(2, 3)` and the rings reordered `(contact, S₂, S₁)`:
- **What moves:** the boundary vertices (indices `[5, 1] → [19, 21]`), the arrival vertex (`21 → 5`), the ring order
  and every ring-indexed reading. The covector and the landings are permuted with the rings, and equal ring by ring.
- **What is kept, exactly:** every tick's balance, every news value, every mode reading (lines, points, quadrances,
  windings: the charts' anchors move with the state, and the points do not), the score, the step, every probe and
  the storage return.

**The open residual, measured** (Codex's condition 1, its second branch). The full medium runs one turn of seven
couplings per acoustic tick: the shears, four transport colours and two face colours. It ran with the same bank,
boundary and arrival, from rest, against the acoustic law, for 6 turns.
- The face ticks moved nothing on this exact-gradient flow.
- The two laws agree at the boundary, and the banks agree, through turn 5. Meanwhile the transport changes the
  interior pressures at 5, 13, 23 and 31 of 36 vertices (turns 2–5).
- At turn 6 the boundary pressures differ by `[13/512, 27/1024)` and `[7/256, 29/1024)`. The two differences are
  unequal, so the transport, executed colour by colour, does not keep the arrival's mirror symmetry. Under the full
  law the contact line would not stay silent: its silence here is the acoustic law's, with the transport `B(u, s)`
  open.
- The full law's exact carrier reached `2^9113·3·17^597·73^624·847984987` in one denominator by turn 6 (15447 bits).
  The acoustic passage's bank state carries 22 bits after its sixth tick (the development read). Turn 6 took 41 s of the run's 47 s. A seventh turn
  was not run: the medium's charted solve on a declared lattice is the owed term, not a larger deadline.


## 3. Refusals kept

- `CrossMediumPassage::remount` refuses a founding declaration (medium, placement, founding bank, reservoir) other
  than the one its continuation carries.
- `CrossMediumPassage::remount` refuses the full medium. Its return owes the transport's variation `B(δu, ·)` and the
  finite cross term `B(δu, δv)`, and no frozen-advector return is admitted (Codex's condition 1). The residual is
  measured instead (§2, the open residual).
- `Bank::found` refuses a singular capacity, a storage form that is not full rank (F9), and a weight off a dyadic grain.
  Every successor is checked again.
- `returned` refuses a perception produced under another law: a return uses its producing operands.
- The return's chart refuses to be used unless its forward reproduces every executed tick exactly; the stream refuses
  a perception whose streamed `φ` is not the executed passage's.
- `deposit`, `recompared` and `finite_return` refuse, before any probe or mutation, a source that is not the very object
  the comparison was issued for (weak pointer identity; a reconstructed source is refused, a dropped one is named
  unavailable) and an arrival off the torus (`FluidError::Shape`). They then require the numerical reproduction as a
  second guard: `deposit` and `recompared` check the issued `φ` and the full `g`; `finite_return` checks both
  perceptions' `φ` and full `g`.
- `deposit` refuses a step that is not admitted at the material it publishes before its halved step lands nothing at the
  bank's grains. The halving ends by the grain law (below), with no literal bound.
- `returned`, `deposit` and `finite_return` refuse a perception or a return another producer issued, or one issued
  under a law the producer has since replaced; `recompared` refuses a perception of another declaration.
- `PressurePort::attach` refuses a repeated vertex, a bank whose port count is not the boundary's, the complex fibre,
  and the loaded ring (the Holarchy owner's refusal, G2).
- `tick_with_port` refuses an arrival off the shear tick: a source acts in the divergence shear.
- `finite_return` refuses two passages of different arrivals, a return issued for another comparison, and a
  perception of another founding declaration.


## 4. What this checkpoint does not claim (Codex's condition 5)

[definition] What this checkpoint does not claim. Each item stays open at its owner.
- **The HNN thermal join.** The passage books its heat to an ideal reservoir (G13's scope). It is not the HNN's thermal
  join, which consumes actual word, deposition, pump and dissipative work through shared thermal ports.
- **The carried phase comparison's physical consumer.** The mode charts read phase and whole turns. The declared
  comparison is the face's modulus, so nothing consumes the phase as a comparison.
- **Moving support.** The support is fixed, so measure and whole-fibre transport are not touched.
- **Coupled finite-bath evolution.** The bath is ideal, and no temperature moves.
- **The full medium's return.** The transport `B(u, s)` and its finite cross term are outside the acoustic law. Their
  return is open, and their size on this passage is measured, not modelled.
- **Generic `HolonLaw` media.** The passage runs the acoustic medium and any linear parametron bank behind any boundary.
  A third medium cannot join the return, because `HolonLaw` has no tangent facet: the return's chart is
  the acoustic medium's and the bank's, checked against their executed ticks. That facet is the missing term.
- **Prediction.** On a linear globe the news is the forced response, so learning from it is habituation (§1).
- **Dormant-mode reconstruction, shape selection and speech.** None is claimed (Codex's condition 2).
- **Charts that move.** The declared receiving family is fixed at the founding. A receiver whose charts follow the
  learned lines would need its own transport square.


## 5. Lean obligations (#62)

Owed in #62, none written here:
- the ring behind a boundary is Dirac (`f_P + Pᵀ f_x = 0`, `e_x = C f_ẋ + e_R + P e_P`, power neutral and Lagrangian);
- the boundary port's joint midpoint equals its parts';
- the acoustic law is the full law's motion on exact-gradient flows, less `B(u, s)`;
- the news is the forced passage for a linear tick (`executed − free = run(0, a)`);
- the finite return identity with its cross term, for a midpoint block `S W⁺ = R W + hF·in` whose generator is affine in
  the weights, in its streamed form (`Δφ = ⟨g, Δθ⟩ + Σ⟨n, e − JΔθ⟩ + ½Σ|e|²`, `g_k = Σ⟨n, ∂n/∂w_k⟩`; the column law
  `S J⁺ = R J + (h/2)G′(W + W⁺)`);
- the Gaussian mode chart `φ(Av) = λφ(v)` on a simple quadratic line with `b − a²/4` a rational square;
- Not owed: the step admitted at its exact secant is `Holon/Deposition.certified_step_descends` as it stands. Its
  hypothesis `hmodel` is the quadratic model at the point taken, which holds with equality at `C = C_η`, and
  `hstep` is `ηC_η ≤ a`.
- The grain landing at a holon locus reads `HNN/LatticeDeposit/Rebase.rebase_lands_of_half_lt`, which is queued for
  its check.
- The halving's end: a dyadic step halved while `η w ≥ u/2` ends within `⌊log₂(2ηw/u)⌋ + 1` halvings, and the step
  it drops moves nothing (shared by `Constitution::lobe`, whose null move is `HNN/Normal.lobe_move_is_null`; the
  count is not stated there).


## 6. Recorded failures checked

Each choice, with the recorded failure it could repeat:
- **An authored routine standing in for learning.** The globe reads modes through the chord's own projectors and
  charts. No routine computes a mode or its content, and the deposit is the existing certified step on the return's
  covector. The arrival's two lines are the fixture's terrain, generated exactly, and no owner reads them.
- **Seen material graded as unseen.** The later arrival is the same arrival, declared as such. Its readings are
  reported as habituation on that arrival, never as generalization.
- **Bits read as progress.** No code length is read. The score's order is reported with every mode's own order beside
  it.
- **A located cause carried unrepaired** (the frozen-advector omission). The passage refuses the full medium. The
  acoustic law's return is exact with its finite cross term, and the omitted transport is measured.
- **An uncertified deposition step.** The step is admitted at its own ray by an exact secant. The storage growth is
  certified by the producer, and the finite identity closes exactly.
- **A refusal answered with a larger limit.** No run was relaunched with a larger deadline, and the halving has no
  literal bound: it ends by the grain law (below).
- **A retained tape** (CLAUDE.md: no per-occurrence state chain or adjoint tape). The first version of the passage kept
  the forced passage's states per tick and swept them backward, with per-tick multipliers; it is replaced by the
  forward-mode stream, which retains `φ`, `g`, the declaration and the source's weak identity, and borrows the source.
  Per-tick receipts are
  receiver output, accounted apart. The test `the_executed_midpoint_map_can_be_singular` records why the exact
  inverse step was not used.
- **A located cause carried unrepaired into a new consumer** (the equal-trajectory counterexample). The comparison
  is bound to the declaration of the law that produced it, so equal primal readings do not stand in for the
  coordinate return.
- **A design thought in the programming language.** The bank is a parametron behind a boundary, the reading is lines
  and their charts, and the move is a landing on a grain.


## 7. Receipts

[Receipts](receipts/2026-10-11-cross-medium/RECEIPT.md), on the worktree's own target with 5 build jobs and 4 test
threads, each run in its own user scope under an 8 GiB aggregate cap:
- **The base.** The gate at the merged base (`492768b2f`) passes check and lints. Its one doctest failure is G14's
  `hnn::port::ReturnCapability` guard (`compile_fail,E0423`, which compiles to E0603): inherited from `f6e99bda0`,
  not a merge seam, and left to G14.
- **The first run of every passage test together** was planned at one to three minutes, unmeasured. It stopped at its
  300 s deadline: incomplete, and not relaunched with a larger one.
  - The development read gave the unit costs: per tick 4–531 ms, rising with the exact carrier (the bank's
    denominator 857 bits by tick 35); one reception 18,676 ms.
  - The located cause: each probe evaluated `θ + ηΔ`, whose stiffness carried the covector's thousand-bit digits.
  - The repair is the declared read: the probe runs at the landed material, the passage is 24 ticks, and the open
    residual is measured over 6 turns.
- **The main test** then ran 65,828 ms of a 150 s projection. On the committed source every touched test passes:
  164, with the development read ignored. The passage tests pass (5) with readings identical line for line, and the
  gate passes check and lints with the inherited doctest failure alone.

