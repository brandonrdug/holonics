//! **The ring's parametron: its mode tick, its storage form, its pump and sheets, its clock, and its
//! junction's reference change** (campaign 2, Lean `HNN/Ring`).
//!
//! [definition] A ring is a complex parametron: it stores, oscillates and locks. Campaign 1 gave each
//! ring its rotor clock and its element (the Cayley step of the storage wave, `hnn::propagation`);
//! campaign 2 gives it its **mode storage** `Q = diag(K, C)` on the pair `(u, w)` of node flux and
//! node velocity in the ring's realified chart (node `k`'s complex amplitude is `u_(2k) + i u_(2k+1)`),
//! from the ring's [`crate::holon::parametron::Parametron`] (`C = BᵀW_C B`, `K = BᵀW_K B`, each on the
//! real and the imaginary coordinate), a dissipation `D` and its pump. It is a **resonator** at the
//! ring's storage port: at every tick the storage wave `β = b_r` the junction sends into the ring's
//! storage drives it through a port of the ring's storage admittance `Y_r`:
//!
//! ```text
//! pump       K_t = K + ⊕_k −2p [[cos ψ_t, sin ψ_t], [sin ψ_t, −cos ψ_t]]      e^(iψ_t) = a² s^t
//! solve      M_t ω = 2C w + h β − h K_t u ,   M_t = 2C + (h/Y) I + h D + (h²/2) K_t
//! state      u′ = u + h ω ,   w′ = 2ω − w                                  (split on 2^(−L_w)ℤ)
//! balance    E_(K_t)(û′, ŵ′) − E_(K_(t−1))(u, w) = pump + port − dissipation + chart + split
//!            pump = ½⟨u, (K_t − K_(t−1)) u⟩ ,   port = (hY/4)(|β|² − |β − (2/Y)ω|²)
//!            dissipation = h⟨ω, D ω⟩ ,   chart = ⟨ω, M_t ω − r⟩ ,   split = E(û′, ŵ′) − E(u′, w′)
//! bound      |chart + split| ≤ ‖ω‖₁ (δ_t ‖r‖∞ + ‖M_t‖∞ u) + (u/2)(‖C(ŵ′ + w′)‖₁ + ‖K_t(û′ + u′)‖₁)
//! ```
//!
//! [proved-derived; implemented-exact] **The executed solve's bound** ([`ResonatorStep::bound`]).
//! The phase's chart `X̂` carries the certificate every chart of the word carries (the element's
//! and the contact's, `hnn::chart`): `δ_t = ‖1 − M_t X̂‖∞`, zero for the exact inverse. The element
//! reads its chart's image unsplit, so its bound is `‖x̄‖₁ δ ‖operand‖∞`; the resonator carries its
//! solved rate on `2^(−L_w)ℤ` before the state reads it, as the contact carries its `ζ`, so the
//! bound gains the split's term: `M_t ω − r = M_t(ω − X̂ r) − (1 − M_t X̂) r`, and error feedback
//! keeps `|ω − X̂ r|∞ < u = 2^(−L_w)` (the two remainders lie in one half-open cell), hence
//! `|⟨ω, M_t ω − r⟩| ≤ ‖ω‖₁ (δ_t ‖r‖∞ + ‖M_t‖∞ u)` with `‖·‖∞` the largest absolute row sum. The
//! state's split is `E(û′, ŵ′) − E(u′, w′) = ½⟨ŵ′ − w′, C(ŵ′ + w′)⟩ + ½⟨û′ − u′, K_t(û′ + u′)⟩` with
//! each coordinate within `u`, the contact's split bound. Under the exact law both terms and the
//! bound are zero (Lean `HNN/Ring.{loaded_solve_chart_bound, loaded_state_split_bound}`). The
//! chart term no longer absorbs a wrong solve: an executed rate off the certified chart leaves its
//! chart term above the bound, and [`ResonatorStep::closes`],
//! `hnn::word::{FieldBalance, WordBalance}::closes` refuse it.
//!
//! [proved-derived; implemented-exact] **Its laws** (Lean `HNN/Ring`). Closed, lossless and unpumped,
//! the tick keeps its storage form, sign included: `UᵀQU = Q` (`ring_tick_conserves_mode_energy`),
//! and the descriptor form solved here conserves `E_Q` without `C⁻¹`
//! (`ring_descriptor_tick_conserves`). Its operator is positive definite with its port and
//! `C, D, K ⪰ 0` (`ring_cayley_denominator_nonsingular`); a pumped `K_t` may be indefinite, so each
//! pump phase is certified by its signed form `2C + hD + (h²/2) K_t ⪰ 0`, which bounds `⟨v, M_t v⟩`
//! below by `(h/Y)|v|²` (the contact's certificate, `HNN/Contact.contact_boost_solve_or_singular_direction`),
//! and refused otherwise ([`ResonatorMaterial::certify`]). The executed tick closes exactly with
//! every term stated (`ring_tick_executed_energy_balance`, [`ResonatorStep::closes`]). The pump reads
//! the doubled phase: invariant under the half-turn (`pump_half_turn_invariant`) and blind to the two
//! sheets of its axis `a = e^(iφ)`, `ψ = 2φ` (`pump_blind_to_sheets`); a node's **sheet** is its
//! amplitude's side of the axis, the threshold of its in-phase projection, the Ising face of the
//! locked sheets whose threshold is the perceptron (`locked_sheet_receiver_face`,
//! [`sheets`]).
//!
//! [definition; agent-inferred] **The resonator is loaded at the ring storage port.** The junction
//! sends `(b,c)` to the ring element, which returns `e`; the resonator is driven by that carried
//! element output and returns `s′ = e − (2/Y)ω` to the ring's next storage. The return composes the
//! resonator's two-state recurrence before the element and junction transposes. Its port work
//! `P_r = (hY/4)(|e|² − |s′|²)` cancels the field's signed loaded-port term `−P_r`; the remaining
//! split and solve-chart residuals stay explicit. The mode state is word-local and is dropped with
//! the word; the constitution's gains alone may persist through deposition. A ring without a
//! declared resonator retains the earlier element path exactly. All material is read at the
//! producing cut, and the pump selects its predeclared phase within the word:
//!
//! ```text
//! b = 2v − s, c = v − s                 junction Swing
//! e = element(b, c)                    the existing passive/skew/contrast element
//! M_t = 2C + (h/Y)I + hD + (h²/2)K_t
//! M_t ω = 2Cw + h e − hK_t u           the resonator's local solve
//! u′ = u + hω, w′ = 2ω − w
//! s′ = e − (2/Y)ω                      the returned wave reaches the next junction
//!
//! return, with covectors on (s′, u′, w′), the resonator reversed before the element:
//! z̄ = h ū′ + 2w̄′ − (2/Y)s̄′, r̄ = X_tᵀ z̄
//! ē = s̄′ + h r̄, ū = ū′ − hK_tᵀr̄, w̄ = −w̄′ + 2Cᵀr̄
//! material variation = ⟨r̄, 2δC(w−ω) − hδDω − hδK_t(u+hω/2)⟩
//! ```
//!
//! The field's wave-energy change across `e → s′` is the negative of the resonator's port work;
//! their sum closes with pump, dissipation, chart and split terms. The executed element output is
//! carried before it drives the resonator. A carried returned wave has a separate remainder and
//! wave-energy split residual in the field identity; the resonator's own state-energy split keeps
//! its meaning. The source-opening remainder stays with the element's error-feedback stream, and
//! the inserted returned-wave stream starts at zero remainder: the declared composition of the two
//! lattice charts, with every remaining and released term counted, not a uniqueness claim about
//! chart choice. `X_t` is the solve actually executed: the exact inverse law and the declared chart
//! pullback keep their separate scopes, and a rounding is not differentiated as a smooth map.
//! Reached material covectors enter the current deposition consumer and change a later word.
//!
//! [definition; agent-inferred] **The declared material family.** Each loaded ring carries four
//! real scalar amplitudes on its locus lattice: `C = g_C² C₀`, `K = g_K² K₀`, `D = g_D² D₀` and the
//! pump strength `p = g_P² p₀`. The bases, pump axis and pump step are immutable declaration
//! operands. The gain covectors contract the material variation with `2g` times its base, which
//! keeps `C, D` positive semidefinite and the signed stiffness base. A gain never reaches zero by
//! deposition: a step whose carried gain would be `≤ 0` carries it to `⌊(q + 1)/2⌋ 2^(−L)` for
//! `g = q 2^(−L)` (`g/2` for even `q`, toward `g` for odd `q`, holding at `q = 1`; Lean
//! `HNN/Ring.gain_backtrack_midpoint`), and the deposit receipt names each substitution
//! (`DepositReading::backtracks`); releasing a family belongs to campaign 3's collapse law. The gain
//! lattice follows the lattice rule with the ring's realified width as its fan-in
//! (`field::lattice_exponent`). Deposition re-certifies every pump phase before atomic publication
//! and refuses a failing candidate. This is the admitted learning family, not a claim of arbitrary
//! matrix or clock learning; the retained gains, their remainders and statistics are counted in the
//! constitution, and the next word reads them. [historical] The source: campaign 2's resonator
//! received the junction wave but returned none, and no comparison covector reached its material
//! (September 26; its receipt, the fixed source-ring family losing to the default field, is in
//! `research/records/2026-09-26_THE_RESONATOR_RETURNS_ITS_WAVE_AND_THE_COMPARISON_REACHES_ITS_MATERIAL.md`).
//!
//! [definition; agent-inferred] **The pump's phases are finite.** The pump carrier advances by a
//! declared rational rotation per tick; the only rational rotations of finite order in the plane are
//! the quarter turns, so the pump's step is one of them ([`PumpStep`]) and a word visits at most four
//! pump phases, each with its own operator and chart. A pump of infinite order would give each tick
//! its own operator; it is not declared.
//!
//! [proved-derived; implemented-exact] **The clock.** The ring's rotor steps `1/d` of a turn per
//! micro-step, its clock the navigator's (`hnn::field::Ring::clock_at`); over a passage of cells its
//! arrivals on its section (the lift's multiples of `d`) are its epoch ticks, `(r + N)/d` of them
//! from residue `r` after `N` micro-steps (`ring_crossings_are_epoch_ticks`, the owner
//! [`crate::holon::parametron::ring_crossings`]). They are read by the aeon owner: the epochs of the
//! passage's aeon at the ring section (`aeon::epochs` at `aeon::ClockLift::ring_section`, read at
//! the aeon's boundary by `hnn::retention::aeon_readings`), and cell by cell they are the carries
//! the ring sends down the carry chain (`hnn::field::Field::selective_step`). [agent-inferred, U5]
//! The walk that counted them micro-step by micro-step here (`RingClock`, at `e5eb7304`) duplicated
//! that owner and had no library consumer; it is retired.
//!
//! [proved-derived; implemented-exact] **The pump's period is a cycle** ([`PumpDeclaration::clock`],
//! [`PumpDeclaration::period`]). The pump's clock is one circle of the step's order; the pump phase
//! at word tick `t` is its torus point, the carrier there is `a² s^t`, and the aeon of `t` ticks is an
//! `aeon::Cycle` exactly when the order divides `t`, exactly when `s^t = 1` (Lean
//! `pump_period_is_cycle`). The card reads the same torus point as `t mod order`.
//!
//! [definition; re-derived September 29] **The parametron re-derived** (`docs/ELEMENTARY_OBJECTS.md`
//! §5; the [record](../../../../research/records/2026-09-29_THE_PARAMETRON_RE_DERIVED_THE_PUMP_READS_RELATIVE_PHASE_AND_THE_FLOQUET_CERTIFICATE_DECIDES_THE_LOCK.md);
//! Lean `HNN/Floquet`, `Objects/ParametronLock`). **The pump is a periodic modulation of the
//! constitution** ([`PumpSchedule`]): one carrier a tick of its period, each adding the reflection
//! block `−2p R_(ψ_t)` to every node's stiffness. A declared pump is the schedule `a² s^t`
//! ([`PumpSchedule::declared`]); the cells crossing the ring's section modulate it, one tick a
//! crossing, its carrier `(a² s^t)·c_t` ([`PumpSchedule::modulated`], run by
//! [`ResonatorOperands::scheduled`] on an unpumped material, each tick certified by its signed form
//! as a declared pump's phase is).
//!
//! [proved-derived; implemented-exact] **The Floquet monodromy** ([`Floquet`]). The executed tick is
//! linear in the state `x = (u, w)`, and one period composes the transport around the pump's cycle:
//!
//! ```text
//! tick         x′ = T_t x,  T_t = [[I − h²X_tK_t, 2hX_tC], [−2hX_tK_t, 4X_tC − I]]     X_t the executed solve
//! monodromy    M_T = T_(T−1) ⋯ T_0                                                      the law's inverse, or the chart's matrix
//! placement    q(s) = (1 − s)^n χ(r(1 + s)/(1 − s)) = ∏_i ((r − μ_i) + (r + μ_i)s)      #{|μ| > r} = right(q), #{|μ| = r} = axis(q) + n − deg q
//! certificate  G ≻ 0 and ρ²G − M_TᵀGM_T ⪰ 0, each by inertia  ⇒  E_G(M_T^m x) ≤ ρ^(2m) E_G(x)
//! ```
//!
//! `G` is attained by any exterior means and certified inside exactly ([`Floquet::certify`] trusts
//! nothing of how it was attained); the exterior means offered is the exact Stein solve
//! `M_TᵀGM_T − ρ²G = −ρ²I` ([`attain_metric`]), whose solution is `Σ_k (M_T/ρ)^(kᵀ)(M_T/ρ)^k ≻ 0`
//! when every multiplier lies inside `|μ| = ρ`. [`Floquet::decide`] reads the placement at the unit
//! circle: **passive** (all inside; certified at `ρ = 1`), **the edge** (none outside, some on it; a
//! turn or a shear, certified at `ρ = 1 + 2^(−g)`), or **growing** (one outside; the spectral radius
//! enclosed at the grain by bisection on the placement, `lower` reached by a multiplier, certified
//! at `ρ = upper`). A standing pump's multiplier is one exactly where its stiffness is singular
//! (Lean `standing_fixed_point_iff`), on the in-phase axis at `k − 2p = 0`; below it the storage form
//! is itself a certificate at `ρ = 1` (`storage_form_certifies_passive`).
//!
//! [proved-derived; implemented-exact] **The consumer** ([`Floquet::bound`], [`FloquetBound::reach`];
//! Lean `HNN/Floquet.{floquet_tick_product, floquet_metric_change}`). The constitution's certified
//! step reads the gain through a pumped resonator as
//!
//! ```text
//! |x_(τ+s)|² ≤ (γ_hi/γ_lo) · max_(0 ≤ o < T) ρ^(2m_o) (max_t σ_t²)^(s − T m_o) · |x_τ|²,   m_o = ⌊(s − o)/T⌋
//! γ_lo I ⪯ G ⪯ γ_hi I,   T_tᵀGT_t ⪯ σ_t²G        each by inertia at a dyadic grain
//! ```
//!
//! where the passive medium's factor is one. The consumer equation: in the gain `κ²` of a loaded
//! resonator at ring `r` (`hnn::constitution`'s header, "resonator r", the channel's with
//! `G = 2Y_r`), each term of `Σ_j Σ_(τ < T_j) (1 + ω)^(2(T_j − τ − 1))` is multiplied by
//! `reach_r(T_j − τ)`, the resonator's certified factor over the ticks its state carries the
//! difference, and every other locus's gain through that ring by the same factor. Until the
//! constitution reads it, a linear step through a pumped resonator stays refused
//! (`HnnError::UncertifiedGain`).
//!
//! [proved-derived; implemented-exact] **Phase-sensitive amplification, read at the locked sheet**
//! ([`lock`]; Lean `pumped_inphase_axis`, `inphase_growing`, `inphase_squeezed`,
//! `inphase_growing_coordinate`, `cayley_tick_eigen`). Past the bifurcation the in-phase axis
//! `a = e^(iψ/2)` boosts (its phase plane holds the growing and the squeezed quadratures) and the
//! quadrature turns; the sheet the executed passage reaches is the sign of the seed's growing
//! coordinate, `sign cos(φ_in − ψ/2)` for a seed on the displacement. It is linear, then threshold:
//! odd under the half-turn of the seed.
//!
//! [proved-derived; implemented-exact] **The relative phase is read by the pump**
//! ([`ReceivingBank`], [`BankReading`]; Lean `reflection_mul_reflection`,
//! `reflection_pair_trace_carriers`, `no_linear_threshold_reads_relative_phase`). A relative phase
//! `Re(z_a z̄_b)` is even under the half-turn, so no linear reading followed by a threshold reads
//! it. The law's quadratic place is the pump: two ticks whose carriers the crossing cells modulate
//! compose two reflections, whose product is the turn by the cells' relative phase (trace
//! `2Re(c_a c̄_b)`), the square law; the bifurcation is the threshold. A bank of receiving
//! parametrons at declared pump phases (member `j`: axis `1`, step `i^j`, carriers
//! `(c_e, i^j c_l)`) locks at the member whose declared phase aligns the two cells, and every other
//! member is certified silent; its class is that member. [agent-inferred] The bank's pump strength
//! sits in its locking range, the strengths at which the aligned member grows and no misaligned
//! member does: the aligned member grows exactly past the standing bifurcation (its two ticks are
//! the standing pump's), and the nearest misaligned member only past a strength bracketed in
//! development in `(361/512, 725/1024]`; the declared `p = 5/8` lies between.
//!
//! [proved-derived; implemented-exact, September 29] **The passage's monodromy: the bank reads a
//! superposed passage** ([`ReceivingBank::read_turn`], [`turn`], [`Growth`]; Lean
//! `HNN/FloquetPassage`; the [record](../../../../research/records/2026-09-29_THE_BANK_READS_A_SUPERPOSED_PASSAGE_THE_LOCKS_CONTINUE_A_SPECTRAL_LINE_AND_THE_ORDER_TWO_TERRAIN_STAYS_AT_THE_MARGINAL.md)).
//! The receiving ring holds the passage superposed: every datum placed at its residue through the
//! source port, `Σ_k P^(τ − c_k) E u_k` (`hnn::moment`). As the ring turns on, its nodes cross the
//! section one a tick, node `d − 1 − t` at tick `t` (the passage in its own time order around the
//! cycle of the turn), and each crossing pumps the receiving parametron: the reflection at the
//! node's placed amplitude `z`, scaled by `|z|` ([`PumpSchedule::placed`]). The passage's monodromy
//! is the ordered product of those pumped ticks over one turn:
//!
//! ```text
//! crossing     K_t = K − 2p R(a² s^t z_t),  R(c) = [[Re c, Im c], [Im c, −Re c]]      each tick certified by its signed form
//! monodromy    M = T_(d−1) ⋯ T_0 = N/Δ                                              on integers: T_t = N_t/L_t, Δ = ∏ L_t
//! growth       lower ≤ ρ(M) < upper,  upper − lower ≤ upper·2^(−g)                    Schur–Cohn on det(Δμ − N)
//! second order R_u Rot_v R_w = Rot(u v̄ w̄);  2 Re Σ_t w_t conj(Σ_(s<t) w_s) = |Σ w|² − Σ |w|²   (the kicked chart)
//! ```
//!
//! - **What the growth reads.** In the kicked chart two crossings separated by the ring's transport
//!   compose to the turn by their relative phase less the transport (Lean
//!   `reflection_transport_reflection_carriers`), and one crossing more pairs the new crossing with
//!   every earlier one (`kick_coeff_two`): over the whole passage the monodromy's second order is
//!   `Σ_(t<n) Σ_(s<t) Rot(v^(n−t) v̄^(t−s) v^s u_t ū_s)` (`passage_coeff_two`), the passage's relative
//!   phases read at the ring's parametric resonance, and at a whole turn its trace is the passage's
//!   power spectrum there (`pair_sum_power_spectrum`). The square law is the pump's; the bifurcation
//!   is the threshold. The executed law's own second order is owed (#62).
//! - **The bank's members.** The declared bank's member `j` (axis `1`, step `i^j`) reads the passage
//!   modulated by `i^(jt)`: its frequency shifted by `j` quarter turns. A member reads a turn only
//!   when its pump's period divides the turn, so the turn is a cycle of its clock and the product
//!   is a Floquet monodromy. The bank's joint monodromy is the members' block sum, and its growth
//!   the largest member's.
//! - **Known truth: a spectral line** (the owner's tests). On a line of unit cells stepping one
//!   quarter-turn class `j` a crossing, every member's reading depends only on `m − j (mod 4)`: the
//!   line's own member (a standing pump) grows, the two quarter-turn neighbours (nearest the node's
//!   parametric resonance) grow more, and the half-turn partner is certified silent, so the lock
//!   pattern names the line's class. With a crossing left open, the candidate completing the line
//!   reads the joint growth strictly above every other: the lock's flip continues the line.
//! - **The growth's realization** [definition; agent-inferred]. Every enclosure is decided on
//!   integers: the monodromy as `N/Δ`, its characteristic polynomial by the Faddeev–LeVerrier
//!   recurrence with exact divisions, the multipliers of `M` as the roots of `det(Δμ − N)`, each
//!   bisection step the Schur–Cohn test `ρ < r` (every root strictly inside the disc). The bracket is
//!   attained on the polynomial shifted to `ATTAINMENT_BITS` bits and certified by two exact tests;
//!   the turn's certificate attains its metric by the exact Stein solve of the monodromy rounded at
//!   the same bits and certifies it by inertia on the exact monodromy. What is attained is trusted
//!   nowhere.
//!
//! [historical; September 30, batch H] **The bank's face is retired from Rust** (source at
//! [`f5fd8f3b`](https://github.com/brandonrdug/holonics/blob/f5fd8f3b/crates/holonics/src/hnn/ring.rs):
//! `ReceivingBank::{transport, chart}`, `BankChart`, `Resonance`). It read the lock at a declared
//! temperature, candidate `x` weighing the bank's second-order reading
//! `A = Σ_m p_m² (|W⁺_m|² + |W⁻_m|²)` of its passage (`W^±_m = Σ_t a_m² s_m^t ζ^(±t) z_t`,
//! `ζ = v̄²`, `v` the node's lossless Cayley multiplier `(2 + ihω)/(2 − ihω)`) and the station's
//! face `θ_x = A(x)/Σ_y A(y)`; its descent direction met the executed decision's at cosine `39/512`
//! (the [diagnosis](../../../../research/records/2026-09-30_THE_LEARNING_FAILURE_DIAGNOSED_THE_TRAINED_COMPARISON_IS_NOT_THE_ONE_THE_RELEASE_EXECUTES.md)
//! §3), and the release's own comparison replaced it (`hnn::executed`, the covector below). Its
//! laws stay in Lean `HNN/BankFace` (`member_amplitude_ray`, `resonance_gain`, `flip_reflection`,
//! `flip_rotation`, `sideband_pair_sum`), its readings on the spectral line in the
//! [bank's learning path record](../../../../research/records/2026-09-29_THE_BANKS_LEARNING_PATH_PINNED_BEFORE_ITS_RUNS.md).
//! What stays here: the executed growth reads a passage and its conjugate alike (Lean
//! `flip_reflection`; the owner's test `the_executed_turn_reads_a_passage_and_its_conjugate_alike`:
//! member `m` on `z` and member `−m` on `z̄` have one characteristic polynomial, where the kicked
//! chart's traces differ). The bank's members are declared (the parametron record's bank), not loci
//! of the constitution: a pumped ring's own gains are held by the certified step's law until a
//! certificate covers the monodromy along their ray (`hnn::constitution`, "The pumped medium's
//! reach"; #62).
//!
//! [proved-derived; implemented-exact, September 30] **The executed growth's covector**
//! ([`ReceivingBank::read_turn_covector`], [`dominant_multiplier`], [`MemberCovector`];
//! `hnn::executed`; Lean `HNN/ExecutedComparison`; the
//! [diagnosis record](../../../../research/records/2026-09-30_THE_LEARNING_FAILURE_DIAGNOSED_THE_TRAINED_COMPARISON_IS_NOT_THE_ONE_THE_RELEASE_EXECUTES.md)
//! §5). The release decides by the largest member's executed growth, so its learning signal is the
//! derivative of `log ρ(M)` through the executed tick and its solve, where it exists:
//!
//! ```text
//! variation    ΔM = Σ_t T_(>t) ΔT_t T_(<t),  ΔT_t through ΔX_t = −X_t ΔM_t X_t, ΔM_t = (h²/2)ΔK_t
//! simple root  D log|μ|[ΔM] = Re(ℓᵀ ΔM r / (μ ℓᵀ r)),   r, ℓᵀ a column and a row of adj(μ − M)
//! per crossing ∂ log|μ| / ∂ Re z_t = Re(b_tᵀ ∂T_t f_t / (μ ℓᵀr)) = Re(a_tᵀ ∂K_t r_t / (μ ℓᵀr))
//! ```
//!
//! - **Where it is valid.** Only at a certified simple dominant multiplier: its disk passes the
//!   Krawczyk test (`ratio::disk`; exactly one simple root inside), is real or disjoint from its
//!   conjugate (a conjugate pair moves its modulus together), and every other multiplier lies
//!   strictly inside a circle below its modulus (every root isolated in disjoint disks, or the
//!   exact placement count). Otherwise the member's covector is a typed refusal
//!   ([`CovectorRefusal`]): a collision (a multiple root, or roots too close for the precision), a
//!   tie in modulus, or a defective eigen-pairing. Nothing is guessed at a refusal.
//! - **The joint's active branches.** `max_m ρ_m` has a derivative only where one member attains
//!   it; every member whose enclosure reaches the joint's lower end is returned as a branch, and the
//!   max comparison's consumer reads them all (`hnn::executed`).
//! - **Exact, then enclosed.** The monodromy, its variation and its characteristic polynomial are
//!   exact; the multiplier and the eigenvectors are algebraic and enclosed in disks with exact dyadic
//!   endpoints, so every covector entry is an enclosure. Three routes of one number agree on every
//!   tested turn: the covector paired with a move, the eigen-pairing on the exact variation, and the
//!   trace `tr(adj(μ − M)ΔM)/(μχ′(μ))`; the forward (dual) and reverse (prefix–suffix) variations are
//!   equal exactly ([`ReceivingBank::turn_variation`], [`ReceivingBank::directional_routes`]).
//! - [agent-inferred] The operands are the turn's own and transient; nothing is retained.
//!
//! [proved-derived; implemented-exact] **The reference change at a junction port**
//! (`port_scattering`, the tests' reading). A wave arriving at port `p` of a junction meets the rest of the junction as
//! one reference admittance `G_rest = W − G_p`: it reflects `Γ = (G_p − G_rest)/(G_p + G_rest)` and
//! transmits the power fraction `T = 4G_p G_rest/(G_p + G_rest)²` into the other ports, `Γ² + T = 1`
//! (`two_port_reference_balance`); the executed Swing returns exactly `Γ` and `1 + Γ`.
//!
//! | Lean `HNN/Ring` | Rust |
//! |---|---|
//! | `cayley_preserves_form`, `ring_generator_qSkew`, `ring_tick_conserves_mode_energy`, `ring_descriptor_tick_conserves` | [`ResonatorOperands::step`] (closed and lossless in the tests) |
//! | `ring_cayley_denominator_nonsingular`, `ring_harmonic_mode_singular` | [`ResonatorMaterial::certify`] |
//! | `ring_tick_port_balance`, `ring_tick_executed_energy_balance` | [`ResonatorStep`], [`ResonatorStep::closes`] |
//! | `loaded_word_stage_balance`, `loaded_tick_executed_interconnection_balance` | [`ResonatorOperands::step`], `hnn::word::{FieldBalance, WordBalance}` |
//! | `loaded_tick_adjoint_pairing`, `loaded_material_rate_tangent`, `loaded_tick_material_variation` | [`ResonatorOperands::solve_transpose`], `hnn::port::Word::pull_back`, `hnn::reference::compose` |
//! | `loaded_gain_family_increment`, `loaded_gains_preserve_storage_dissipation`, `ring_material_commit_work` | [`ResonatorMaterial::with_gains`], `hnn::constitution::Constitution::deposited`, `hnn::word::PowerForm::deposition_work` |
//! | `two_port_reference_balance` | `port_scattering`, `PortScattering` (the tests' readings of the executed Swing) |
//! | `ring_crossings_are_epoch_ticks` | `aeon::epochs` at `aeon::ClockLift::ring_section`, read by `hnn::retention::aeon_readings` |
//! | `pump_period_is_cycle` | [`PumpDeclaration::clock`], [`PumpDeclaration::phase_at`], [`PumpDeclaration::period`], [`ResonatorOperands::phase_at`] |
//! | `pump_half_turn_invariant`, `pump_blind_to_sheets`, `locked_sheet_receiver_face` | [`PumpDeclaration`], [`sheets`] |
//! | `loaded_solve_chart_bound`, `loaded_state_split_bound` (with `abs_mulVec_le_rowNorm`, `abs_dot_le_l1`) | [`ResonatorStep::bound`], [`ResonatorStep::closes`] |
//! | `gain_backtrack_midpoint` | `hnn::constitution::GainBacktrack`, [`ResonatorMaterial::with_gains`] |
//! | `HNN/Floquet.{energy_transport, certificate_reading, floquet_energy_step, floquet_energy_iterate, floquet_passive}` | [`Floquet::certify`], `FloquetCertificate::energy_factor` (the tests') |
//! | `HNN/Floquet.{floquet_tick_product, floquet_metric_change}` (the consumer equation) | [`Floquet::bound`], [`FloquetBound::reach`] |
//! | `HNN/Floquet.{standing_fixed_point_iff, storage_form_certifies_passive, pumped_inphase_axis, pumped_quadrature_axis}` | [`Floquet::decide`], [`Floquet::placement`] |
//! | `HNN/Floquet.{inphase_growing, inphase_squeezed, inphase_growing_coordinate, quadrature_turns, cayley_eigen, cayley_tick_eigen}` | [`lock`], [`LockedSheets`] |
//! | `HNN/Floquet.{reflection_sq, reflection_mul_reflection, reflection_pair_trace, reflection_pair_trace_carriers, relativePairing_halfTurn, no_linear_threshold_reads_relative_phase}` | [`PumpSchedule::modulated`], [`ReceivingBank::read`], [`BankReading::class`] |
//! | `Objects/ParametronLock` (the lock's exchange polynomial, capacity as lock count, the winding as the carry, coupled locks, modal hearing) | the guide's §5; no Rust consumer beyond the bank's lock pattern |
//! | `HNN/FloquetPassage.{reflection_mul_rotation, rotation_mul_reflection, reflection_transport_reflection, reflection_transport_reflection_carriers, rotation_trace_carrier, kick_coeff_zero, kick_coeff_one, kick_coeff_two, passage_coeff_zero, passage_coeff_one, passage_coeff_two, pair_sum_power_spectrum}` (the passage's monodromy at second order, the kicked chart) | [`PumpSchedule::placed`], [`ReceivingBank::read_turn`], [`turn`] |
//! | `Objects/ParametronLock.lockFace_logistic` (`θ = a/(a + K) > ½ ⇔ a > K`) | [`Growth::exceeds`] (the lock's flip on exact enclosures), `hnn::prediction::generate_by_bank` |
//! | `HNN/BankFace.flip_reflection` (the executed turn reads a passage and its conjugate alike) | [`ReceivingBank::read_turn`] (the owner's test); the face's other laws have no Rust consumer since batch H |
//! | `HNN/ExecutedComparison.{product_deriv, simple_root_deriv, log_modulus_deriv}` (the executed growth's covector) | [`ReceivingBank::read_turn_covector`], [`ReceivingBank::turn_variation`], [`ReceivingBank::directional_routes`], [`dominant_multiplier`] |

use num_bigint::{BigInt, BigUint};
use num_traits::{One, Signed, ToPrimitive, Zero};

use crate::aeon::{ClockLift, Cycle};
use crate::hnn::HnnError;
use crate::hnn::chart::{ChartKey, ChartReading, ChartWords, WordLattice, carry, refine};
use crate::hnn::constitution::Lattice;
use crate::hnn::contact::symmetric;
use crate::holon::law::HolonLaw;
use crate::holon::parametron::{Carrier, Parametron, threshold_sheet};
use crate::ratio::algebraic::ExactInterval;
use crate::ratio::disk::{Disk, DyadicDisk, attained_roots, isolate, quotient, root_upper};
use crate::ratio::gaussian::GaussianRat;
use crate::ratio::linear::ExactRatMatrix;
use crate::ratio::linear::inertia::{Inertia, inertia};
use crate::ratio::linear::vector::{add, common_denominator, dot, scale, sub};
use crate::ratio::polynomial::{RationalPolynomial, half_plane_count};
use crate::ratio::{Rat, integer};

mod cayley;
pub use cayley::{CayleyModeFamily, CayleyModeMember};

// -------------------------------------------------------------------------------------------
// the pump

/// [definition] **The pump's step per tick**: a quarter-turn power, the rational rotations of finite
/// order (module header).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PumpStep {
    /// The pump stands.
    Stand,
    /// A quarter turn per tick.
    Quarter,
    /// A half turn per tick.
    Half,
    /// Three quarter turns per tick.
    ThreeQuarters,
}

impl PumpStep {
    /// The pump phases a word visits: the step's order.
    pub fn order(self) -> usize {
        match self {
            Self::Stand => 1,
            Self::Half => 2,
            Self::Quarter | Self::ThreeQuarters => 4,
        }
    }

    fn quarters(self) -> u64 {
        match self {
            Self::Stand => 0,
            Self::Quarter => 1,
            Self::Half => 2,
            Self::ThreeQuarters => 3,
        }
    }
}

/// `(a + ib)(c + id)` on unit carriers.
fn compose(first: &Carrier, second: &Carrier) -> Carrier {
    Carrier::new(
        first.cos() * second.cos() - first.sin() * second.sin(),
        first.cos() * second.sin() + first.sin() * second.cos(),
    )
    .expect("the product of two unit carriers is a unit carrier")
}

/// The quarter turn `i^k`.
fn quarter_turn(k: u64) -> Carrier {
    let (cos, sin) = match k % 4 {
        0 => (1, 0),
        1 => (0, 1),
        2 => (-1, 0),
        _ => (0, -1),
    };
    Carrier::new(integer(cos), integer(sin)).expect("a quarter turn is a unit carrier")
}

/// [definition] **A ring's pump**: its strength `p ≥ 0`, its locking axis `a = e^(iφ)` (a rational
/// point of the circle, whose sheets are `φ` and `φ + π`), and its step per tick. Its carrier at tick
/// `t` is `e^(iψ_t) = a² s^t`: at `t = 0` the pump sits at twice its axis (`pump_blind_to_sheets`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PumpDeclaration {
    strength: Rat,
    axis: Carrier,
    step: PumpStep,
}

impl PumpDeclaration {
    pub fn new(strength: Rat, axis: Carrier, step: PumpStep) -> Result<Self, HnnError> {
        if strength.is_negative() {
            return Err(HnnError::Resonator {
                ring: usize::MAX,
                what: "a pump's strength is nonnegative",
            });
        }
        Ok(Self {
            strength,
            axis,
            step,
        })
    }

    pub fn strength(&self) -> &Rat {
        &self.strength
    }

    pub fn axis(&self) -> &Carrier {
        &self.axis
    }

    pub fn step(&self) -> PumpStep {
        self.step
    }

    /// The same pump family at a new nonnegative strength.
    pub fn with_strength(&self, strength: Rat) -> Result<Self, HnnError> {
        Self::new(strength, self.axis.clone(), self.step)
    }

    /// The pump phases a word visits.
    pub fn phases(&self) -> usize {
        self.step.order()
    }

    /// [definition; agent-inferred, U5] **The pump's clock**: one circle whose period is the step's
    /// order, one micro-step a word tick (`aeon::ClockLift`). Its torus point at tick `t` is the
    /// pump phase ([`PumpDeclaration::phase_at`]), and the aeon of one period is the pump's cycle
    /// ([`PumpDeclaration::period`]).
    pub fn clock(&self) -> ClockLift {
        ClockLift::new(vec![BigUint::from(self.phases())])
            .expect("a pump step's order is at least one tick")
    }

    /// **The pump phase at word tick `t`**: the pump's clock's torus point at `t` (Lean
    /// `Aeon/Clock/Winding.torusPoint`), whose carrier is `a² s^t` ([`PumpDeclaration::carrier`];
    /// Lean `HNN/Ring.pump_period_is_cycle`).
    pub fn phase_at(&self, tick: usize) -> usize {
        self.clock().torus_point(&[BigInt::from(tick)])[0]
            .to_usize()
            .expect("a pump phase lies below the step's order")
    }

    /// [proved-derived; implemented-exact] **The pump's period is a cycle** (`aeon::Cycle`): the
    /// aeon of one period of ticks from rest closes on the pump's clock and reads one whole
    /// winding. Its carrier returns there, `s^order = 1`, and at no fewer ticks: the aeon of `t`
    /// ticks closes exactly when the order divides `t`, exactly when `s^t = 1` (Lean
    /// `HNN/Ring.pump_period_is_cycle`).
    pub fn period(&self) -> Result<Cycle<ClockLift>, HnnError> {
        let clock = self.clock();
        let aeon = clock.forward(vec![BigInt::zero()], &[BigInt::from(self.phases())])?;
        Ok(Cycle::close(&clock, aeon)?)
    }

    /// **The pump carrier** `e^(iψ)` at phase `j`: `a² i^(j·k)`.
    pub fn carrier(&self, phase: usize) -> Carrier {
        let doubled = compose(&self.axis, &self.axis);
        compose(&doubled, &quarter_turn(self.step.quarters() * phase as u64))
    }

    /// **The node block** `−2p [[cos ψ, sin ψ], [sin ψ, −cos ψ]]` the pump adds to a node's `K`
    /// (Lean `HNN/Ring.pumpBlock`, read as `½ zᵀ K z`).
    pub fn block(&self, phase: usize) -> [[Rat; 2]; 2] {
        pump_block(&self.strength, &self.carrier(phase).as_gaussian())
    }
}

/// `−2p R_c`, `R_c = [[Re c, Im c], [Im c, −Re c]]`: at a unit carrier `c = e^(iψ)` the reflection
/// across the pump's axis `ψ/2`, scaled (Lean `HNN/Floquet.reflection`); at a placed amplitude
/// `c = |c| e^(iψ)` the same reflection scaled by `|c|` (module header, "The passage's
/// monodromy").
fn pump_block(strength: &Rat, carrier: &GaussianRat) -> [[Rat; 2]; 2] {
    let twice = integer(-2) * strength;
    [
        [&twice * &carrier.re, &twice * &carrier.im],
        [&twice * &carrier.im, -(&twice * &carrier.re)],
    ]
}

/// [definition; re-derived September 29] **The pump schedule: the pump is a periodic modulation of
/// the constitution** (module header, "The parametron re-derived"). Its strength `p ≥ 0` and one
/// carrier `e^(iψ_t)` per tick of its period: tick `t` adds the reflection block `−2p R_(ψ_t)` to
/// every node's stiffness. A declared pump is the schedule `a² s^t` over its order
/// ([`PumpSchedule::declared`]). A pump whose carriers are multiplied by the carriers of the cells
/// crossing the ring's section is modulated by them ([`PumpSchedule::modulated`]): the cells enter
/// the constitution through the pump, the only place the law reads them quadratically. The cells
/// of a passage enter at their placed amplitudes ([`PumpSchedule::placed`]), each reflection scaled
/// by its cell's `|z_t|`, and a tick no cell crosses is unpumped.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PumpSchedule {
    strength: Rat,
    carriers: Vec<GaussianRat>,
}

impl PumpSchedule {
    /// A schedule of at least one tick at a nonnegative strength, one unit carrier a tick.
    pub fn new(strength: Rat, carriers: Vec<Carrier>) -> Result<Self, HnnError> {
        Self::of_amplitudes(
            strength,
            carriers.iter().map(Carrier::as_gaussian).collect(),
        )
    }

    /// A schedule of at least one tick at a nonnegative strength, one placed amplitude a tick.
    fn of_amplitudes(strength: Rat, carriers: Vec<GaussianRat>) -> Result<Self, HnnError> {
        if strength.is_negative() {
            return Err(HnnError::Resonator {
                ring: usize::MAX,
                what: "a pump's strength is nonnegative",
            });
        }
        if carriers.is_empty() {
            return Err(HnnError::Resonator {
                ring: usize::MAX,
                what: "a pump schedule has at least one tick",
            });
        }
        Ok(Self { strength, carriers })
    }

    /// **The declared pump as a schedule**: `a² s^t` over the step's order.
    pub fn declared(pump: &PumpDeclaration) -> Self {
        Self {
            strength: pump.strength.clone(),
            carriers: (0..pump.phases())
                .map(|phase| pump.carrier(phase).as_gaussian())
                .collect(),
        }
    }

    /// **The declared pump modulated by the crossing cells**: one tick per cell, the carrier at tick
    /// `t` the declared carrier `a² s^t` times the cell's carrier `c_t`. Its period is the cells'.
    pub fn modulated(pump: &PumpDeclaration, cells: &[Carrier]) -> Result<Self, HnnError> {
        Self::placed(
            pump,
            &cells.iter().map(Carrier::as_gaussian).collect::<Vec<_>>(),
        )
    }

    /// [definition; agent-inferred, September 29] **The declared pump modulated by a passage's placed
    /// amplitudes** (module header, "The passage's monodromy"): one tick per crossing, the carrier at
    /// tick `t` the declared carrier `a² s^t` times the amplitude `z_t` crossing the section there,
    /// `|z_t|` scaling the reflection; a zero amplitude leaves its tick unpumped. Its period is the
    /// passage's.
    pub fn placed(pump: &PumpDeclaration, amplitudes: &[GaussianRat]) -> Result<Self, HnnError> {
        Self::of_amplitudes(
            pump.strength.clone(),
            amplitudes
                .iter()
                .enumerate()
                .map(|(tick, amplitude)| {
                    pump.carrier(tick % pump.phases())
                        .as_gaussian()
                        .mul(amplitude)
                })
                .collect(),
        )
    }

    pub fn strength(&self) -> &Rat {
        &self.strength
    }

    /// The ticks of one period.
    pub fn period(&self) -> usize {
        self.carriers.len()
    }

    /// The carrier at word tick `t` (a unit carrier, or a placed amplitude): the schedule's own
    /// clock, `t mod period`.
    pub fn carrier(&self, tick: usize) -> &GaussianRat {
        &self.carriers[tick % self.carriers.len()]
    }

    /// The node block at word tick `t`.
    pub fn block(&self, tick: usize) -> [[Rat; 2]; 2] {
        pump_block(&self.strength, self.carrier(tick))
    }
}

/// `K` with a node block added on every node of the realified width.
fn stiffened(
    stiffness: &ExactRatMatrix,
    block: &[[Rat; 2]; 2],
) -> Result<ExactRatMatrix, HnnError> {
    let n = stiffness.rows();
    Ok(ExactRatMatrix::shaped(
        n,
        n,
        (0..n)
            .map(|i| {
                (0..n)
                    .map(|j| {
                        let base = stiffness.get(i, j).expect("in range").clone();
                        if i / 2 == j / 2 {
                            base + &block[i % 2][j % 2]
                        } else {
                            base
                        }
                    })
                    .collect()
            })
            .collect(),
    )?)
}

/// **A node's sheet**: the half-turn sheet exactly when its amplitude lies on the far side of the
/// axis, `Re(z ā) < 0` (the threshold of its in-phase projection, `Objects/Parametron.sheetReading`
/// relative to the axis). A node on the axis's line reads its locked sheet back
/// (`sheetReading_binaryPhase`).
pub fn sheets(displacement: &[Rat], axis: &Carrier) -> Vec<bool> {
    displacement
        .chunks(2)
        .map(|node| {
            let in_phase =
                &node[0] * axis.cos() + node.get(1).map_or_else(Rat::zero, |y| y * axis.sin());
            threshold_sheet(&in_phase)
        })
        .collect()
}

// -------------------------------------------------------------------------------------------
// the material

/// [definition] **A ring's resonator material** in `Θ`: its storage `C` on the rate, its stiffness `K`
/// on the displacement, its dissipation `D` on the rate (each symmetric on the ring's realified
/// width; `C, D ⪰ 0`), and its pump. The immutable base forms are declared; four squared scalar
/// amplitudes are learned at the ring's loaded port.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResonatorMaterial {
    capacity: ExactRatMatrix,
    stiffness: ExactRatMatrix,
    dissipation: ExactRatMatrix,
    pump: Option<PumpDeclaration>,
    base_capacity: ExactRatMatrix,
    base_stiffness: ExactRatMatrix,
    base_dissipation: ExactRatMatrix,
    base_pump: Option<PumpDeclaration>,
    gains: Vec<Rat>,
    /// Symmetric (alpha=0) nonlinear storage, with its immutable declared coefficient.
    saturation: Option<crate::holon::parametron::SymmetricQuartic>,
    base_saturation: Option<crate::holon::parametron::SymmetricQuartic>,
}

impl ResonatorMaterial {
    /// A resonator from its three forms and its pump, each form checked square and symmetric on one
    /// even width, `C` and `D` positive semidefinite.
    pub fn new(
        capacity: ExactRatMatrix,
        stiffness: ExactRatMatrix,
        dissipation: ExactRatMatrix,
        pump: Option<PumpDeclaration>,
    ) -> Result<Self, HnnError> {
        let n = capacity.rows();
        for form in [&capacity, &stiffness, &dissipation] {
            if form.rows() != n || form.columns() != n {
                return Err(HnnError::Shape {
                    what: "a resonator form (the ring's realified width)",
                    expected: n,
                    found: form.rows(),
                });
            }
        }
        if !n.is_multiple_of(2) {
            return Err(HnnError::Resonator {
                ring: usize::MAX,
                what: "a resonator lives on a realified width (two coordinates per node)",
            });
        }
        for form in [&capacity, &dissipation] {
            if inertia(&symmetric(form)?).negative != 0 {
                return Err(HnnError::Resonator {
                    ring: usize::MAX,
                    what: "a resonator's storage and dissipation are positive semidefinite",
                });
            }
        }
        symmetric(&stiffness)?;
        Ok(Self {
            base_capacity: capacity.clone(),
            base_stiffness: stiffness.clone(),
            base_dissipation: dissipation.clone(),
            base_pump: pump.clone(),
            capacity,
            stiffness,
            dissipation,
            pump,
            gains: vec![Rat::one(); 4],
            saturation: None,
            base_saturation: None,
        })
    }

    /// The trainable amplitudes of the declared storage, stiffness, dissipation and pump forms.
    /// Their squares scale immutable declared bases, so positive semidefiniteness is structural.
    pub fn gains(&self) -> &Vec<Rat> {
        &self.gains
    }

    /// Declare the symmetric nonlinear family on the already certified semidefinite C and D.
    /// The positive loaded-port term (h/Y)I makes its phase solve definite without an inverse of C.
    pub fn with_symmetric_saturation(mut self, coefficient: Rat) -> Result<Self, HnnError> {
        let law = crate::holon::parametron::SymmetricQuartic::new(coefficient)?;
        self.base_saturation = Some(law.clone());
        self.saturation = Some(law);
        self.gains.resize(5, Rat::one());
        self.gains[4] = Rat::one();
        Ok(self)
    }

    pub fn saturation(&self) -> Option<&crate::holon::parametron::SymmetricQuartic> {
        self.saturation.as_ref()
    }

    pub fn base_saturation(&self) -> Option<&crate::holon::parametron::SymmetricQuartic> {
        self.base_saturation.as_ref()
    }

    /// The nonlinear storage face, zero for the quadratic family.
    pub fn quartic_energy(&self, displacement: &[Rat]) -> Result<Rat, HnnError> {
        Ok(self
            .saturation
            .as_ref()
            .map(|law| law.energy(displacement))
            .transpose()?
            .unwrap_or_else(Rat::zero))
    }

    pub fn gain_count(&self) -> usize {
        self.gains.len()
    }

    /// Rebuild the material from its declared forms and squared scalar amplitudes. The caller
    /// certifies the candidate at its ring's hop before publication.
    ///
    /// [definition; agent-inferred] **Every amplitude is positive.** `g` and `−g` give one form
    /// (`g²`), so the positive sheet is the chart; a zero amplitude would zero its family's covector
    /// `2g·feature` for every later word, a release that deposition never makes. A family's release
    /// belongs to campaign 3's collapse law, with its receipt; a deposit step that would carry an
    /// amplitude to `g ≤ 0` backtracks instead (`hnn::constitution::GainBacktrack`). A
    /// nonpositive amplitude is refused here.
    pub fn with_gains(&self, gains: impl AsRef<[Rat]>) -> Result<Self, HnnError> {
        let gains = gains.as_ref().to_vec();
        if gains.len() != self.gain_count() {
            return Err(HnnError::Shape {
                what: "the declared resonator gain family",
                expected: self.gain_count(),
                found: gains.len(),
            });
        }
        if gains.iter().any(|gain| !gain.is_positive()) {
            return Err(HnnError::Resonator {
                ring: usize::MAX,
                what: "a resonator gain amplitude is positive (release belongs to the collapse)",
            });
        }
        let scale = |form: &ExactRatMatrix, gain: &Rat| form.scaled(&(gain * gain));
        let pump = self
            .base_pump
            .as_ref()
            .map(|pump| pump.with_strength(pump.strength() * &gains[3] * &gains[3]))
            .transpose()?;
        Ok(Self {
            capacity: scale(&self.base_capacity, &gains[0]),
            stiffness: scale(&self.base_stiffness, &gains[1]),
            dissipation: scale(&self.base_dissipation, &gains[2]),
            pump,
            base_capacity: self.base_capacity.clone(),
            base_stiffness: self.base_stiffness.clone(),
            base_dissipation: self.base_dissipation.clone(),
            base_pump: self.base_pump.clone(),
            saturation: self
                .base_saturation
                .as_ref()
                .map(|law| {
                    crate::holon::parametron::SymmetricQuartic::new(
                        law.coefficient() * &gains[4] * &gains[4],
                    )
                })
                .transpose()?,
            base_saturation: self.base_saturation.clone(),
            gains,
        })
    }

    /// Immutable declared bases for the four gain coordinates.
    pub fn gain_bases(
        &self,
    ) -> (
        &ExactRatMatrix,
        &ExactRatMatrix,
        &ExactRatMatrix,
        Option<&Rat>,
    ) {
        (
            &self.base_capacity,
            &self.base_stiffness,
            &self.base_dissipation,
            self.base_pump.as_ref().map(PumpDeclaration::strength),
        )
    }

    /// The immutable declared pump chart, before its learned amplitude is applied.
    pub fn base_pump(&self) -> Option<&PumpDeclaration> {
        self.base_pump.as_ref()
    }

    /// The reached RHS-minus-operator variation for each declared gain, at this producing tick.
    /// The reference composition contracts these vectors with the actual transpose-solve carrier.
    pub fn gain_features(
        &self,
        phase: usize,
        hop: &Rat,
        displacement: &[Rat],
        velocity: &[Rat],
        rate: &[Rat],
    ) -> Result<Vec<Vec<Rat>>, HnnError> {
        let nonlinear = self.saturation.is_some();
        let point = if nonlinear {
            displacement.to_vec()
        } else {
            add(displacement, &scale(&(hop / integer(2)), rate))
        };
        let capacity_factor = if nonlinear { integer(2) } else { integer(4) };
        let mut features = vec![
            scale(
                &(capacity_factor * &self.gains[0]),
                &self.base_capacity.apply(&sub(velocity, rate))?,
            ),
            scale(
                &(-integer(2) * hop * &self.gains[1]),
                &self.base_stiffness.apply(&point)?,
            ),
            scale(
                &(-integer(2) * hop * &self.gains[2]),
                &self.base_dissipation.apply(rate)?,
            ),
        ];
        let pump = match &self.base_pump {
            Some(pump) => {
                let unit = pump.with_strength(Rat::one())?;
                let form = stiffened(
                    &ExactRatMatrix::zero(self.width(), self.width())?,
                    &unit.block(phase),
                )?;
                scale(
                    &(-integer(2) * hop * &self.gains[3] * pump.strength()),
                    &form.apply(&point)?,
                )
            }
            None => vec![Rat::zero(); self.width()],
        };
        features.push(pump);
        if let Some(base) = &self.base_saturation {
            features.push(scale(
                &(-integer(2) * hop * &self.gains[4] * base.coefficient()),
                &crate::holon::parametron::SymmetricQuartic::feature(displacement)?,
            ));
        }
        Ok(features)
    }

    /// **The parametron's resonator** (module header): `C = BᵀW_C B` and `K = BᵀW_K B` on the real and
    /// the imaginary coordinate of each node, the dissipation `d·I`, and the pump.
    pub fn of_parametron(
        parametron: &Parametron,
        dissipation: &Rat,
        pump: Option<PumpDeclaration>,
    ) -> Result<Self, HnnError> {
        let realify = |form: ExactRatMatrix| -> Result<ExactRatMatrix, HnnError> {
            let d = form.rows();
            Ok(ExactRatMatrix::shaped(
                2 * d,
                2 * d,
                (0..2 * d)
                    .map(|i| {
                        (0..2 * d)
                            .map(|j| {
                                if i % 2 == j % 2 {
                                    form.get(i / 2, j / 2).expect("in range").clone()
                                } else {
                                    Rat::zero()
                                }
                            })
                            .collect()
                    })
                    .collect(),
            )?)
        };
        let n = 2 * parametron.nodes();
        Self::new(
            realify(parametron.capacitance()?)?,
            realify(parametron.stiffness()?)?,
            ExactRatMatrix::identity(n)?.scaled(dissipation),
            pump,
        )
    }

    pub fn width(&self) -> usize {
        self.capacity.rows()
    }

    /// `C`, `K`, `D`.
    pub fn forms(&self) -> (&ExactRatMatrix, &ExactRatMatrix, &ExactRatMatrix) {
        (&self.capacity, &self.stiffness, &self.dissipation)
    }

    pub fn pump(&self) -> Option<&PumpDeclaration> {
        self.pump.as_ref()
    }

    /// The pump phases a word visits (one unpumped).
    pub fn phases(&self) -> usize {
        self.pump.as_ref().map_or(1, PumpDeclaration::phases)
    }

    /// **The pumped stiffness** `K_j`: `K` with the pump's node block added on every node.
    pub fn pumped_stiffness(&self, phase: usize) -> Result<ExactRatMatrix, HnnError> {
        match &self.pump {
            Some(pump) => stiffened(&self.stiffness, &pump.block(phase)),
            None => Ok(self.stiffness.clone()),
        }
    }

    /// **The resonator's certificate** at hop `h` (module header): at every pump phase the signed
    /// form `2C + hD + (h²/2) K_j` is positive semidefinite, so each phase's operator solves
    /// uniquely; refused with the first phase that is not.
    pub fn certify(&self, ring: usize, step: &Rat) -> Result<(), HnnError> {
        if self.saturation.is_some() {
            // This certifies the loaded solve only. A nonlinear lock needs its period-domain
            // certificate; a positive quartic is not a Floquet or stability certificate.
            return Ok(());
        }
        for phase in 0..self.phases() {
            if !self.signed_form_holds(&self.pumped_stiffness(phase)?, step)? {
                return Err(HnnError::UncertifiedResonator { ring, phase });
            }
        }
        Ok(())
    }

    /// `2C + hD + (h²/2) K ⪰ 0` for one phase's stiffness.
    fn signed_form_holds(&self, stiffness: &ExactRatMatrix, step: &Rat) -> Result<bool, HnnError> {
        let form = self
            .capacity
            .scaled(&integer(2))
            .add(&self.dissipation.scaled(step))?
            .add(&stiffness.scaled(&(step * step / integer(2))))?;
        Ok(inertia(&symmetric(&form)?).negative == 0)
    }

    /// `E_Q(u, w) = ½⟨w, C w⟩ + ½⟨u, K_j u⟩` at pump phase `j`.
    pub fn energy(
        &self,
        phase: usize,
        displacement: &[Rat],
        rate: &[Rat],
    ) -> Result<Rat, HnnError> {
        let stiffness = self.pumped_stiffness(phase)?;
        Ok((dot(rate, &self.capacity.apply(rate)?)
            + dot(displacement, &stiffness.apply(displacement)?))
            / integer(2)
            + self
                .saturation
                .as_ref()
                .map(|law| law.energy(displacement))
                .transpose()?
                .unwrap_or_else(Rat::zero))
    }
}

// -------------------------------------------------------------------------------------------
// the operands at the cut and the tick

/// The executed solve of one pump phase's operator: the exact inverse (the law) or a certified
/// lattice chart (the lattice word) with its reading.
#[derive(Clone, Debug, PartialEq, Eq)]
enum PhaseSolve {
    Exact(ExactRatMatrix),
    Chart(ChartWords),
}

impl PhaseSolve {
    fn apply(&self, vector: &[Rat]) -> Result<Vec<Rat>, HnnError> {
        match self {
            Self::Exact(inverse) => Ok(inverse.apply(vector)?),
            Self::Chart(chart) => chart.apply_factored(vector),
        }
    }

    fn apply_transpose(&self, vector: &[Rat]) -> Result<Vec<Rat>, HnnError> {
        match self {
            Self::Exact(inverse) => Ok(inverse.transpose()?.apply(vector)?),
            Self::Chart(chart) => chart.apply_transpose_factored(vector),
        }
    }

    /// The executed solve as its exact matrix: the law's inverse, or the chart's exact values.
    fn matrix(&self) -> Result<ExactRatMatrix, HnnError> {
        match self {
            Self::Exact(inverse) => Ok(inverse.clone()),
            Self::Chart(chart) => chart.to_matrix(),
        }
    }
}

/// One pump phase's operands: its stiffness `K_j`, its operator `M_j` with its largest absolute
/// row sum `‖M_j‖∞`, and its executed solve.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Phase {
    stiffness: ExactRatMatrix,
    operator: ExactRatMatrix,
    operator_norm: Rat,
    solve: PhaseSolve,
    reading: Option<ResonatorChart>,
    loaded_law: Option<crate::holon::law::ReferenceHolon>,
}

impl Phase {
    /// One phase's operator `M_j = 2C + (h/Y)I + hD + (h²/2)K_j`, its largest absolute row sum and
    /// its executed solve (the exact inverse, or the certified chart on `lattice` from a cold start).
    fn of(
        ring: usize,
        material: &ResonatorMaterial,
        stiffness: ExactRatMatrix,
        admittance: &Rat,
        step: &Rat,
        lattice: Option<&WordLattice>,
        phase: usize,
    ) -> Result<Self, HnnError> {
        let (capacity, _, dissipation) = material.forms();
        let n = material.width();
        let factor = if material.saturation.is_some() {
            integer(1)
        } else {
            integer(2)
        };
        let mut operator = capacity
            .scaled(&factor)
            .add(&ExactRatMatrix::identity(n)?.scaled(&(step / admittance)))?
            .add(&dissipation.scaled(step))?;
        if material.saturation.is_none() {
            operator = operator.add(&stiffness.scaled(&(step * step / integer(2))))?;
        }
        let operator_norm = (0..n)
            .map(|i| {
                operator
                    .row(i)
                    .expect("in range")
                    .iter()
                    .map(|x| x.abs())
                    .sum::<Rat>()
            })
            .max()
            .unwrap_or_else(Rat::zero);
        let (solve, reading) = match lattice {
            None => (PhaseSolve::Exact(operator.inverse()?), None),
            Some(lattice) => {
                let (chart, read): (ChartWords, ChartReading) =
                    refine(ChartKey::Ring(ring), &operator, None, lattice)?;
                (
                    PhaseSolve::Chart(chart),
                    Some(ResonatorChart {
                        ring,
                        phase,
                        certificate: read.certificate,
                        target: read.target,
                        steps: read.steps,
                        lattice_steps: read.lattice_steps,
                    }),
                )
            }
        };
        let loaded_law = material
            .saturation
            .as_ref()
            .map(|saturation| {
                crate::holon::parametron::LoadedParametron::new(
                    capacity.clone(),
                    stiffness.clone(),
                    dissipation.clone(),
                    saturation.clone(),
                    admittance.clone(),
                )?
                .law(step.clone())
            })
            .transpose()?;
        Ok(Self {
            stiffness,
            operator,
            operator_norm,
            solve,
            reading,
            loaded_law,
        })
    }
}

/// [definition] **A resonator chart's reading**: the ring, the pump phase, the certificate
/// `‖1 − M X̂‖∞`, its target and the refinement's steps, with those taken through the operator's lattice read
/// (`hnn::chart` module header, "The step reads the operator on the chart's lattice").
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResonatorChart {
    pub ring: usize,
    pub phase: usize,
    pub certificate: Rat,
    pub target: Rat,
    pub steps: u32,
    pub lattice_steps: u32,
}

/// [definition] **A resonator's operands at a word's cut**: its material, the ring's storage
/// admittance `Y` (its port), the hop `h`, and each pump phase's operator with its executed solve.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResonatorOperands {
    ring: usize,
    material: ResonatorMaterial,
    admittance: Rat,
    step: Rat,
    phases: Vec<Phase>,
    /// A pump schedule in place of the material's declared pump ([`ResonatorOperands::scheduled`]).
    schedule: Option<PumpSchedule>,
}

/// [definition] **One executed resonator tick**: the tick's pump phase, the energy before (at the
/// previous phase's stiffness) and after (the carried state at this phase's), and every term of the
/// executed balance (module header), with the carried state and the remainders it leaves.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResonatorStep {
    /// The element output that drives this loaded port.
    pub drive: Vec<Rat>,
    /// Resonator state before the tick.
    pub input: [Vec<Rat>; 2],
    /// The exact right side of the phase solve before its executed chart.
    pub right: Vec<Rat>,
    /// The returned storage wave `drive − (2/Y) rate` before the word's carried split.
    pub output: Vec<Rat>,
    pub phase: usize,
    pub before: Rat,
    pub after: Rat,
    pub pump: Rat,
    pub port: Rat,
    pub dissipation: Rat,
    /// Exact constitutive integration defect of the declared loaded kick/drift; zero at midpoint.
    pub integration: Rat,
    pub chart: Rat,
    pub split: Rat,
    pub state: [Vec<Rat>; 2],
    pub rate: Vec<Rat>,
    /// The solve certificate bounds chart work independently of the signed integration defect.
    pub chart_bound: Rat,
    /// The state-split certificate, including the declared nonlinear storage difference.
    pub split_bound: Rat,
    /// **The certified bound on `|chart + split|`** (module header): `‖ω‖₁(δ‖r‖∞ + ‖M‖∞u)` for the
    /// executed solve and `(u/2)(‖C(ŵ′ + w′)‖₁ + ‖K(û′ + u′)‖₁)` for the state's split; zero under
    /// the exact law.
    pub bound: Rat,
    /// The numerical ending fibre, like this reading's public state/output/work fields.
    /// A resident realization may construct a numerical fold without replaying a host tick.
    /// This grants no producer or publication authority: the native section imports it only
    /// under its own common witness, shape, mesh, clock and loaded-work checks.
    pub remainders: ResonatorRemainders,
}

/// The resonator's carried remainders: its solved rate's and its state's.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ResonatorRemainders {
    pub rate: Vec<Rat>,
    pub state: [Vec<Rat>; 2],
}

impl ResonatorRemainders {
    fn zero(width: usize) -> Self {
        Self {
            rate: vec![Rat::zero(); width],
            state: [vec![Rat::zero(); width], vec![Rat::zero(); width]],
        }
    }

    /// Every remainder, the rate's first.
    pub fn all(&self) -> impl Iterator<Item = &Rat> {
        self.rate.iter().chain(self.state.iter().flatten())
    }
}

impl ResonatorStep {
    /// **The executed balance closes exactly** (Lean `HNN/Ring.ring_tick_executed_energy_balance`):
    /// `after − before = pump + port − dissipation + integration + chart + split`.
    /// The signed constitutive integration defect cannot certify a numerical solve or split:
    /// each is checked against its own bound before their total is read.
    pub fn closes(&self) -> bool {
        &self.after - &self.before
            == &self.pump + &self.port - &self.dissipation
                + &self.integration
                + &self.chart
                + &self.split
            && self.chart.abs() <= self.chart_bound
            && self.split.abs() <= self.split_bound
            && self.bound == &self.chart_bound + &self.split_bound
    }

    /// The carried remainders this tick leaves.
    pub fn remainders(&self) -> &ResonatorRemainders {
        &self.remainders
    }
}

impl ResonatorOperands {

    /// **A ring's resonator operands at the cut**: certified at every pump phase
    /// ([`ResonatorMaterial::certify`]), each phase's operator `M_j = 2C + (h/Y)I + hD + (h²/2)K_j`
    /// solved exactly (the law) or charted on the word's lattices from a cold start.
    pub fn at_cut(
        ring: usize,
        material: &ResonatorMaterial,
        admittance: &Rat,
        step: &Rat,
        lattice: Option<&WordLattice>,
    ) -> Result<Self, HnnError> {
        if !admittance.is_positive() || !step.is_positive() {
            return Err(HnnError::NonpositiveDeclaration);
        }
        material.certify(ring, step)?;
        let phases = (0..material.phases())
            .map(|phase| {
                Phase::of(
                    ring,
                    material,
                    material.pumped_stiffness(phase)?,
                    admittance,
                    step,
                    lattice,
                    phase,
                )
            })
            .collect::<Result<Vec<_>, HnnError>>()?;
        Ok(Self {
            ring,
            material: material.clone(),
            admittance: admittance.clone(),
            step: step.clone(),
            phases,
            schedule: None,
        })
    }

    /// **A ring's resonator operands under a pump schedule** (module header, "The pump is a periodic
    /// modulation of the constitution"): the material is declared unpumped, and tick `t` of the
    /// schedule's period is its own phase, with stiffness `K + ⊕ −2p R_(ψ_t)`, certified by its
    /// signed form and solved as [`ResonatorOperands::at_cut`] solves a declared pump's phase.
    pub fn scheduled(
        ring: usize,
        material: &ResonatorMaterial,
        schedule: &PumpSchedule,
        admittance: &Rat,
        step: &Rat,
        lattice: Option<&WordLattice>,
    ) -> Result<Self, HnnError> {
        if !admittance.is_positive() || !step.is_positive() {
            return Err(HnnError::NonpositiveDeclaration);
        }
        if material.pump().is_some() {
            return Err(HnnError::Resonator {
                ring,
                what: "a scheduled pump replaces the declared pump: the material is declared unpumped",
            });
        }
        let (_, stiffness, _) = material.forms();
        let phases = (0..schedule.period())
            .map(|phase| {
                let pumped = stiffened(stiffness, &schedule.block(phase))?;
                if !material.signed_form_holds(&pumped, step)? {
                    return Err(HnnError::UncertifiedResonator { ring, phase });
                }
                Phase::of(ring, material, pumped, admittance, step, lattice, phase)
            })
            .collect::<Result<Vec<_>, HnnError>>()?;
        Ok(Self {
            ring,
            material: material.clone(),
            admittance: admittance.clone(),
            step: step.clone(),
            phases,
            schedule: Some(schedule.clone()),
        })
    }

    /// The pump schedule, when the operands run one.
    pub fn schedule(&self) -> Option<&PumpSchedule> {
        self.schedule.as_ref()
    }

    pub fn ring(&self) -> usize {
        self.ring
    }

    pub fn material(&self) -> &ResonatorMaterial {
        &self.material
    }

    pub fn width(&self) -> usize {
        self.material.width()
    }

    /// `Y`, the port's admittance.
    pub fn admittance(&self) -> &Rat {
        &self.admittance
    }

    /// **The pump phase at word tick `t`**: the pump's clock's torus point
    /// ([`PumpDeclaration::phase_at`]), or the schedule's `t mod period`; an unpumped ring has the one
    /// phase.
    pub fn phase_at(&self, tick: usize) -> usize {
        match &self.schedule {
            Some(schedule) => tick % schedule.period(),
            None => self.material.pump().map_or(0, |pump| pump.phase_at(tick)),
        }
    }

    /// The pump phases the word visits.
    pub fn phases(&self) -> usize {
        self.phases.len()
    }

    /// `h`, the hop.
    pub fn hop(&self) -> &Rat {
        &self.step
    }

    /// The executed chart of pump phase `j`, when the word is on its lattices (a realization off
    /// the host executes the same chart).
    pub fn chart_words(&self, phase: usize) -> Option<&ChartWords> {
        match &self.phases[phase].solve {
            PhaseSolve::Chart(chart) => Some(chart),
            PhaseSolve::Exact(_) => None,
        }
    }

    /// The operator `M_j` of pump phase `j`.
    pub fn operator(&self, phase: usize) -> &ExactRatMatrix {
        &self.phases[phase].operator
    }

    /// The pumped stiffness `K_j`.
    pub fn stiffness(&self, phase: usize) -> &ExactRatMatrix {
        &self.phases[phase].stiffness
    }

    /// `‖M_j‖∞`, the operator's largest absolute row sum.
    pub fn operator_norm(&self, phase: usize) -> &Rat {
        &self.phases[phase].operator_norm
    }

    /// `δ_j = ‖1 − M_j X̂_j‖∞`, the executed chart's certificate; zero for the exact inverse.
    pub fn certificate(&self, phase: usize) -> Rat {
        self.phases[phase]
            .reading
            .as_ref()
            .map_or_else(Rat::zero, |reading| reading.certificate.clone())
    }

    /// Replace pump phase `j`'s executed solve by `solve`, its certificate kept: the wrong solve of
    /// the bound's own test.
    #[cfg(test)]
    pub(crate) fn with_executed_solve(mut self, phase: usize, solve: ExactRatMatrix) -> Self {
        self.phases[phase].solve = PhaseSolve::Exact(solve);
        self
    }

    /// **The executed charts with no transient split**: every phase's solve the executed chart's
    /// exact values, its certificate kept (the resonator's part of the word's executed linear map,
    /// on which a return pairs exactly: `Operands::unsplit`).
    pub(crate) fn unsplit(mut self) -> Result<Self, HnnError> {
        for phase in &mut self.phases {
            if let PhaseSolve::Chart(chart) = &phase.solve {
                phase.solve = PhaseSolve::Exact(chart.to_matrix()?);
            }
        }
        Ok(self)
    }

    /// [definition; agent-inferred, October 12; the ring columns record §5g] **The linear loaded step's
    /// transpose** at `tick`'s pump phase, with no split: from the covectors on its output `out̄`, next
    /// displacement `ū′` and next velocity `w̄′`, with `ω̄ = −(2/Y)out̄ + hū′ + 2w̄′` and `r̄ = S⁻ᵀω̄`:
    /// the drive's covector `out̄ + h r̄`, the state's `ū = ū′ − hK_jᵀr̄` and `w̄ = −w̄′ + 2Cᵀr̄`, and `r̄`
    /// itself (the covector at the resolvent's right-hand side). Refused on a saturating resonator.
    pub(crate) fn step_transpose(
        &self,
        tick: usize,
        out: &[Rat],
        displacement_next: &[Rat],
        velocity_next: &[Rat],
    ) -> Result<[Vec<Rat>; 4], HnnError> {
        let phase = self.phase_at(tick);
        if self.material.saturation.is_some() || self.phases[phase].loaded_law.is_some() {
            return Err(HnnError::Resonator {
                ring: self.ring,
                what: "a saturating resonator's step has no linear transpose",
            });
        }
        let h = &self.step;
        let omega = add(
            &add(
                &scale(&(-integer(2) / &self.admittance), out),
                &scale(h, displacement_next),
            ),
            &scale(&integer(2), velocity_next),
        );
        let right = self.phases[phase].solve.apply_transpose(&omega)?;
        let (capacity, _, _) = self.material.forms();
        let drive = add(out, &scale(h, &right));
        let displacement = sub(
            displacement_next,
            &scale(h, &self.phases[phase].stiffness.transpose()?.apply(&right)?),
        );
        let velocity = add(
            &velocity_next.iter().map(|x| -x.clone()).collect::<Vec<_>>(),
            &scale(&integer(2), &capacity.transpose()?.apply(&right)?),
        );
        Ok([drive, displacement, velocity, right])
    }

    /// [definition; agent-inferred, October 12; the ring columns record §5h] **The linear loaded step's
    /// response to a right-side forcing** `φ` at `tick`'s pump phase, with no split: the step is linear
    /// in its right side, so `ω_φ = Sφ` moves the output by `−(2/Y)ω_φ`, the next displacement by `hω_φ`
    /// and the next velocity by `2ω_φ`. A declared gain's variation enters here as its feature
    /// ([`ResonatorMaterial::gain_features`]); [`Self::step_transpose`] returns the covector `r̄` it pairs
    /// with. Refused on a saturating resonator.
    pub(crate) fn right_response(&self, tick: usize, forcing: &[Rat]) -> Result<[Vec<Rat>; 3], HnnError> {
        let phase = self.phase_at(tick);
        if self.material.saturation.is_some() || self.phases[phase].loaded_law.is_some() {
            return Err(HnnError::Resonator {
                ring: self.ring,
                what: "a saturating resonator's step has no linear right-side response",
            });
        }
        let omega = self.phases[phase].solve.apply(forcing)?;
        Ok([
            scale(&(-integer(2) / &self.admittance), &omega),
            scale(&self.step, &omega),
            scale(&integer(2), &omega),
        ])
    }

    /// Apply the transpose of the executed phase solve to a covector.
    pub fn solve_transpose(&self, phase: usize, covector: &[Rat]) -> Result<Vec<Rat>, HnnError> {
        self.phases[phase].solve.apply_transpose(covector)
    }

    /// Apply the executed phase solve to a right-side variation.
    pub fn solve(&self, phase: usize, right: &[Rat]) -> Result<Vec<Rat>, HnnError> {
        self.phases[phase].solve.apply(right)
    }

    /// [definition; agent-inferred, October 10; the bank record §16, §18, §20; the online-learning
    /// record §9] **The drive's interval for a landing cell**: at word tick `tick`, from the state
    /// `[u, w]`, the drive `x` on coordinate `coordinate` moves the next phase point affinely,
    /// `(w′, u′) = (w₀ + w_m x, u₀ + u_m x)` (two exact-law steps, at drive 0 and 1, read the
    /// image), so the cell the point lands in is an interval of drives cut by half-lines. Returns
    /// the integers `k` of the drives `x = k · grain` inside `range` for which the point lands in the
    /// quadrant `class` (`w′` and `u′` signed by the class; `None`, the origin: both zero) and, where
    /// `octant` is declared, on its half `|w′| ≥ |u′|` (`true`) or `<` (`false`), read as
    /// `s_w w′ − s_u u′` by the class's signs. Each cut is widened by one value at each end: an
    /// enclosure of the drives that land in the cell, not its exact least fibre. On the exact law
    /// the widening covers the cut's own boundary; on a lattice it covers the landing's rounding only
    /// where that rounding moves the cut by at most one value at the declared grain (the consumer
    /// states that scale). The consumer checks the landing it decodes. Refused where the exact step
    /// refuses.
    pub fn drive_interval(
        &self,
        tick: usize,
        coordinate: usize,
        state: [&[Rat]; 2],
        class: Option<u8>,
        octant: Option<bool>,
        grain: &Rat,
        range: (BigInt, BigInt),
    ) -> Result<(BigInt, BigInt), HnnError> {
        let zero = ResonatorRemainders::default();
        let rate = |a: Rat| -> Result<Vec<Rat>, HnnError> {
            let mut drive = vec![Rat::zero(); self.width()];
            drive[coordinate] = a;
            Ok(self.step(tick, &drive, state, &zero, None)?.rate)
        };
        let (r0, r1) = (rate(Rat::zero())?, rate(Rat::one())?);
        let m0 = &r1[coordinate] - &r0[coordinate];
        let hop = &self.step;
        let (w0, wm) = (integer(2) * &r0[coordinate] - &state[1][coordinate], integer(2) * &m0);
        let (u0, um) = (&state[0][coordinate] + hop * &r0[coordinate], hop * &m0);
        let (mut lo, mut hi) = range;
        let mut bound = |a: &Rat, b: &Rat, side: i8| {
            // side 1: a + b x ≥ 0; −1: ≤ 0; 0: = 0 (both).
            if b.is_zero() {
                return;
            }
            let root = -(a / b) / grain;
            let (floor, ceil) = (root.floor().to_integer() - 1, root.ceil().to_integer() + 1);
            if side == 0 {
                lo = lo.clone().max(floor);
                hi = hi.clone().min(ceil);
            } else if b.is_positive() == (side > 0) {
                lo = lo.clone().max(floor);
            } else {
                hi = hi.clone().min(ceil);
            }
        };
        let (sw, su) = match class {
            Some(0) => (1, 1),
            Some(1) => (-1, 1),
            Some(2) => (-1, -1),
            Some(3) => (1, -1),
            _ => (0, 0),
        };
        bound(&w0, &wm, sw);
        bound(&u0, &um, su);
        if let (Some(wide), true) = (octant, sw != 0) {
            let (sw, su) = (integer(i64::from(sw)), integer(i64::from(su)));
            let a = &sw * &w0 - &su * &u0;
            let b = &sw * &wm - &su * &um;
            bound(&a, &b, if wide { 1 } else { -1 });
        }
        Ok((lo, hi))
    }

    /// Every chart's reading (none under the exact law).
    pub fn charts(&self) -> Vec<ResonatorChart> {
        self.phases
            .iter()
            .filter_map(|phase| phase.reading.clone())
            .collect()
    }

    pub(crate) fn energy_at(
        &self,
        phase: usize,
        displacement: &[Rat],
        rate: &[Rat],
    ) -> Result<Rat, HnnError> {
        let (capacity, _, _) = self.material.forms();
        Ok((dot(rate, &capacity.apply(rate)?)
            + dot(
                displacement,
                &self.phases[phase].stiffness.apply(displacement)?,
            ))
            / integer(2)
            + self
                .material
                .saturation
                .as_ref()
                .map(|law| law.energy(displacement))
                .transpose()?
                .unwrap_or_else(Rat::zero))
    }

    /// The actual force derivative, at its producing displacement, not a frozen linear K.
    pub fn force_hessian(
        &self,
        phase: usize,
        displacement: &[Rat],
    ) -> Result<ExactRatMatrix, HnnError> {
        match &self.material.saturation {
            Some(law) => Ok(self.phases[phase]
                .stiffness
                .add(&law.hessian(displacement)?)?),
            None => Ok(self.phases[phase].stiffness.clone()),
        }
    }

    /// Certify the actual smooth nonlinear period and read its separated half-turn sheet.
    /// This refuses charted solves: their rounding/remainder fibre has no domain envelope here.
    /// The proposals cover the pump's executed phase order, with centres and residuals checked.
    pub fn nonlinear_lock(
        &self,
        proposals: &[crate::holon::parametron::DomainProposal],
        phase: usize,
        axis: usize,
    ) -> Result<crate::holon::parametron::PeriodicLock, HnnError> {
        let domain = self.exact_period_domain(proposals)?;
        Ok(crate::holon::parametron::PeriodicLock::read(
            domain, phase, axis,
        )?)
    }

    /// Mount the actual exact quartic component on its declared pump cycle.
    /// The current point enters at a phase-zero closing boundary; repeated cycles
    /// carry it forward. This does not mount the rounded Word or whole-field Holarchy.
    pub fn mount_periodic(
        &self,
        proposals: &[crate::holon::parametron::DomainProposal],
        point: crate::holon::HolonState,
    ) -> Result<crate::holon::parametron::MountedParametron, HnnError> {
        let pump = self
            .material
            .pump()
            .filter(|_| self.schedule.is_none())
            .ok_or(HnnError::Resonator {
                ring: self.ring,
                what: "a component mount needs its declared pump clock and cycle",
            })?;
        let domain = self.exact_period_domain(proposals)?;
        Ok(crate::holon::parametron::MountedParametron::mount(
            domain,
            pump.clock(),
            pump.period()?,
            point,
        )?)
    }

    fn exact_period_domain(
        &self,
        proposals: &[crate::holon::parametron::DomainProposal],
    ) -> Result<crate::holon::parametron::PeriodicDomain, HnnError> {
        let mut laws = Vec::with_capacity(self.phases.len());
        for tick in 0..self.phases.len() {
            let phase_operands = &self.phases[self.phase_at(tick)];
            if phase_operands.reading.is_some()
                || phase_operands
                    .operator
                    .multiply(&phase_operands.solve.matrix()?)?
                    != ExactRatMatrix::identity(self.width())?
            {
                return Err(HnnError::Resonator {
                    ring: self.ring,
                    what: "a nonlinear smooth domain does not certify a charted or inexact executed solve",
                });
            }
            laws.push(
                phase_operands
                    .loaded_law
                    .clone()
                    .ok_or(HnnError::Resonator {
                        ring: self.ring,
                        what: "a nonlinear period needs the explicit quartic element relation",
                    })?,
            );
        }
        Ok(crate::holon::parametron::PeriodicDomain::certify(
            &laws, proposals,
        )?)
    }

    /// **One executed resonator tick** at word tick `t` (module header): the drive `β` (the storage
    /// wave the junction sends into the ring), the state `[u, w]` and the remainders the last tick
    /// left; each image split on `lattice` (the transients', or `None` under the exact law).
    pub fn step(
        &self,
        tick: usize,
        drive: &[Rat],
        state: [&[Rat]; 2],
        remainders: &ResonatorRemainders,
        lattice: Option<&Lattice>,
    ) -> Result<ResonatorStep, HnnError> {
        let n = self.width();
        if drive.len() != n || state[0].len() != n || state[1].len() != n {
            return Err(HnnError::Shape {
                what: "a resonator's drive and state (the ring's realified width)",
                expected: n,
                found: drive.len().min(state[0].len()).min(state[1].len()),
            });
        }
        let remainders = if remainders.rate.len() == n {
            remainders.clone()
        } else {
            ResonatorRemainders::zero(n)
        };
        let phase = self.phase_at(tick);
        let previous = if tick == 0 {
            phase
        } else {
            self.phase_at(tick - 1)
        };
        let (u, w) = (state[0], state[1]);
        let h = &self.step;
        let (capacity, _, dissipation) = self.material.forms();
        let stiffness = &self.phases[phase].stiffness;
        let nonlinear = self.material.saturation.as_ref();
        let factor = if nonlinear.is_some() {
            integer(1)
        } else {
            integer(2)
        };
        let loaded = self.phases[phase]
            .loaded_law
            .as_ref()
            .and_then(|law| law.holon().loaded_parametron());
        let producing = crate::holon::HolonState::at(
            [u.to_vec(), w.to_vec()].concat(),
            u64::try_from(tick).map_err(|_| crate::holon::HolonError::ConformanceFailed {
                what: "the loaded tick fits its material clock",
            })?,
        );
        // The nonlinear branch consumes the generic element's actual mixed scheme.
        let right = match loaded {
            Some(element) => element.right(h, &producing.configuration, drive)?,
            None => sub(
                &add(&scale(&factor, &capacity.apply(w)?), &scale(h, drive)),
                &scale(h, &stiffness.apply(u)?),
            ),
        };
        let image = self.phases[phase].solve.apply(&right)?;
        let split = |image: Vec<Rat>, remainder: &[Rat]| -> (Vec<Rat>, Vec<Rat>) {
            match lattice {
                Some(lattice) => {
                    let mut next = remainder.to_vec();
                    let carried = carry(lattice, &image, &mut next);
                    (carried, next)
                }
                None => (image, remainder.to_vec()),
            }
        };
        let (rate, rate_remainder) = split(image, &remainders.rate);
        let constitutive = loaded
            .map(|element| element.executed(h, &producing, drive, &rate))
            .transpose()?;
        let displacement_image = constitutive.as_ref().map_or_else(
            || add(u, &scale(h, &rate)),
            |step| step.state.configuration[..n].to_vec(),
        );
        let velocity_image = constitutive.as_ref().map_or_else(
            || sub(&scale(&integer(2), &rate), w),
            |step| step.state.configuration[n..].to_vec(),
        );
        let (displacement, displacement_remainder) =
            split(displacement_image.clone(), &remainders.state[0]);
        let (velocity, velocity_remainder) = split(velocity_image.clone(), &remainders.state[1]);
        let before = self.energy_at(previous, u, w)?;
        let pump = if previous == phase {
            Rat::zero()
        } else {
            dot(
                u,
                &stiffness
                    .subtract(&self.phases[previous].stiffness)?
                    .apply(u)?,
            ) / integer(2)
        };
        let out = sub(drive, &scale(&(integer(2) / &self.admittance), &rate));
        let port = h * &self.admittance / integer(4) * (dot(drive, drive) - dot(&out, &out));
        let dissipation_work = h * dot(&rate, &dissipation.apply(&rate)?);
        let integration = constitutive
            .as_ref()
            .map_or_else(Rat::zero, |step| step.balance.discretization_defect.clone());
        let chart = dot(
            &rate,
            &sub(&self.phases[phase].operator.apply(&rate)?, &right),
        );
        let after = self.energy_at(phase, &displacement, &velocity)?;
        let split_term = &after - self.energy_at(phase, &displacement_image, &velocity_image)?;
        // |⟨ω, M ω − r⟩| ≤ ‖ω‖₁(δ‖r‖∞ + ‖M‖∞u) and |E(x̂) − E(x)| ≤ (u/2)(‖C(ŵ + w)‖₁ + ‖K(û + u)‖₁).
        let (chart_bound, quadratic_split_bound) = match lattice {
            Some(lattice) => {
                let unit = lattice.unit();
                let solve = l1(&rate)
                    * (self.certificate(phase) * sup(&right)
                        + &self.phases[phase].operator_norm * &unit);
                let stored = capacity.apply(&add(&velocity, &velocity_image))?;
                let stiffened = stiffness.apply(&add(&displacement, &displacement_image))?;
                (solve, unit * (l1(&stored) + l1(&stiffened)) / integer(2))
            }
            None => (
                l1(&rate) * self.certificate(phase) * sup(&right),
                Rat::zero(),
            ),
        };
        let split_bound = quadratic_split_bound
            + nonlinear
                .map(|law| -> Result<Rat, HnnError> {
                    Ok((law.energy(&displacement)? - law.energy(&displacement_image)?).abs())
                })
                .transpose()?
                .unwrap_or_else(Rat::zero);
        let bound = &chart_bound + &split_bound;
        Ok(ResonatorStep {
            drive: drive.to_vec(),
            input: [u.to_vec(), w.to_vec()],
            right,
            output: out,
            phase,
            before,
            after,
            pump,
            port,
            dissipation: dissipation_work,
            integration,
            chart,
            split: split_term,
            state: [displacement, velocity],
            rate,
            chart_bound,
            split_bound,
            bound,
            remainders: ResonatorRemainders {
                rate: rate_remainder,
                state: [displacement_remainder, velocity_remainder],
            },
        })
    }
}

impl ResonatorOperands {
    /// [definition; agent-inferred, October 10; the
    /// [bank record](../../../../research/records/2026-10-10_A_BANK_OF_RINGS_SOUNDS_ITS_EMISSION_ON_A_BOUNDED_LATTICE.md)
    /// §15] **The tick read backwards**: the drive `β` the tick at `tick` received, from the state
    /// `[u, w]` before and `[u′, w′]` after it and the remainders before and after it. Each carried
    /// value plus its new remainder is its image plus its old remainder (`hnn::chart::carry`,
    /// `x + r′ = y + r`), so
    ///
    /// ```text
    /// ω  = (w′ + r′_w − r_w + w) / 2             the carried rate (w′'s image is 2ω − w)
    /// ω̂  = ω + r′_ω − r_ω                        the solve's image
    /// β  = (M ω̂ − 2C w + h K u) / h               the drive, M the phase's operator
    /// ```
    ///
    /// exactly on the exact solve; under the exact law every remainder is zero. The displacement is
    /// checked against the same rate, `u′ + r′_u = u + hω + r_u`, and a pair of states that is not
    /// one tick is refused.
    ///
    /// The carry contract is checked before anything is read (Codex's source review): each
    /// remainder set is either empty (all zero) or has the ring's width in all three parts. Under the
    /// exact law (`None`) every remainder is zero. On `lattice` every remainder lies in the half-open
    /// `[−δ/2, δ/2)` of ties-upward rounding, every state entry lies on the lattice, and the recovered
    /// rate lies on it as the forward's carried rate does. Refused, typed, for a nonlinear ring and for a
    /// **charted** solve: with a charted forward `z = X q` the drive error would be `(M X − I) q / h`,
    /// so the exact inverse does not apply to it.
    pub fn inverse_step(
        &self,
        tick: usize,
        before: [&[Rat]; 2],
        after: [&[Rat]; 2],
        remainders_before: &ResonatorRemainders,
        remainders_after: &ResonatorRemainders,
        lattice: Option<&Lattice>,
    ) -> Result<Vec<Rat>, HnnError> {
        let n = self.width();
        if [before[0], before[1], after[0], after[1]].iter().any(|v| v.len() != n) {
            return Err(HnnError::Shape {
                what: "a resonator's states read backwards (the ring's realified width)",
                expected: n,
                found: before[0].len(),
            });
        }
        if self.material.saturation.is_some() || self.phases[self.phase_at(tick)].loaded_law.is_some() {
            return Err(HnnError::Resonator {
                ring: self.ring,
                what: "the tick is read backwards only on the linear law",
            });
        }
        if !self.charts().is_empty() {
            return Err(HnnError::Resonator {
                ring: self.ring,
                what: "the tick is read backwards only on the exact solve: a charted solve is not inverted by its operator",
            });
        }
        let admitted = |r: &ResonatorRemainders| -> Result<ResonatorRemainders, HnnError> {
            let empty = r.rate.is_empty() && r.state.iter().all(Vec::is_empty);
            if empty {
                return Ok(ResonatorRemainders::zero(n));
            }
            if r.rate.len() != n || r.state.iter().any(|part| part.len() != n) {
                return Err(HnnError::Shape {
                    what: "a remainder set read backwards: empty, or the ring's width in rate and both state parts",
                    expected: n,
                    found: r.rate.len(),
                });
            }
            // The error feedback rounds to the nearest lattice point with ties upward, so its remainder
            // lies in the half-open `[−δ/2, δ/2)` (Codex's review: `+δ/2` is never left by the forward).
            let lawful = match lattice {
                None => r.all().all(Zero::is_zero),
                Some(lattice) => {
                    let half = lattice.unit() / integer(2);
                    r.all().all(|x| -&half <= *x && *x < half)
                }
            };
            if !lawful {
                return Err(HnnError::Resonator {
                    ring: self.ring,
                    what: "a remainder read backwards breaks the carry contract (zero under the exact law, in [−δ/2, δ/2) on a lattice)",
                });
            }
            Ok(r.clone())
        };
        let (old, new) = (admitted(remainders_before)?, admitted(remainders_after)?);
        if let Some(lattice) = lattice
            && ![before[0], before[1], after[0], after[1]]
                .iter()
                .all(|v| v.iter().all(|x| lattice.contains(x)))
        {
            return Err(HnnError::Resonator {
                ring: self.ring,
                what: "a state read backwards on a lattice lies on it",
            });
        }
        let (u, w) = (before[0], before[1]);
        let h = &self.step;
        let half = Rat::new(BigInt::from(1), BigInt::from(2));
        let rate: Vec<Rat> = (0..n)
            .map(|i| (&after[1][i] + &new.state[1][i] - &old.state[1][i] + &w[i]) * &half)
            .collect();
        // The forward carried rate is a lattice point; a recovered rate off the lattice is no tick's
        // (Codex's review: carries δ/8 and δ/4 recover ω = δ/8 and pass the displacement identity).
        if let Some(lattice) = lattice
            && !rate.iter().all(|x| lattice.contains(x))
        {
            return Err(HnnError::Resonator {
                ring: self.ring,
                what: "the rate recovered backwards lies on the lattice, as every carried rate does",
            });
        }
        for i in 0..n {
            if &after[0][i] + &new.state[0][i] != &u[i] + h * &rate[i] + &old.state[0][i] {
                return Err(HnnError::Resonator {
                    ring: self.ring,
                    what: "the two states are not one tick of this ring",
                });
            }
        }
        let image: Vec<Rat> = (0..n)
            .map(|i| &rate[i] + &new.rate[i] - &old.rate[i])
            .collect();
        let phase = self.phase_at(tick);
        let (capacity, _, _) = self.material.forms();
        let right = self.phases[phase].operator.apply(&image)?;
        let held = sub(
            &scale(&integer(2), &capacity.apply(w)?),
            &scale(h, &self.phases[phase].stiffness.apply(u)?),
        );
        Ok(sub(&right, &held).iter().map(|x| x / h).collect())
    }
}

/// `‖x‖₁`.
fn l1(vector: &[Rat]) -> Rat {
    vector.iter().map(|x| x.abs()).sum()
}

/// `‖x‖∞`.
fn sup(vector: &[Rat]) -> Rat {
    vector
        .iter()
        .map(|x| x.abs())
        .max()
        .unwrap_or_else(Rat::zero)
}

// -------------------------------------------------------------------------------------------
// the Floquet monodromy and its certificate

/// [definition] **Why a Floquet certificate is refused** ([`Floquet::certify`],
/// [`attain_metric`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FloquetRefusal {
    /// The declared growth `ρ` is negative.
    NegativeGrowth,
    /// The metric `G` is not a symmetric form on the state's width.
    MetricShape,
    /// `G` is not positive definite.
    MetricNotDefinite,
    /// `ρ²G − M_TᵀGM_T` has a negative direction: the energy can grow past `ρ²` in one period.
    GrowthExceeded,
    /// The exterior attainment's Stein operator is singular at the declared growth (`ρ² = μ_iμ_j`
    /// for two multipliers).
    Unattainable,
}

/// [definition] **The executed tick as a linear map of the state** (module header, "The Floquet
/// monodromy"): `x′ = T x` on `x = (u, w)`, with `X` the executed solve,
/// `T = [[I − h²XK, 2hXC], [−2hXK, 4XC − I]]`.
fn tick_map(
    solve: &ExactRatMatrix,
    capacity: &ExactRatMatrix,
    stiffness: &ExactRatMatrix,
    hop: &Rat,
) -> Result<ExactRatMatrix, HnnError> {
    let n = capacity.rows();
    let identity = ExactRatMatrix::identity(n)?;
    let solved_stiffness = solve.multiply(stiffness)?;
    let solved_capacity = solve.multiply(capacity)?;
    let blocks = [
        identity.subtract(&solved_stiffness.scaled(&(hop * hop)))?,
        solved_capacity.scaled(&(integer(2) * hop)),
        solved_stiffness.scaled(&(integer(-2) * hop)),
        solved_capacity.scaled(&integer(4)).subtract(&identity)?,
    ];
    Ok(ExactRatMatrix::shaped(
        2 * n,
        2 * n,
        (0..2 * n)
            .map(|i| {
                (0..2 * n)
                    .map(|j| {
                        blocks[2 * (i / n) + j / n]
                            .get(i % n, j % n)
                            .expect("in range")
                            .clone()
                    })
                    .collect()
            })
            .collect(),
    )?)
}

/// [proved-derived; implemented-exact] **The multipliers' placement about a circle** `|μ| = r`
/// ([`Floquet::placement`]): exact counts of the Floquet multipliers outside, on and inside it,
/// with multiplicity.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Placement {
    pub outside: usize,
    pub on: usize,
    pub inside: usize,
}

/// [definition] **A pumped ring's Floquet monodromy** (module header, "The Floquet monodromy"): the
/// executed ticks of one pump period as linear maps of the state, and their product
/// `M_T = T_(T−1) ⋯ T_0`, the transport around the pump's cycle, with its characteristic
/// polynomial.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Floquet {
    ring: usize,
    ticks: Vec<ExactRatMatrix>,
    monodromy: ExactRatMatrix,
    characteristic: RationalPolynomial,
}

impl Floquet {
    /// **The monodromy of the executed ticks** over one period of the operands' pump (the declared
    /// pump's order, a schedule's period, one tick unpumped), each tick's solve the executed one:
    /// the law's inverse, or the certified chart's exact matrix.
    pub fn of(operands: &ResonatorOperands) -> Result<Self, HnnError> {
        if operands.material().saturation().is_some() {
            return Err(HnnError::Resonator {
                ring: operands.ring(),
                what: "a nonlinear period needs its executed domain certificate, not a linear Floquet map",
            });
        }
        let (capacity, _, _) = operands.material().forms();
        let ticks = operands
            .phases
            .iter()
            .map(|phase| {
                tick_map(
                    &phase.solve.matrix()?,
                    capacity,
                    &phase.stiffness,
                    operands.hop(),
                )
            })
            .collect::<Result<Vec<_>, HnnError>>()?;
        let mut monodromy = ExactRatMatrix::identity(2 * operands.width())?;
        for tick in &ticks {
            monodromy = tick.multiply(&monodromy)?;
        }
        let characteristic = monodromy.characteristic_polynomial()?;
        Ok(Self {
            ring: operands.ring(),
            ticks,
            monodromy,
            characteristic,
        })
    }

    /// `M_T`.
    pub fn monodromy(&self) -> &ExactRatMatrix {
        &self.monodromy
    }

    /// Each tick's map `T_t`, in the period's order.
    pub fn ticks(&self) -> &[ExactRatMatrix] {
        &self.ticks
    }

    /// `det(μ − M_T)`, monic.
    pub fn characteristic(&self) -> &RationalPolynomial {
        &self.characteristic
    }

    /// [proved-derived; implemented-exact] **The multipliers' placement about `|μ| = r`**. The
    /// Cayley map `μ = r(1 + s)/(1 − s)` sends the circle to the imaginary axis and its outside to
    /// the right half-plane, so `q(s) = (1 − s)^n χ(r(1 + s)/(1 − s)) = ∏_i ((r − μ_i) + (r + μ_i)s)`
    /// has the root `(μ_i − r)/(μ_i + r)` for every multiplier but `−r`, which drops its degree.
    /// The half-plane count of `q` (`ratio::polynomial::half_plane_count`, Routh–Hurwitz in its
    /// Sturm form) counts the multipliers outside, on and inside exactly; each `−r` counts on.
    pub fn placement(&self, radius: &Rat) -> Result<Placement, HnnError> {
        placement_of(&self.characteristic, self.monodromy.rows(), radius)
    }

    /// [proved-derived; implemented-exact] **The growth enclosed on either side of one** (module
    /// header, "The passage's monodromy"): `lower ≤ ρ(M_T) < upper` with
    /// `upper − lower ≤ upper·2^(−g)`, `lower` a radius some multiplier reaches or passes and every
    /// multiplier strictly inside `upper`, by exact bisection on the Schur–Cohn test. Unlike
    /// [`Floquet::decide`] it encloses a passive monodromy's radius too, so two passages' readings
    /// are ordered exactly on either side of the bifurcation.
    pub fn growth(&self, grain: u32) -> Growth {
        bisect(
            |radius: &Rat| !strictly_inside(&self.characteristic, radius),
            grain,
        )
    }

    /// [proved-derived; implemented-exact] **The Floquet certificate** (module header): a metric
    /// `G ≻ 0`, attained by any exterior means, and a growth `ρ ≥ 0` with `M_TᵀGM_T ⪯ ρ²G`, each
    /// decided exactly by Sylvester inertia: `In(G) = (n, 0, 0)` and `ρ²G − M_TᵀGM_T` has no negative
    /// direction. Then `E_G(M_T^m x) ≤ ρ^(2m) E_G(x)` (Lean `HNN/Floquet.floquet_energy_iterate`).
    /// Refused with its reason; nothing about how `G` was attained is trusted.
    pub fn certify(
        &self,
        metric: &ExactRatMatrix,
        growth: &Rat,
    ) -> Result<FloquetCertificate, HnnError> {
        let refuse = |refusal| HnnError::UncertifiedFloquet {
            ring: self.ring,
            refusal,
        };
        if growth.is_negative() {
            return Err(refuse(FloquetRefusal::NegativeGrowth));
        }
        let width = self.monodromy.rows();
        if metric.rows() != width || metric.columns() != width || metric.transpose()? != *metric {
            return Err(refuse(FloquetRefusal::MetricShape));
        }
        if inertia(&symmetric(metric)?).positive != width {
            return Err(refuse(FloquetRefusal::MetricNotDefinite));
        }
        let carried = self
            .monodromy
            .transpose()?
            .multiply(metric)?
            .multiply(&self.monodromy)?;
        let gap = inertia(&symmetric(
            &metric.scaled(&(growth * growth)).subtract(&carried)?,
        )?);
        if gap.negative != 0 {
            return Err(refuse(FloquetRefusal::GrowthExceeded));
        }
        Ok(FloquetCertificate {
            metric: metric.clone(),
            growth: growth.clone(),
            period: self.ticks.len(),
            gap,
        })
    }

    /// [proved-derived; implemented-exact] **The exact decision** at the grain `2^(−g)` (module
    /// header, "The bifurcation"):
    /// - every multiplier strictly inside the unit circle: **passive**, certified at `ρ = 1`;
    /// - one outside: **growing**, the spectral radius enclosed in `[lower, upper]`, `lower > 1` a
    ///   radius some multiplier reaches (its placement counts one outside, or one on) and
    ///   `upper − lower ≤ 2^(−g)`, certified at `ρ = upper`;
    /// - none outside and some on the circle: **the edge** (a turn or a shear), certified at
    ///   `ρ = 1 + 2^(−g)`.
    ///
    /// Each certificate's metric is attained by the exact Stein solve ([`attain_metric`]) and
    /// certified by [`Floquet::certify`].
    pub fn decide(&self, grain: u32) -> Result<FloquetReading, HnnError> {
        let unit = Rat::one();
        let cell = dyadic(grain);
        let at_unit = self.placement(&unit)?;
        if at_unit.outside == 0 {
            if at_unit.on == 0 {
                let metric = attain_metric(self.ring, &self.monodromy, &unit)?;
                return Ok(FloquetReading::Passive {
                    certificate: self.certify(&metric, &unit)?,
                });
            }
            let edge = &unit + &cell;
            let metric = attain_metric(self.ring, &self.monodromy, &edge)?;
            return Ok(FloquetReading::Edge {
                certificate: self.certify(&metric, &edge)?,
                on_circle: at_unit.on,
            });
        }
        let mut lower = unit;
        let mut upper = integer(2);
        loop {
            let placed = self.placement(&upper)?;
            if placed.outside == 0 && placed.on == 0 {
                break;
            }
            if placed.outside > 0 || placed.on > 0 {
                lower = upper.clone();
            }
            upper *= integer(2);
        }
        while &upper - &lower > cell {
            let middle = (&lower + &upper) / integer(2);
            let placed = self.placement(&middle)?;
            if placed.outside > 0 {
                lower = middle;
            } else if placed.on == 0 {
                upper = middle;
            } else {
                // A multiplier on the circle `|μ| = middle` and none outside: the spectral radius is
                // `middle` exactly.
                lower = middle;
                break;
            }
        }
        let metric = attain_metric(self.ring, &self.monodromy, &upper)?;
        Ok(FloquetReading::Growing {
            certificate: self.certify(&metric, &upper)?,
            lower,
        })
    }

    /// [proved-derived; implemented-exact] **The bound the constitution consumes** (module header,
    /// "The consumer"): every tick's certified energy factor `σ_t²` in the certificate's metric
    /// (`σ_t²G − T_tᵀGT_t ⪰ 0`, the least dyadic at the relative grain `2^(−g)`), and the metric's
    /// certified equivalence to the state's Euclidean form, `γ_lo|x|² ≤ E_G(x) ≤ γ_hi|x|²`, each
    /// decided by inertia.
    pub fn bound(
        &self,
        certificate: &FloquetCertificate,
        grain: u32,
    ) -> Result<FloquetBound, HnnError> {
        let metric = certificate.metric();
        let width = metric.rows();
        let identity = ExactRatMatrix::identity(width)?;
        let semidefinite = |form: ExactRatMatrix| -> Result<bool, HnnError> {
            Ok(inertia(&symmetric(&form)?).negative == 0)
        };
        let mut tick = Rat::zero();
        for map in &self.ticks {
            let carried = map.transpose()?.multiply(metric)?.multiply(map)?;
            let factor = least_dyadic(grain, |value| {
                semidefinite(metric.scaled(value).subtract(&carried)?)
            })?;
            tick = tick.max(factor);
        }
        let high = least_dyadic(grain, |value| {
            semidefinite(identity.scaled(value).subtract(metric)?)
        })?;
        let low = greatest_dyadic(grain, |value| {
            semidefinite(metric.subtract(&identity.scaled(value))?)
        })?;
        Ok(FloquetBound {
            growth: certificate.growth().clone(),
            period: certificate.period(),
            tick,
            low,
            high,
        })
    }
}

/// `2^(−g)`.
fn dyadic(grain: u32) -> Rat {
    Rat::new(BigInt::one(), BigInt::one() << grain)
}

/// [proved-derived; implemented-exact] **The multipliers' placement about `|μ| = r`** of a
/// monodromy of the given degree read from its characteristic polynomial ([`Floquet::placement`]).
fn placement_of(
    characteristic: &RationalPolynomial,
    degree: usize,
    radius: &Rat,
) -> Result<Placement, HnnError> {
    if !radius.is_positive() {
        return Err(HnnError::NonpositiveDeclaration);
    }
    let plus = RationalPolynomial::new(vec![Rat::one(), Rat::one()]);
    let minus = RationalPolynomial::new(vec![Rat::one(), -Rat::one()]);
    let powers = |factor: &RationalPolynomial| {
        let mut powers = vec![RationalPolynomial::one()];
        for _ in 0..degree {
            let next = powers.last().expect("one power at least").times(factor);
            powers.push(next);
        }
        powers
    };
    let (plus_powers, minus_powers) = (powers(&plus), powers(&minus));
    let mut image = RationalPolynomial::zero();
    let mut scale = Rat::one();
    for k in 0..=degree {
        let coefficient = characteristic.coefficient(k);
        if !coefficient.is_zero() {
            image = image.plus(
                &plus_powers[k]
                    .times(&minus_powers[degree - k])
                    .scaled(&(coefficient * &scale)),
            );
        }
        scale *= radius;
    }
    let image_degree = image.degree().unwrap_or(0);
    let count = half_plane_count(&image).map_err(HnnError::from)?;
    Ok(Placement {
        outside: count.right,
        on: count.axis + (degree - image_degree),
        inside: count.left,
    })
}

/// [proved-derived; implemented-exact] **An exact enclosure of a monodromy's spectral radius**
/// ([`Floquet::growth`]): `lower ≤ ρ(M) ≤ upper`, `lower` a radius some multiplier reaches and
/// none outside or on `upper`. A reading is ordered strictly above another exactly when its
/// `lower` exceeds the other's `upper` ([`Growth::exceeds`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Growth {
    pub lower: Rat,
    pub upper: Rat,
}

impl Growth {
    /// **The lock's flip between two readings** (`hnn::constitution`, "At a node: the lock's
    /// half-turn"; `Objects/ParametronLock.lockFace_logistic`): with the weights `a` and `K` of the
    /// two sheets, the lock turns exactly when `θ = a/(a + K) > ½`, `a > K`; on exact enclosures,
    /// exactly when this reading's `lower` exceeds the other's `upper`.
    pub fn exceeds(&self, other: &Self) -> bool {
        self.lower > other.upper
    }

    /// **The ring locks**: its growth is certified past the bifurcation, `ρ ≥ lower > 1`.
    pub fn is_locked(&self) -> bool {
        self.lower > Rat::one()
    }
}

/// [proved-standard; implemented-exact] **Every root strictly inside `|μ| < r`** (the Schur–Cohn
/// recursion, the discrete-time Routh test): a real polynomial `p = Σ c_i μ^i` of degree `n ≥ 1` has
/// every root strictly inside the unit disc exactly when `|c_0| < |c_n|` and the polynomial
/// `(c_n p(μ) − c_0 p*(μ))/μ` of degree `n − 1` has every root strictly inside, with
/// `p*(μ) = μ^n p(1/μ)` the reversed polynomial (a degree-zero polynomial has no root). Read on
/// integers at `p(rμ)`, `r = a/b` in lowest terms: `c_i a^i b^(n−i)`, each stage divided by the
/// power of two its coefficients share. It answers the one question a spectral-radius bisection
/// asks, `ρ < r`, without the Cayley map's half-plane count.
fn schur_inside(coefficients: &[BigInt], radius: &Rat) -> bool {
    let mut degree = coefficients.len().saturating_sub(1);
    while degree > 0 && coefficients[degree].is_zero() {
        degree -= 1;
    }
    let (numerator, denominator) = (radius.numer(), radius.denom());
    let mut numerator_power = BigInt::one();
    let mut stage: Vec<BigInt> = Vec::with_capacity(degree + 1);
    for coefficient in &coefficients[..=degree] {
        stage.push(coefficient * &numerator_power);
        numerator_power *= numerator;
    }
    if !denominator.is_one() {
        let mut denominator_power = BigInt::one();
        for coefficient in stage.iter_mut().rev() {
            *coefficient *= &denominator_power;
            denominator_power *= denominator;
        }
    }
    while stage.len() > 1 {
        let n = stage.len() - 1;
        let (low, high) = (stage[0].clone(), stage[n].clone());
        if low.magnitude() >= high.magnitude() {
            return false;
        }
        let mut next: Vec<BigInt> = (1..=n)
            .map(|i| &high * &stage[i] - &low * &stage[n - i])
            .collect();
        let shared = next
            .iter()
            .filter(|c| !c.is_zero())
            .map(|c| c.trailing_zeros().unwrap_or(0))
            .min()
            .unwrap_or(0);
        if shared > 0 {
            for c in &mut next {
                *c >>= shared;
            }
        }
        stage = next;
    }
    true
}

/// [`schur_inside`] for a rational polynomial, over the common denominator of its coefficients.
fn strictly_inside(characteristic: &RationalPolynomial, radius: &Rat) -> bool {
    let Some(degree) = characteristic.degree() else {
        return true;
    };
    let coefficients: Vec<Rat> = (0..=degree)
        .map(|k| characteristic.coefficient(k))
        .collect();
    let common = common_denominator(coefficients.iter());
    let integral: Vec<BigInt> = coefficients
        .iter()
        .map(|c| c.numer() * (&common / c.denom()))
        .collect();
    schur_inside(&integral, radius)
}

/// **The growth enclosure** of `M = N/Δ` from the integer coefficients `c_k` of `N`'s characteristic
/// polynomial and the scale `Δ > 0`: the polynomial `q(μ) = Σ c_k Δ^k μ^k = det(Δμ − N)` has the
/// multipliers of `M` as its roots. Bracketed from one by doubling or halving, then bisected until
/// `upper − lower ≤ upper·2^(−g)`, each step decided by [`schur_inside`]: `lower` is a radius some
/// multiplier reaches or passes, and every multiplier lies strictly inside `upper`.
///
/// [definition; agent-inferred] **The bracket's attainment.** The bracket is attained on `q` with
/// every coefficient shifted right by the bits of `Δ^n` less `ATTAINMENT_BITS` (small integers,
/// cheap to test), bisected there to the grain, then certified on `q` itself by two exact tests:
/// what the shift attains is trusted nowhere. A bracket the exact tests refuse falls back to the
/// exact bracket and bisection.
///
/// [proved-derived; formal-checked] **The lattice's floor.** `N` is an integer matrix, so a
/// monodromy with any nonzero multiplier has `ρ(M) ≥ 1/Δ` (Lean
/// `HNN/Floquet.integer_monodromy_floor` for an invertible `N`; the singular case by the same
/// argument on the nonzero multipliers, owed in #62). Only a nilpotent `N` (every coefficient below
/// the leading one zero) has its growth below `1/Δ`, and then every multiplier is zero: its growth
/// is the floor's cell `[0, 1/Δ)`, read without bisection, which would halve toward zero without
/// end. A target read there has no finite code length and its lock face is refused
/// ([`crate::hnn::executed::lock_face`]).
pub(crate) fn growth_of(characteristic: &[BigInt], scale: &BigInt, grain: u32) -> Growth {
    if let Some((_, below)) = characteristic.split_last()
        && below.iter().all(Zero::is_zero)
    {
        return Growth {
            lower: Rat::zero(),
            upper: Rat::new(BigInt::one(), scale.clone()),
        };
    }
    let mut power = BigInt::one();
    let exact: Vec<BigInt> = characteristic
        .iter()
        .map(|c| {
            let term = c * &power;
            power *= scale;
            term
        })
        .collect();
    let leading = exact.last().map_or(0, |c| c.bits());
    let shift = leading.saturating_sub(ATTAINMENT_BITS);
    let rounded: Vec<BigInt> = exact.iter().map(|c| c >> shift).collect();
    let attained = bisect(|radius: &Rat| !schur_inside(&rounded, radius), grain);
    let reached = |radius: &Rat| !schur_inside(&exact, radius);
    if reached(&attained.lower) && !reached(&attained.upper) {
        return attained;
    }
    bisect(reached, grain)
}

/// The bits an attainment keeps below a polynomial's leading coefficient, or a matrix's largest
/// entry.
const ATTAINMENT_BITS: u64 = 128;

/// `A·B` on integer matrices.
fn integer_product(left: &[Vec<BigInt>], right: &[Vec<BigInt>]) -> Vec<Vec<BigInt>> {
    let n = left.len();
    (0..n)
        .map(|i| {
            (0..n)
                .map(|j| {
                    (0..n).fold(BigInt::zero(), |sum, k| {
                        if left[i][k].is_zero() || right[k][j].is_zero() {
                            sum
                        } else {
                            sum + &left[i][k] * &right[k][j]
                        }
                    })
                })
                .collect()
        })
        .collect()
}

/// [proved-standard; implemented-exact] **The characteristic polynomial of an integer matrix**
/// `det(μ − A)`, monic, by the Faddeev–LeVerrier recurrence `M_k = A M_(k−1) + c_(n−k+1) I`,
/// `c_(n−k) = −tr(A M_k)/k`, whose divisions are exact over the integers (every coefficient is an
/// integer).
pub(crate) fn integer_characteristic(matrix: &[Vec<BigInt>]) -> Vec<BigInt> {
    let n = matrix.len();
    let mut coefficients = vec![BigInt::one()];
    let mut standing: Vec<Vec<BigInt>> = vec![vec![BigInt::zero(); n]; n];
    for step in 1..=n {
        let last = coefficients.last().expect("a leading coefficient").clone();
        standing = integer_product(matrix, &standing);
        for (i, row) in standing.iter_mut().enumerate() {
            row[i] += &last;
        }
        let product = integer_product(matrix, &standing);
        let trace: BigInt = (0..n).map(|i| product[i][i].clone()).sum();
        coefficients.push(-trace / BigInt::from(step as u64));
    }
    coefficients.reverse();
    coefficients
}

/// A matrix with each entry rounded toward zero on the dyadic lattice `2^(e − ATTAINMENT_BITS)`,
/// `2^e` the magnitude of its largest entry: an attainment's operand, never trusted.
fn rounded_matrix(matrix: &ExactRatMatrix) -> Result<ExactRatMatrix, HnnError> {
    let largest = matrix
        .entries()
        .iter()
        .filter(|entry| !entry.is_zero())
        .map(|entry| entry.numer().bits() as i64 - entry.denom().bits() as i64)
        .max()
        .unwrap_or(0);
    let shift = ATTAINMENT_BITS as i64 - largest;
    let unit = if shift >= 0 {
        Rat::new(BigInt::one(), BigInt::one() << shift as u64)
    } else {
        Rat::from_integer(BigInt::one() << (-shift) as u64)
    };
    Ok(ExactRatMatrix::shaped(
        matrix.rows(),
        matrix.columns(),
        (0..matrix.rows())
            .map(|i| {
                (0..matrix.columns())
                    .map(|j| {
                        let entry = matrix.get(i, j).expect("in range");
                        Rat::from_integer((entry / &unit).to_integer()) * &unit
                    })
                    .collect()
            })
            .collect(),
    )?)
}

/// Bracket a monotone reading (`reached` true below the radius, false above) from one by doubling
/// or halving, then bisect until `upper − lower ≤ upper·2^(−g)`.
fn bisect(reached: impl Fn(&Rat) -> bool, grain: u32) -> Growth {
    let two = integer(2);
    let (mut lower, mut upper);
    if reached(&Rat::one()) {
        lower = Rat::one();
        upper = two.clone();
        while reached(&upper) {
            lower = upper.clone();
            upper *= &two;
        }
    } else {
        upper = Rat::one();
        lower = &upper / &two;
        while !reached(&lower) {
            upper = lower.clone();
            lower /= &two;
        }
    }
    while &upper - &lower > &upper * dyadic(grain) {
        let middle = (&lower + &upper) / &two;
        if reached(&middle) {
            lower = middle;
        } else {
            upper = middle;
        }
    }
    Growth { lower, upper }
}

/// The least value at the relative grain `2^(−g)` where a monotone predicate (false below its
/// threshold, true above) holds: doubled from one until it holds, halved while its half holds, then
/// bisected until the bracket is within `2^(−g)` of its upper end.
fn least_dyadic(
    grain: u32,
    holds: impl Fn(&Rat) -> Result<bool, HnnError>,
) -> Result<Rat, HnnError> {
    let two = integer(2);
    let mut upper = Rat::one();
    while !holds(&upper)? {
        upper *= &two;
    }
    let mut lower = &upper / &two;
    while holds(&lower)? {
        if lower.is_zero() {
            return Ok(lower);
        }
        upper = lower.clone();
        lower /= &two;
        if lower < dyadic(grain) * dyadic(grain) {
            return Ok(if holds(&Rat::zero())? {
                Rat::zero()
            } else {
                upper
            });
        }
    }
    while &upper - &lower > &upper * dyadic(grain) {
        let middle = (&lower + &upper) / &two;
        if holds(&middle)? {
            upper = middle;
        } else {
            lower = middle;
        }
    }
    Ok(upper)
}

/// The greatest positive value at the relative grain `2^(−g)` where a monotone predicate (true
/// below its threshold, false above) holds; the predicate holds at some positive value.
fn greatest_dyadic(
    grain: u32,
    holds: impl Fn(&Rat) -> Result<bool, HnnError>,
) -> Result<Rat, HnnError> {
    let two = integer(2);
    let mut lower = Rat::one();
    while !holds(&lower)? {
        lower /= &two;
    }
    let mut upper = &lower * &two;
    while holds(&upper)? {
        lower = upper.clone();
        upper *= &two;
    }
    while &upper - &lower > &lower * dyadic(grain) {
        let middle = (&lower + &upper) / &two;
        if holds(&middle)? {
            lower = middle;
        } else {
            upper = middle;
        }
    }
    Ok(lower)
}

/// [definition; agent-inferred] **The exterior attainment of a Floquet metric** (module header):
/// the Stein solve `M_TᵀGM_T − ρ²G = −ρ²I` over the symmetric unknowns, exact. When every multiplier
/// lies strictly inside `|μ| = ρ` its solution is `G = Σ_k (M_T/ρ)^(kᵀ)(M_T/ρ)^k ≻ 0`, so
/// `ρ²G − M_TᵀGM_T = ρ²I ≻ 0`. It is one exterior means among any: [`Floquet::certify`] trusts none
/// of it. A singular Stein operator (`ρ² = μ_iμ_j`) is refused.
pub fn attain_metric(
    ring: usize,
    monodromy: &ExactRatMatrix,
    growth: &Rat,
) -> Result<ExactRatMatrix, HnnError> {
    let n = monodromy.rows();
    let pairs: Vec<(usize, usize)> = (0..n).flat_map(|i| (i..n).map(move |j| (i, j))).collect();
    let position = |k: usize, l: usize| -> usize {
        let (a, b) = (k.min(l), k.max(l));
        // the packed upper triangle, row by row
        a * n - a * (a + 1) / 2 + b
    };
    let squared = growth * growth;
    let mut rows = vec![vec![Rat::zero(); pairs.len()]; pairs.len()];
    let mut target = vec![Rat::zero(); pairs.len()];
    for (row, &(i, j)) in pairs.iter().enumerate() {
        for k in 0..n {
            let left = monodromy.get(k, i)?;
            if left.is_zero() {
                continue;
            }
            for l in 0..n {
                let right = monodromy.get(l, j)?;
                if !right.is_zero() {
                    rows[row][position(k, l)] += left * right;
                }
            }
        }
        rows[row][position(i, j)] -= &squared;
        if i == j {
            target[row] = -squared.clone();
        }
    }
    let unattainable = HnnError::UncertifiedFloquet {
        ring,
        refusal: FloquetRefusal::Unattainable,
    };
    let Some((solution, kernel)) = ExactRatMatrix::new(rows)?.preimage_fibre(&target)? else {
        return Err(unattainable);
    };
    if !kernel.is_empty() {
        return Err(unattainable);
    }
    Ok(ExactRatMatrix::shaped(
        n,
        n,
        (0..n)
            .map(|i| (0..n).map(|j| solution[position(i, j)].clone()).collect())
            .collect(),
    )?)
}

/// [proved-derived; implemented-exact] **A Floquet certificate**: the metric `G ≻ 0`, the growth
/// `ρ` per period with `M_TᵀGM_T ⪯ ρ²G`, the period and the gap's inertia, each decided exactly.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FloquetCertificate {
    metric: ExactRatMatrix,
    growth: Rat,
    period: usize,
    gap: Inertia,
}

impl FloquetCertificate {
    /// `G`.
    pub fn metric(&self) -> &ExactRatMatrix {
        &self.metric
    }

    /// `ρ`: the certified amplitude growth per period in `G`.
    pub fn growth(&self) -> &Rat {
        &self.growth
    }

    /// The ticks of one period.
    pub fn period(&self) -> usize {
        self.period
    }

    /// The inertia of `ρ²G − M_TᵀGM_T` (no negative direction).
    pub fn gap(&self) -> &Inertia {
        &self.gap
    }

    /// **`ρ^(2m)`: the certified energy factor over `m` periods** (Lean
    /// `HNN/Floquet.floquet_energy_iterate`): the tests' reading of the certificate's law against
    /// the executed passage; no consumer reads it outside them.
    #[cfg(test)]
    pub(crate) fn energy_factor(&self, periods: u64) -> Rat {
        let squared = &self.growth * &self.growth;
        (0..periods).fold(Rat::one(), |factor, _| factor * &squared)
    }

    /// `ρ ≤ 1`: the storage cannot grow over a period (Lean `HNN/Floquet.floquet_passive`).
    pub fn is_passive(&self) -> bool {
        self.growth <= Rat::one()
    }
}

/// [proved-derived; implemented-exact] **The exact reading of a pumped ring's Floquet growth**
/// ([`Floquet::decide`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FloquetReading {
    /// Every multiplier strictly inside the unit circle: the storage decays; certified at `ρ = 1`.
    Passive { certificate: FloquetCertificate },
    /// None outside and `on_circle` on it: the lossless edge (a turn, or a shear at the tongue's
    /// edge); certified at `ρ = 1 + 2^(−g)`.
    Edge {
        certificate: FloquetCertificate,
        on_circle: usize,
    },
    /// A multiplier outside: the storage grows, its spectral radius at least `lower > 1` and at most
    /// the certificate's `ρ`.
    Growing {
        certificate: FloquetCertificate,
        lower: Rat,
    },
}

impl FloquetReading {
    pub fn certificate(&self) -> &FloquetCertificate {
        match self {
            Self::Passive { certificate }
            | Self::Edge { certificate, .. }
            | Self::Growing { certificate, .. } => certificate,
        }
    }

    /// The ring locks: its storage grows past the bifurcation.
    pub fn is_locked(&self) -> bool {
        matches!(self, Self::Growing { .. })
    }

    /// The ring is certified silent: its storage decays.
    pub fn is_silent(&self) -> bool {
        matches!(self, Self::Passive { .. })
    }
}

/// [proved-derived; implemented-exact] **The bound the constitution consumes** ([`Floquet::bound`];
/// module header, "The consumer"): `ρ` per period, the period `T`, the largest tick factor
/// `max_t σ_t²` in `G`, and `γ_lo|x|² ≤ E_G(x) ≤ γ_hi|x|²`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FloquetBound {
    pub growth: Rat,
    pub period: usize,
    pub tick: Rat,
    pub low: Rat,
    pub high: Rat,
}

impl FloquetBound {
    /// **The consumer's factor over `s` ticks from any phase**:
    /// `|x_(τ+s)|² ≤ (γ_hi/γ_lo) · max_o ρ^(2m_o) (max_t σ_t²)^(s − T m_o) · |x_τ|²`, the span's first
    /// full period starting after `o` ticks (`0 ≤ o < T`), `m_o = ⌊(s − o)/T⌋` whole periods (Lean
    /// `HNN/Floquet.{floquet_tick_product, floquet_metric_change}`).
    pub fn reach(&self, ticks: u64) -> Rat {
        let period = self.period as u64;
        let squared = &self.growth * &self.growth;
        let power =
            |base: &Rat, exponent: u64| (0..exponent).fold(Rat::one(), |value, _| value * base);
        let worst = (0..period)
            .map(|offset| {
                let whole = ticks.saturating_sub(offset) / period;
                power(&squared, whole) * power(&self.tick, ticks - whole * period)
            })
            .max()
            .unwrap_or_else(Rat::one);
        &self.high / &self.low * worst
    }
}

// -------------------------------------------------------------------------------------------
// the locked sheet and the receiving bank

/// [proved-derived; implemented-exact] **The sheets a pumped resonator locks to from a seed**
/// ([`lock`]): per node, the in-phase projection's side of the axis after the executed passage, or
/// `None` exactly on the quadrature line (held); the final state; whether every executed tick's
/// balance closed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LockedSheets {
    pub sheets: Vec<Option<bool>>,
    pub state: [Vec<Rat>; 2],
    pub closed: bool,
    pub ticks: usize,
}

/// [proved-derived; implemented-exact] **Phase-sensitive amplification read at its locked sheet**
/// (module header, "Phase-sensitive amplification"): the executed, undriven passage of `periods`
/// pump periods from the seed `(u, w)`, every tick's balance checked, then each node's in-phase
/// projection `Re(z ā)` at the axis `a`. Past the bifurcation the in-phase quadrature grows by the
/// Floquet multiplier and the rest does not, so the sheet is the sign of the seed's growing
/// coordinate: for a seed on the displacement, the sign of `⟨u, a⟩`, a `cos(φ_in − φ_a)` reading
/// (Lean `HNN/Floquet.{inphase_growing, inphase_growing_coordinate}`). It is linear, then
/// threshold: odd under the half-turn of its seed.
pub fn lock(
    operands: &ResonatorOperands,
    seed: [&[Rat]; 2],
    periods: usize,
    axis: &Carrier,
) -> Result<LockedSheets, HnnError> {
    let n = operands.width();
    let drive = vec![Rat::zero(); n];
    let remainders = ResonatorRemainders::zero(n);
    let mut state = [seed[0].to_vec(), seed[1].to_vec()];
    let mut closed = true;
    let ticks = periods * operands.phases();
    for tick in 0..ticks {
        let step = operands.step(tick, &drive, [&state[0], &state[1]], &remainders, None)?;
        closed &= step.closes();
        state = step.state;
    }
    let sheets = state[0]
        .chunks(2)
        .map(|node| {
            let in_phase =
                &node[0] * axis.cos() + node.get(1).map_or_else(Rat::zero, |y| y * axis.sin());
            (!in_phase.is_zero()).then(|| in_phase.is_negative())
        })
        .collect();
    Ok(LockedSheets {
        sheets,
        state,
        closed,
        ticks,
    })
}

/// [definition; agent-inferred, September 29] **A bank of receiving parametrons at declared pump
/// phases** (module header, "The relative phase is read by the pump"): one unpumped resonator
/// material, and per member a declared pump whose carriers the cells crossing the section modulate
/// ([`PumpSchedule::modulated`]). Each member's Floquet growth is decided exactly
/// ([`Floquet::decide`]); a member locks when its growth is certified past one and is silent when
/// its passivity is certified.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReceivingBank {
    material: ResonatorMaterial,
    pumps: Vec<PumpDeclaration>,
    admittance: Rat,
    hop: Rat,
    grain: u32,
}

impl ReceivingBank {
    /// A linear Floquet bank of at least one member on an unpumped quadratic
    /// material, a positive port and hop. A quartic relation needs its actual
    /// state, executed-domain certificate and phase-bearing nonlinear consumer.
    pub fn new(
        material: ResonatorMaterial,
        pumps: Vec<PumpDeclaration>,
        admittance: Rat,
        hop: Rat,
        grain: u32,
    ) -> Result<Self, HnnError> {
        if material.pump().is_some() || pumps.is_empty() {
            return Err(HnnError::Resonator {
                ring: usize::MAX,
                what: "a receiving bank is one unpumped material and at least one declared pump",
            });
        }
        if material.saturation().is_some() {
            return Err(HnnError::Resonator {
                ring: usize::MAX,
                what: "a linear receiving bank cannot read quartic material without its executed state and domain",
            });
        }
        if !admittance.is_positive() || !hop.is_positive() {
            return Err(HnnError::NonpositiveDeclaration);
        }
        Ok(Self {
            material,
            pumps,
            admittance,
            hop,
            grain,
        })
    }

    /// The members' declared pumps.
    pub fn pumps(&self) -> &[PumpDeclaration] {
        &self.pumps
    }

    /// **The bank's reading of the cells crossing its section**: each member's pump modulated by
    /// the cells (one tick a crossing), its executed operands, its monodromy and its exact
    /// decision.
    pub fn read(&self, cells: &[Carrier]) -> Result<BankReading, HnnError> {
        let readings = self
            .pumps
            .iter()
            .enumerate()
            .map(|(member, pump)| {
                let schedule = PumpSchedule::modulated(pump, cells)?;
                let operands = ResonatorOperands::scheduled(
                    member,
                    &self.material,
                    &schedule,
                    &self.admittance,
                    &self.hop,
                    None,
                )?;
                Floquet::of(&operands)?.decide(self.grain)
            })
            .collect::<Result<Vec<_>, HnnError>>()?;
        Ok(BankReading { readings })
    }

    /// [proved-derived; implemented-exact] **The bank's reading of a passage's turn** (module header,
    /// "The passage's monodromy"): each member's monodromy through every crossing of the turn, its
    /// pump modulated by the placed amplitude crossing at each tick ([`PumpSchedule::placed`]), and
    /// its growth enclosed exactly at the relative grain `2^(−g)` ([`Floquet::growth`]); the bank's
    /// joint monodromy is the members' block sum, so its growth is the largest member's. A member
    /// reads the turn only when its pump's period divides the turn's ticks, so the turn is a cycle
    /// of its clock and the product is its Floquet monodromy; otherwise refused. Each tick is
    /// certified by its signed form as a scheduled phase is.
    ///
    /// [definition; agent-inferred] **Realized on integers.** Each executed tick map `T_t` is carried
    /// as `N_t/L_t`, `L_t` the least common denominator of its entries, so the product is the integer
    /// matrix `N = N_(T−1) ⋯ N_0` over `Δ = ∏ L_t` and the multipliers of `M_T = N/Δ` at radius `r` are
    /// those of `N` at `rΔ`: the same monodromy, without a common-denominator reduction at every
    /// product.
    pub fn read_turn(
        &self,
        amplitudes: &[GaussianRat],
        grain: u32,
    ) -> Result<TurnReading, HnnError> {
        let members = (0..self.pumps.len())
            .map(|member| {
                let (_, product, scale) = self.turn_monodromy(member, amplitudes)?;
                Ok(growth_of(&integer_characteristic(&product), &scale, grain))
            })
            .collect::<Result<Vec<_>, HnnError>>()?;
        let joint = joint_of(&members);
        Ok(TurnReading { members, joint })
    }

    /// Member `member`'s turn: each crossing's executed tick map, and the monodromy as the integer
    /// matrix `N` over its scale `Δ` (`M_T = N/Δ`; [`ReceivingBank::read_turn`]).
    fn turn_monodromy(
        &self,
        member: usize,
        amplitudes: &[GaussianRat],
    ) -> Result<(Vec<ExactRatMatrix>, Vec<Vec<BigInt>>, BigInt), HnnError> {
        let pump = &self.pumps[member];
        if !amplitudes.len().is_multiple_of(pump.phases()) {
            return Err(HnnError::Resonator {
                ring: member,
                what: "a member reads a turn only when its pump's period divides the turn",
            });
        }
        let schedule = PumpSchedule::placed(pump, amplitudes)?;
        let n = 2 * self.material.width();
        let mut maps = Vec::with_capacity(schedule.period());
        let mut product: Vec<Vec<BigInt>> = (0..n)
            .map(|i| (0..n).map(|j| BigInt::from(u8::from(i == j))).collect())
            .collect();
        let mut scale = BigInt::one();
        for tick in 0..schedule.period() {
            let map = self.crossing(member, &schedule.block(tick), tick)?;
            let denominator = common_denominator(map.entries());
            let integral: Vec<Vec<BigInt>> = (0..n)
                .map(|i| {
                    (0..n)
                        .map(|j| {
                            let entry = map.get(i, j).expect("in range");
                            entry.numer() * (&denominator / entry.denom())
                        })
                        .collect()
                })
                .collect();
            product = integer_product(&integral, &product);
            scale *= denominator;
            maps.push(map);
        }
        Ok((maps, product, scale))
    }

    /// One crossing's executed tick map for member `member`: the unpumped stiffness with the node
    /// block of its placed carrier, certified by its signed form, solved exactly.
    fn crossing(
        &self,
        member: usize,
        block: &[[Rat; 2]; 2],
        tick: usize,
    ) -> Result<ExactRatMatrix, HnnError> {
        let (capacity, stiffness, _) = self.material.forms();
        let pumped = stiffened(stiffness, block)?;
        if !self.material.signed_form_holds(&pumped, &self.hop)? {
            return Err(HnnError::UncertifiedResonator {
                ring: member,
                phase: tick,
            });
        }
        let phase = Phase::of(
            member,
            &self.material,
            pumped,
            &self.admittance,
            &self.hop,
            None,
            tick,
        )?;
        tick_map(
            &phase.solve.matrix()?,
            capacity,
            &phase.stiffness,
            &self.hop,
        )
    }

    /// [proved-derived; implemented-exact] **The certificate of a turn's reading**: each member's
    /// monodromy through the turn certified at the joint reading's `upper` ([`Floquet::certify`]: `G`
    /// and `upper²G − M_TᵀGM_T` decided by inertia on the exact monodromy), and the executed,
    /// undriven turn from the declared seed (node 0's real displacement one, its imaginary rate one
    /// half) under the placed schedule, every tick's balance checked.
    ///
    /// [definition; agent-inferred] **The metric's attainment.** `G` is the exact Stein solve
    /// ([`attain_metric`]) of the monodromy with each entry rounded toward zero at `ATTAINMENT_BITS`
    /// significant bits of its largest entry: the exact monodromy's entries carry every crossing's
    /// denominators, and nothing of how `G` was attained is trusted. A metric the exact inertia
    /// refuses is attained again by the exact Stein solve of the exact monodromy.
    pub fn certify_turn(
        &self,
        amplitudes: &[GaussianRat],
        reading: &TurnReading,
        grain: u32,
    ) -> Result<TurnCertificate, HnnError> {
        let width = self.material.width();
        let mut certificates = Vec::with_capacity(self.pumps.len());
        let (mut closed, mut ticks) = (0usize, 0usize);
        for (member, pump) in self.pumps.iter().enumerate() {
            let (maps, product, scale) = self.turn_monodromy(member, amplitudes)?;
            let n = product.len();
            let monodromy = ExactRatMatrix::shaped(
                n,
                n,
                product
                    .iter()
                    .map(|row| {
                        row.iter()
                            .map(|entry| Rat::new(entry.clone(), scale.clone()))
                            .collect()
                    })
                    .collect(),
            )?;
            // `det(μ − N/Δ) = Δ^(−n) det(Δμ − N)`: the coefficient of `μ^k` is `c_k Δ^(k − n)`.
            let integral = integer_characteristic(&product);
            let mut power = Rat::one();
            let mut coefficients = vec![Rat::zero(); n + 1];
            for k in (0..=n).rev() {
                coefficients[k] = Rat::from_integer(integral[k].clone()) / &power;
                power *= Rat::from_integer(scale.clone());
            }
            let characteristic = RationalPolynomial::new(coefficients);
            let floquet = Floquet {
                ring: member,
                ticks: maps,
                monodromy,
                characteristic,
            };
            let mut upper = reading.joint.upper.clone();
            let mut power = BigInt::one();
            let scaled: Vec<BigInt> = integral
                .iter()
                .map(|c| {
                    let term = c * &power;
                    power *= &scale;
                    term
                })
                .collect();
            if !schur_inside(&scaled, &upper) {
                // A reading enclosed exactly at a multiplier: one grain above it.
                upper *= Rat::one() + dyadic(grain);
            }
            let rounded = rounded_matrix(floquet.monodromy())?;
            let certificate = match attain_metric(member, &rounded, &upper)
                .and_then(|metric| floquet.certify(&metric, &upper))
            {
                Ok(certificate) => certificate,
                Err(_) => {
                    let metric = attain_metric(member, floquet.monodromy(), &upper)?;
                    floquet.certify(&metric, &upper)?
                }
            };
            certificates.push(certificate);
            let schedule = PumpSchedule::placed(pump, amplitudes)?;
            let operands = ResonatorOperands::scheduled(
                member,
                &self.material,
                &schedule,
                &self.admittance,
                &self.hop,
                None,
            )?;
            let drive = vec![Rat::zero(); width];
            let mut state = [vec![Rat::zero(); width], vec![Rat::zero(); width]];
            state[0][0] = Rat::one();
            state[1][1] = Rat::new(BigInt::one(), BigInt::from(2));
            for tick in 0..operands.phases() {
                let step = operands.step(
                    tick,
                    &drive,
                    [&state[0], &state[1]],
                    &ResonatorRemainders::zero(width),
                    None,
                )?;
                closed += usize::from(step.closes());
                ticks += 1;
                state = step.state;
            }
        }
        Ok(TurnCertificate {
            certificates,
            closed,
            ticks,
        })
    }
}

/// [definition; agent-inferred, September 29] **A turn of the receiving ring** (module header, "The
/// passage's monodromy"): the ring's storage, one complex amplitude per node
/// (`u_(2ν) + i u_(2ν+1)`), in the order its nodes cross the section as the ring turns on. The ring's
/// port map is `P = (· + 1)` and a datum of age `a` is placed at rotation `a`, so the next tick
/// brings node `d − 1` to the section (age `−1`: the first station), then `d − 2`, …, and node `0`
/// (the newest request cell) last: tick `t` reads node `d − 1 − t`, the passage in its own time
/// order around the cycle of the turn.
pub fn turn(storage: &[Rat]) -> Vec<GaussianRat> {
    let nodes = storage.len() / 2;
    (0..nodes)
        .map(|tick| {
            let node = nodes - 1 - tick;
            GaussianRat::new(storage[2 * node].clone(), storage[2 * node + 1].clone())
        })
        .collect()
}

/// [proved-derived; implemented-exact] **The bank's reading of a turn** ([`ReceivingBank::read_turn`]):
/// each member's growth enclosure and the joint (the largest member's).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TurnReading {
    pub members: Vec<Growth>,
    pub joint: Growth,
}

/// [proved-derived; implemented-exact] **A turn reading's certificate**
/// ([`ReceivingBank::certify_turn`]): each member's Floquet certificate at the joint growth, and the
/// executed turn's ticks whose balance closed, of those run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TurnCertificate {
    pub certificates: Vec<FloquetCertificate>,
    pub closed: usize,
    pub ticks: usize,
}

/// [proved-derived; implemented-exact] **A bank's reading**: each member's exact Floquet reading.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BankReading {
    pub readings: Vec<FloquetReading>,
}

impl BankReading {
    /// The members that lock.
    pub fn locked(&self) -> Vec<usize> {
        (0..self.readings.len())
            .filter(|member| self.readings[*member].is_locked())
            .collect()
    }

    /// **The bank's class**: the one member that locks while every other is certified silent; no
    /// class otherwise (a plural lock, none, or an edge).
    pub fn class(&self) -> Option<usize> {
        let locked = self.locked();
        let silent = self.readings.iter().filter(|r| r.is_silent()).count();
        (locked.len() == 1 && silent + 1 == self.readings.len()).then(|| locked[0])
    }
}

// -------------------------------------------------------------------------------------------
// the executed growth's covector

/// [definition; agent-inferred, September 30] **The significant bits of the covector's disks**
/// (`ratio::disk`). Every disk is an enclosure at any precision; the precision decides only whether
/// a certificate passes (fewer bits return a typed refusal, never a wrong covector). At 192 bits the
/// passage's rounding, at most the product of the ticks' row norms times `2^(−192)` relative, stays
/// many binary orders below the readings' own grain on the declared turns (their row norms' product
/// over 60 crossings is below `2^120`).
const COVECTOR_BITS: u32 = 192;

/// The attainment's precision and iterations (an exterior means, trusted nowhere: a root it does
/// not reach fails the Krawczyk test and is refused as a collision). Newton's steps in [`isolate`]
/// carry a 96-bit attainment to the disks' precision.
const ROOT_ATTAINMENT_BITS: u32 = 96;
const ATTAINMENT_ITERATIONS: usize = 64;

/// [definition; agent-inferred, September 30] **The separation's relative grain** `2^(−48)`: every
/// other multiplier must lie inside the dominant's modulus less this fraction of it. A multiplier
/// within it is a tie at the declared grain (typed), never an ordering guessed; 48 bits lie far below
/// the growth's own grain (`2^(−16)` on the declared runs) and far above the half-plane count's
/// resolution (`2^(−96)`).
const SEPARATION_BITS: u32 = 48;

/// [definition; agent-inferred, September 30] **Why a member's growth covector is not returned**
/// (module header, "The executed growth's covector"): the largest modulus has no derivative there,
/// or its certificate did not pass at the declared precision.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CovectorRefusal {
    /// No disk about the attained dominant multiplier passes the Krawczyk test (a multiple root, or
    /// roots too close for the declared precision), or the disk's modulus disagrees with the growth
    /// enclosure: a collision.
    Collision,
    /// A multiplier other than the dominant one and its conjugate lies at or outside the dominant's
    /// modulus lower bound: a tie in modulus, where `max |μ|` is not differentiable.
    Tie,
    /// The adjugate at the multiplier has no row or column clear of zero, or `ℓᵀr` or `μ` is not
    /// clear of zero: the eigen-derivative's denominator is not certified.
    Defective,
}

/// [definition; agent-inferred, September 30] **A member's dominant multiplier, certified**
/// ([`dominant_multiplier`]): a disk holding exactly one simple multiplier (the upper one of a
/// conjugate pair), in the monodromy's own units; whether it is a conjugate pair (else real); and a
/// radius `inner` below its modulus that every other multiplier lies strictly inside.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DominantMultiplier {
    pub disk: Disk,
    pub pair: bool,
    pub inner: Rat,
}

/// [definition; agent-inferred, September 30] **A member's growth covector** (module header, "The
/// executed growth's covector"): the certified multiplier and, per crossing `t` of the turn, the
/// enclosures of `∂ log|μ| / ∂ Re z_t` and `∂ log|μ| / ∂ Im z_t`; or the typed refusal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MemberCovector {
    Resolved {
        member: usize,
        multiplier: DominantMultiplier,
        covector: Vec<[ExactInterval; 2]>,
    },
    Unresolved {
        member: usize,
        refusal: CovectorRefusal,
    },
}

impl MemberCovector {
    /// The member.
    pub fn member(&self) -> usize {
        match self {
            Self::Resolved { member, .. } | Self::Unresolved { member, .. } => *member,
        }
    }

    /// **The covector on the ring's storage** (realified node order), each entry an enclosure:
    /// crossing `t` reads node `d − 1 − t` ([`turn`]). `None` when unresolved.
    pub fn storage(&self) -> Option<Vec<ExactInterval>> {
        let Self::Resolved { covector, .. } = self else {
            return None;
        };
        let nodes = covector.len();
        let mut storage = vec![ExactInterval::point(Rat::zero()); 2 * nodes];
        for (tick, [re, im]) in covector.iter().enumerate() {
            let node = nodes - 1 - tick;
            storage[2 * node] = re.clone();
            storage[2 * node + 1] = im.clone();
        }
        Some(storage)
    }
}

/// [definition; agent-inferred, September 30] **A turn's reading with the covectors of its active
/// members** ([`ReceivingBank::read_turn_covector`]): the reading, and one covector for every
/// member whose enclosure reaches the joint's lower end (the members that may attain
/// `max_m ρ_m`: the max comparison's active branches).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TurnCovector {
    pub reading: TurnReading,
    pub active: Vec<MemberCovector>,
}

/// [definition; agent-inferred, September 30] **The monodromy's variation along a move of the
/// crossing amplitudes, read two ways** ([`ReceivingBank::turn_variation`]): the monodromy `M`,
/// its variation `ΔM` accumulated forward (the dual product `(P, P′) ← (T P, ΔT P + T P′)`) and in
/// reverse (`Σ_t T_(>t) ΔT_t T_(<t)` from the prefix and suffix products); exact, and equal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TurnVariation {
    pub monodromy: ExactRatMatrix,
    pub forward: ExactRatMatrix,
    pub reverse: ExactRatMatrix,
}

/// [definition; agent-inferred, September 30] **The directional derivative of `log |μ|` along a move,
/// read three ways** ([`ReceivingBank::directional_routes`]): the covector paired with the move, the
/// eigen-pairing `Re(ℓᵀ ΔM r / (μ ℓᵀr))` on the exact variation, and the trace
/// `Re(tr(adj(μ − M) ΔM) / (μ χ′(μ)))`; three enclosures of one number.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DirectionalRoutes {
    pub covector: ExactInterval,
    pub eigen: ExactInterval,
    pub trace: ExactInterval,
}

impl DirectionalRoutes {
    /// Whether the three enclosures share a point.
    pub fn agree(&self) -> bool {
        let lower = self
            .covector
            .lower
            .clone()
            .max(self.eigen.lower.clone())
            .max(self.trace.lower.clone());
        let upper = self
            .covector
            .upper
            .clone()
            .min(self.eigen.upper.clone())
            .min(self.trace.upper.clone());
        lower <= upper
    }
}

/// [proved-standard; implemented-exact] **The adjugate's coefficients**: `adj(νI − N) = Σ_k ν^k A_k`
/// for `det(νI − N) = Σ_k c_k ν^k` (monic), `A_(n−1) = I`, `A_(k−1) = N A_k + c_k I`, on integers;
/// `N A_0 + c_0 I = 0` closes the recurrence (Cayley–Hamilton), checked.
fn adjugate_coefficients(
    product: &[Vec<BigInt>],
    characteristic: &[BigInt],
) -> Option<Vec<Vec<Vec<BigInt>>>> {
    let n = product.len();
    let identity: Vec<Vec<BigInt>> = (0..n)
        .map(|i| (0..n).map(|j| BigInt::from(u8::from(i == j))).collect())
        .collect();
    let mut coefficients = vec![identity; n];
    for k in (1..n).rev() {
        let mut next = integer_product(product, &coefficients[k]);
        for (i, row) in next.iter_mut().enumerate() {
            row[i] += &characteristic[k];
        }
        coefficients[k - 1] = next;
    }
    let mut closing = integer_product(product, &coefficients[0]);
    for (i, row) in closing.iter_mut().enumerate() {
        row[i] += &characteristic[0];
    }
    closing
        .iter()
        .all(|row| row.iter().all(Zero::is_zero))
        .then_some(coefficients)
}

/// [definition; agent-inferred, September 30] **The dominant multiplier of `M = N/Δ`, certified**
/// (module header, "The executed growth's covector"), from the integer coefficients of
/// `det(νI − N)` (ascending, monic), the scale `Δ` and the growth enclosure:
/// - in the chart `μ = σs`, `σ = 2^e` the least power of two above the growth's upper end, the
///   monic `p(s) = χ_M(σs)/σ^n` has every root in the unit disc; its coefficients
///   `c_k/(Δσ)^(n−k)` are held as disks by one division each ([`quotient`]);
/// - every root is attained ([`attained_roots`]) and isolated by the Krawczyk test ([`isolate`]):
///   on the real axis when its attained point is (its disk symmetric, its root real), else off it;
///   when the `n` disks are pairwise disjoint they hold the `n` roots, each simple;
/// - the dominant disk (the largest center) is real, or disjoint from its conjugate with exactly
///   one other disk (its conjugate partner) meeting its conjugate: a conjugate pair;
/// - every other disk lies strictly inside `inner`, the dominant's modulus lower bound less a
///   relative `2^(−SEPARATION_BITS)`: no other multiplier ties it in modulus.
///
/// When not every root is isolated (a small root the precision does not reach), the dominant one
/// alone is isolated and the placement at `inner` counts the multipliers at or outside it exactly
/// ([`Floquet::placement`]'s law), one (real) or two (the pair). Otherwise refused:
/// [`CovectorRefusal::Collision`] (no disk, overlapping disks, an ambiguous partner) or
/// [`CovectorRefusal::Tie`] (another multiplier at the dominant's modulus).
pub fn dominant_multiplier(
    characteristic: &[BigInt],
    scale: &BigInt,
    growth: &Growth,
) -> Result<Result<DominantMultiplier, CovectorRefusal>, HnnError> {
    let n = characteristic.len() - 1;
    let exponent = crate::ratio::disk::floor_log2(&growth.upper) + 1;
    let sigma = power_of_two(exponent);
    // p_k = c_k / (Δ^(n−k) 2^(e(n−k))), each by one division.
    let mut disks = vec![Disk::real(Rat::zero()); n + 1];
    let mut power = BigInt::one();
    for k in (0..=n).rev() {
        disks[k] = quotient(
            &characteristic[k],
            &power,
            exponent * (n - k) as i64,
            COVECTOR_BITS,
        );
        power *= scale;
    }
    let centers: Vec<GaussianRat> = disks.iter().map(|d| d.center.clone()).collect();
    let attained = attained_roots(&centers, ROOT_ATTAINMENT_BITS, ATTAINMENT_ITERATIONS);
    if attained.len() != n {
        return Ok(Err(CovectorRefusal::Collision));
    }
    let near_real = |z: &GaussianRat| -> bool {
        let grain = root_upper(&z.norm_sq())
            * Rat::new(
                BigInt::one(),
                BigInt::one() << (ROOT_ATTAINMENT_BITS / 2) as usize,
            );
        z.im.abs() <= grain
    };
    let isolated: Vec<Option<Disk>> = attained
        .iter()
        .map(|z| {
            if near_real(z) {
                isolate(&disks, z, true, COVECTOR_BITS)
                    .or_else(|| isolate(&disks, z, false, COVECTOR_BITS))
            } else {
                isolate(&disks, z, false, COVECTOR_BITS)
            }
        })
        .collect();
    let dominant = (0..n)
        .max_by(|&a, &b| attained[a].norm_sq().cmp(&attained[b].norm_sq()))
        .expect("a root");
    let Some(mut disk) = isolated[dominant].clone() else {
        return Ok(Err(CovectorRefusal::Collision));
    };
    let mut pair = !disk.center.is_real();
    if pair {
        if disk.center.im.is_negative() {
            disk = disk.conj();
        }
        if !disk.disjoint(&disk.conj()) {
            return Ok(Err(CovectorRefusal::Collision));
        }
    }
    let inner_s = disk.modulus_lower();
    if !inner_s.is_positive() {
        return Ok(Err(CovectorRefusal::Collision));
    }
    let shrink = Rat::one() - Rat::new(BigInt::one(), BigInt::one() << SEPARATION_BITS as usize);
    let inner = crate::holon::deposition::significant(
        &(&inner_s * &sigma * shrink),
        SEPARATION_BITS,
        false,
    );
    let inner_chart = &inner / &sigma;
    let every = isolated.iter().all(Option::is_some)
        && (0..n).all(|i| {
            ((i + 1)..n).all(|j| {
                isolated[i]
                    .as_ref()
                    .zip(isolated[j].as_ref())
                    .is_some_and(|(a, b)| a.disjoint(b))
            })
        });
    if every {
        // Every root in its own disk: the conjugate partner is the one disk meeting the dominant's
        // conjugate; every other disk must lie strictly inside `inner`.
        let conjugate = isolated[dominant].as_ref().expect("isolated").conj();
        let partners: Vec<usize> = (0..n)
            .filter(|&j| j != dominant)
            .filter(|&j| !isolated[j].as_ref().expect("isolated").disjoint(&conjugate))
            .collect();
        if pair && partners.len() != 1 {
            return Ok(Err(CovectorRefusal::Collision));
        }
        if !pair && !partners.is_empty() {
            // A real dominant root's conjugate is itself.
            return Ok(Err(CovectorRefusal::Collision));
        }
        for j in (0..n).filter(|&j| j != dominant && !partners.contains(&j)) {
            if isolated[j].as_ref().expect("isolated").modulus_upper() >= inner_chart {
                return Ok(Err(CovectorRefusal::Tie));
            }
        }
    } else {
        // The exact count at `inner` (the slower route, read only where the precision does not
        // isolate every root).
        let rational = RationalPolynomial::new(
            (0..=n)
                .map(|k| {
                    Rat::from_integer(characteristic[k].clone())
                        / Rat::from_integer(scale.pow((n - k) as u32))
                })
                .collect(),
        );
        let placed = match placement_of(&rational, n, &inner) {
            Ok(placed) => placed,
            // A multiplier on or too near the separation circle for the exact count: a tie there.
            Err(HnnError::Polynomial(_)) => return Ok(Err(CovectorRefusal::Tie)),
            Err(error) => return Err(error),
        };
        let expected = if pair { 2 } else { 1 };
        let reached = placed.outside + placed.on;
        if reached > expected {
            return Ok(Err(CovectorRefusal::Tie));
        }
        if reached < expected {
            return Ok(Err(CovectorRefusal::Collision));
        }
    }
    pair = pair && disk.disjoint(&disk.conj());
    let upper = disk.modulus_upper() * &sigma;
    if upper < growth.lower || inner > growth.upper {
        return Ok(Err(CovectorRefusal::Collision));
    }
    Ok(Ok(DominantMultiplier {
        disk: Disk::new(disk.center.scale(&sigma), &disk.radius * &sigma),
        pair,
        inner,
    }))
}

/// `2^e`.
fn power_of_two(exponent: i64) -> Rat {
    if exponent >= 0 {
        Rat::from_integer(BigInt::one() << exponent as usize)
    } else {
        Rat::new(BigInt::one(), BigInt::one() << (-exponent) as usize)
    }
}

/// `T v` over disks, `T` exact.
fn apply_disks(matrix: &ExactRatMatrix, vector: &[Disk], transpose: bool) -> Vec<Disk> {
    let n = vector.len();
    (0..n)
        .map(|i| {
            let mut sum = Disk::real(Rat::zero());
            for (j, v) in vector.iter().enumerate() {
                let entry = if transpose {
                    matrix.get(j, i)
                } else {
                    matrix.get(i, j)
                }
                .expect("in range");
                if !entry.is_zero() {
                    sum = sum.add(&v.scale(entry, COVECTOR_BITS), COVECTOR_BITS);
                }
            }
            sum
        })
        .collect()
}

/// `uᵀ A v` over disks, `A` exact.
fn bilinear_disks(left: &[Disk], matrix: &ExactRatMatrix, right: &[Disk]) -> Disk {
    let moved = apply_disks(matrix, right, false);
    let mut sum = Disk::real(Rat::zero());
    for (l, m) in left.iter().zip(&moved) {
        sum = sum.add(&l.mul(m, COVECTOR_BITS), COVECTOR_BITS);
    }
    sum
}

/// The eigen data of a certified multiplier: `adj(μ − M)` over disks (as the scaled
/// `adj(ν − N)/(Δσ)^(n−1)`), its chosen column `r` and row `ℓ`, and `p′(s)` at the multiplier in the
/// chart `μ = σs`.
struct EigenDisks {
    adjugate: Vec<Vec<Disk>>,
    right: Vec<Disk>,
    left: Vec<Disk>,
    slope: Disk,
    multiplier: Disk,
}

impl EigenDisks {
    fn of(
        product: &[Vec<BigInt>],
        characteristic: &[BigInt],
        scale: &BigInt,
        multiplier: &DominantMultiplier,
        growth: &Growth,
    ) -> Result<Option<Self>, HnnError> {
        let n = product.len();
        let Some(coefficients) = adjugate_coefficients(product, characteristic) else {
            return Ok(None);
        };
        let exponent = crate::ratio::disk::floor_log2(&growth.upper) + 1;
        let sigma = power_of_two(exponent);
        let s = Disk::new(
            multiplier.disk.center.scale(&(Rat::one() / &sigma)),
            &multiplier.disk.radius / &sigma,
        );
        // B(s) = Σ_k s^k (Δσ)^(k − (n − 1)) A_k by Horner over k, each entry of A_k held by one
        // division by Δ^(n − 1 − k).
        let powers: Vec<BigInt> = (0..n).map(|k| scale.pow(k as u32)).collect();
        let mut adjugate = vec![vec![Disk::real(Rat::zero()); n]; n];
        for k in (0..n).rev() {
            let depth = n - 1 - k;
            for i in 0..n {
                for j in 0..n {
                    let term = quotient(
                        &coefficients[k][i][j],
                        &powers[depth],
                        exponent * depth as i64,
                        COVECTOR_BITS,
                    );
                    adjugate[i][j] = adjugate[i][j]
                        .mul(&s, COVECTOR_BITS)
                        .add(&term, COVECTOR_BITS);
                }
            }
        }
        let size = |v: &[Disk]| -> Rat { v.iter().map(|d| d.center.norm_sq()).sum() };
        let column = (0..n)
            .max_by(|&a, &b| {
                let ca: Vec<Disk> = (0..n).map(|i| adjugate[i][a].clone()).collect();
                let cb: Vec<Disk> = (0..n).map(|i| adjugate[i][b].clone()).collect();
                size(&ca).cmp(&size(&cb))
            })
            .expect("a column");
        let row = (0..n)
            .max_by(|&a, &b| size(&adjugate[a]).cmp(&size(&adjugate[b])))
            .expect("a row");
        let right: Vec<Disk> = (0..n).map(|i| adjugate[i][column].clone()).collect();
        let left = adjugate[row].clone();
        if !right.iter().any(Disk::excludes_zero) || !left.iter().any(Disk::excludes_zero) {
            return Ok(None);
        }
        // p′(s) in the chart: Σ k p_k s^(k−1), p_k = c_k/(Δσ)^(n−k).
        let mut slope = Disk::real(Rat::zero());
        let mut power = BigInt::one();
        let mut terms = vec![Disk::real(Rat::zero()); n + 1];
        for k in (1..=n).rev() {
            terms[k] = quotient(
                &(&characteristic[k] * BigInt::from(k)),
                &power,
                exponent * (n - k) as i64,
                COVECTOR_BITS,
            );
            power *= scale;
        }
        for term in terms.iter().skip(1).rev() {
            slope = slope.mul(&s, COVECTOR_BITS).add(term, COVECTOR_BITS);
        }
        Ok(Some(Self {
            adjugate,
            right,
            left,
            slope,
            multiplier: multiplier.disk.clone(),
        }))
    }

    /// `ℓᵀr · μ`, the eigen-derivative's denominator, or `None` when it is not clear of zero.
    fn denominator(&self) -> Option<Disk> {
        let mut pairing = Disk::real(Rat::zero());
        for (l, r) in self.left.iter().zip(&self.right) {
            pairing = pairing.add(&l.mul(r, COVECTOR_BITS), COVECTOR_BITS);
        }
        let denominator = pairing.mul(&self.multiplier, COVECTOR_BITS);
        denominator.excludes_zero().then_some(denominator)
    }
}

impl ReceivingBank {
    /// **One crossing's executed tick map and its derivatives** in the crossing amplitude's two
    /// coordinates (module header, "The executed growth's covector"): with the carrier
    /// `c = w z`, `w = a² s^t`, the node block `−2pR(c)` is linear in `z`, so
    /// `∂K_t/∂Re z = −2pR(w)`, `∂K_t/∂Im z = −2pR(iw)` on every node; the operator moves by
    /// `ΔM = (h²/2)ΔK`, the executed solve by `ΔX = −X ΔM X` (the solve's derivative), and the tick
    /// `T = [[I − h²XK, 2hXC], [−2hXK, 4XC − I]]` by
    /// `ΔT = [[−h²(ΔX K + X ΔK), 2h ΔX C], [−2h(ΔX K + X ΔK), 4 ΔX C]]`.
    fn crossing_variation(
        &self,
        member: usize,
        amplitude: &GaussianRat,
        tick: usize,
    ) -> Result<(ExactRatMatrix, [ExactRatMatrix; 2]), HnnError> {
        let pump = &self.pumps[member];
        let carrier = pump.carrier(tick % pump.phases()).as_gaussian();
        let (capacity, stiffness, _) = self.material.forms();
        let pumped = stiffened(
            stiffness,
            &pump_block(pump.strength(), &carrier.mul(amplitude)),
        )?;
        if !self.material.signed_form_holds(&pumped, &self.hop)? {
            return Err(HnnError::UncertifiedResonator {
                ring: member,
                phase: tick,
            });
        }
        let phase = Phase::of(
            member,
            &self.material,
            pumped,
            &self.admittance,
            &self.hop,
            None,
            tick,
        )?;
        let solve = phase.solve.matrix()?;
        let map = tick_map(&solve, capacity, &phase.stiffness, &self.hop)?;
        let n = capacity.rows();
        let zero = ExactRatMatrix::zero(n, n)?;
        let h = &self.hop;
        let half_square = h * h / integer(2);
        let variations = [carrier.clone(), carrier.mul(&GaussianRat::i())].map(|direction| {
            let d_stiffness = stiffened(&zero, &pump_block(pump.strength(), &direction))?;
            let d_operator = d_stiffness.scaled(&half_square);
            let d_solve = solve
                .multiply(&d_operator)?
                .multiply(&solve)?
                .scaled(&integer(-1));
            let d_solved_stiffness = d_solve
                .multiply(&phase.stiffness)?
                .add(&solve.multiply(&d_stiffness)?)?;
            let d_solved_capacity = d_solve.multiply(capacity)?;
            let blocks = [
                d_solved_stiffness.scaled(&(-(h * h))),
                d_solved_capacity.scaled(&(integer(2) * h)),
                d_solved_stiffness.scaled(&(integer(-2) * h)),
                d_solved_capacity.scaled(&integer(4)),
            ];
            Ok::<ExactRatMatrix, HnnError>(ExactRatMatrix::shaped(
                2 * n,
                2 * n,
                (0..2 * n)
                    .map(|i| {
                        (0..2 * n)
                            .map(|j| {
                                blocks[2 * (i / n) + j / n]
                                    .get(i % n, j % n)
                                    .expect("in range")
                                    .clone()
                            })
                            .collect()
                    })
                    .collect(),
            )?)
        });
        let [re, im] = variations;
        Ok((map, [re?, im?]))
    }

    /// **Whether every crossing of a turn is admissible** for every member: each tick's pumped
    /// stiffness passes the signed form `2C + hD + (h²/2)K_t ⪰ 0` ([`ReceivingBank::read_turn`]
    /// refuses a turn that does not), read without solving a tick.
    pub fn admits(&self, amplitudes: &[GaussianRat]) -> Result<bool, HnnError> {
        let (_, stiffness, _) = self.material.forms();
        for pump in &self.pumps {
            for (tick, amplitude) in amplitudes.iter().enumerate() {
                let carrier = pump
                    .carrier(tick % pump.phases())
                    .as_gaussian()
                    .mul(amplitude);
                let pumped = stiffened(stiffness, &pump_block(pump.strength(), &carrier))?;
                if !self.material.signed_form_holds(&pumped, &self.hop)? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// Every member's turn (its maps, the integer product and scale), its characteristic
    /// polynomial and its growth enclosure.
    #[allow(clippy::type_complexity)]
    fn members_turn(
        &self,
        amplitudes: &[GaussianRat],
        grain: u32,
    ) -> Result<
        Vec<(
            Vec<ExactRatMatrix>,
            Vec<Vec<BigInt>>,
            BigInt,
            Vec<BigInt>,
            Growth,
        )>,
        HnnError,
    > {
        (0..self.pumps.len())
            .map(|member| {
                let (maps, product, scale) = self.turn_monodromy(member, amplitudes)?;
                let characteristic = integer_characteristic(&product);
                let growth = growth_of(&characteristic, &scale, grain);
                Ok((maps, product, scale, characteristic, growth))
            })
            .collect()
    }

    /// [proved-derived; implemented-exact] **The turn's reading with its active members' growth
    /// covectors** (module header, "The executed growth's covector"). The reading is
    /// [`ReceivingBank::read_turn`]'s. A member is active when its enclosure reaches the joint's
    /// lower end (`upper_m ≥ lower_joint`: it may attain the largest growth). For each active
    /// member, its dominant multiplier is certified ([`dominant_multiplier`]); its eigenvectors are
    /// a column `r` and a row `ℓ` of `adj(μ − M)` over disks; the forward vectors
    /// `f_t = T_(t−1)⋯T_0 r` and backward `b_t = (T_(T−1)⋯T_(t+1))ᵀ ℓ` pass through the executed
    /// ticks; and crossing `t`'s entries are `Re(b_tᵀ ∂T_t f_t / (μ ℓᵀr))` in each coordinate, the
    /// simple root's eigen-derivative `D log|μ|[ΔM] = Re(ℓᵀ ΔM r / (μ ℓᵀ r))` with
    /// `ΔM = Σ_t T_(>t) ΔT_t T_(<t)`. The operands are the turn's own and transient; nothing is
    /// retained.
    pub fn read_turn_covector(
        &self,
        amplitudes: &[GaussianRat],
        grain: u32,
    ) -> Result<TurnCovector, HnnError> {
        let turns = self.members_turn(amplitudes, grain)?;
        let members: Vec<Growth> = turns.iter().map(|turn| turn.4.clone()).collect();
        let joint = joint_of(&members);
        let reading = TurnReading { members, joint };
        let active = (0..self.pumps.len())
            .filter(|&member| reading.members[member].upper >= reading.joint.lower)
            .map(|member| {
                let (maps, product, scale, characteristic, growth) = &turns[member];
                self.member_covector(
                    member,
                    amplitudes,
                    maps,
                    product,
                    scale,
                    characteristic,
                    growth,
                )
            })
            .collect::<Result<Vec<_>, HnnError>>()?;
        Ok(TurnCovector { reading, active })
    }

    /// One crossing's operands over disks: the executed solve `X_t` and the pumped stiffness `K_t`,
    /// and the stiffness's derivatives in the amplitude's two coordinates (`−2pR(w)`, `−2pR(iw)` on
    /// every node, `w = a² s^t`).
    fn crossing_disks(
        &self,
        member: usize,
        amplitude: &GaussianRat,
        tick: usize,
    ) -> Result<[Vec<Vec<DyadicDisk>>; 4], HnnError> {
        let pump = &self.pumps[member];
        let carrier = pump.carrier(tick % pump.phases()).as_gaussian();
        let (_, stiffness, _) = self.material.forms();
        let pumped = stiffened(
            stiffness,
            &pump_block(pump.strength(), &carrier.mul(amplitude)),
        )?;
        if !self.material.signed_form_holds(&pumped, &self.hop)? {
            return Err(HnnError::UncertifiedResonator {
                ring: member,
                phase: tick,
            });
        }
        let phase = Phase::of(
            member,
            &self.material,
            pumped,
            &self.admittance,
            &self.hop,
            None,
            tick,
        )?;
        let n = stiffness.rows();
        let zero = ExactRatMatrix::zero(n, n)?;
        let disks = |matrix: &ExactRatMatrix| -> Vec<Vec<DyadicDisk>> {
            (0..n)
                .map(|i| {
                    (0..n)
                        .map(|j| {
                            DyadicDisk::real(matrix.get(i, j).expect("in range"), COVECTOR_BITS)
                        })
                        .collect()
                })
                .collect()
        };
        let d_re = stiffened(&zero, &pump_block(pump.strength(), &carrier))?;
        let d_im = stiffened(
            &zero,
            &pump_block(pump.strength(), &carrier.mul(&GaussianRat::i())),
        )?;
        Ok([
            disks(&phase.solve.matrix()?),
            disks(&phase.stiffness),
            disks(&d_re),
            disks(&d_im),
        ])
    }

    /// One active member's covector ([`ReceivingBank::read_turn_covector`]).
    ///
    /// [proved-derived; implemented-exact] **The passage by blocks.** With `C`, `K_t` and `X_t`
    /// symmetric (the material's forms are checked symmetric, the pump block is, so `M_t` and its
    /// solve are), the tick `T = [[I − h²XK, 2hXC], [−2hXK, 4XC − I]]` acts on `f = (f₁, f₂)` as
    /// `y = X(−h²Kf₁ + 2hCf₂)`, `Tf = (f₁ + y, −f₂ + (2/h)y)`, and its transpose on `b = (b₁, b₂)` as
    /// `u = h²b₁ + 2hb₂`, `a = Xu`, `Tᵀb = (b₁ − Ka, −b₂ + (2/h)Ca)`. Its variation
    /// `ΔT = [[−h²(ΔX K + X ΔK), 2h ΔX C], [−2h(ΔX K + X ΔK), 4 ΔX C]]` with `ΔX = −(h²/2) X ΔK X` pairs as
    /// `bᵀ ΔT f = aᵀ ΔK r`, `r = −y/2 − f₁`: expanding, `bᵀΔTf = −uᵀ(ΔX Kf₁ + X ΔK f₁) + (2/h)uᵀ ΔX Cf₂`,
    /// and `−uᵀΔX p = (h²/2)aᵀΔK Xp`, `uᵀXΔKf₁ = aᵀΔKf₁`, `(2/h)uᵀΔX q = −h aᵀΔK Xq` with `p = Kf₁`,
    /// `q = Cf₂`, so `bᵀΔTf = aᵀΔK(X((h²/2)p − hq) − f₁)` and `X((h²/2)p − hq) = −y/2`. So each
    /// crossing's entries are `Re(a_tᵀ ∂K r_t / (μ ℓᵀr))`.
    ///
    /// [definition; agent-inferred, September 30] **The passage runs on the exact tick maps**, held as
    /// dyadic disks ([`DyadicDisk`]), and the blocks read only each crossing's own `r_t` and `a_t`: a
    /// disk's radius grows by the absolute entries of what it passes through, and the blocks'
    /// absolute entries lose the cancellation inside `I − h²XK` (measured on a drawn turn of 60
    /// crossings: the passage by blocks widened the covector to an enclosure of width between 4 and 5, the
    /// passage by the maps to one below `2^(−56)`). Held to the exact variation, three ways, by the
    /// owner's tests (`hnn::tests::executed`).
    #[allow(clippy::too_many_arguments)]
    fn member_covector(
        &self,
        member: usize,
        amplitudes: &[GaussianRat],
        maps: &[ExactRatMatrix],
        product: &[Vec<BigInt>],
        scale: &BigInt,
        characteristic: &[BigInt],
        growth: &Growth,
    ) -> Result<MemberCovector, HnnError> {
        let multiplier = match dominant_multiplier(characteristic, scale, growth)? {
            Ok(multiplier) => multiplier,
            Err(refusal) => return Ok(MemberCovector::Unresolved { member, refusal }),
        };
        let refuse = |refusal| Ok(MemberCovector::Unresolved { member, refusal });
        let Some(eigen) = EigenDisks::of(product, characteristic, scale, &multiplier, growth)?
        else {
            return refuse(CovectorRefusal::Defective);
        };
        let Some(denominator) = eigen.denominator() else {
            return refuse(CovectorRefusal::Defective);
        };
        let Some(inverse) = denominator.inverse(COVECTOR_BITS) else {
            return refuse(CovectorRefusal::Defective);
        };
        let ticks = maps.len();
        let n = self.material.width();
        let (capacity, _, _) = self.material.forms();
        let capacity: Vec<Vec<DyadicDisk>> = (0..n)
            .map(|i| {
                (0..n)
                    .map(|j| DyadicDisk::real(capacity.get(i, j).expect("in range"), COVECTOR_BITS))
                    .collect()
            })
            .collect();
        let h = &self.hop;
        let (h_square, twice_h) = (h * h, integer(2) * h);
        let half = Rat::new(BigInt::one(), BigInt::from(2));
        let operands: Vec<[Vec<Vec<DyadicDisk>>; 4]> = (0..ticks)
            .map(|tick| self.crossing_disks(member, &amplitudes[tick], tick))
            .collect::<Result<_, HnnError>>()?;
        let apply = |matrix: &[Vec<DyadicDisk>], vector: &[DyadicDisk]| -> Vec<DyadicDisk> {
            matrix
                .iter()
                .map(|row| {
                    row.iter()
                        .zip(vector)
                        .fold(DyadicDisk::zero(), |sum, (m, v)| {
                            if m.is_zero() {
                                sum
                            } else {
                                sum.add(&m.mul(v, COVECTOR_BITS), COVECTOR_BITS)
                            }
                        })
                })
                .collect()
        };
        let combine = |a: &[DyadicDisk], x: &Rat, b: &[DyadicDisk], y: &Rat| -> Vec<DyadicDisk> {
            a.iter()
                .zip(b)
                .map(|(p, q)| {
                    p.scale(x, COVECTOR_BITS)
                        .add(&q.scale(y, COVECTOR_BITS), COVECTOR_BITS)
                })
                .collect()
        };
        let of = |v: &[Disk]| -> Vec<DyadicDisk> {
            v.iter().map(|d| DyadicDisk::of(d, COVECTOR_BITS)).collect()
        };
        let inverse = DyadicDisk::of(&inverse, COVECTOR_BITS);
        // The passage itself through each exact tick map (its entries' own cancellations kept, so
        // a disk's radius grows by the map's absolute entries, not by its blocks'); the blocks read
        // only each crossing's own terms.
        let map_disks: Vec<Vec<Vec<DyadicDisk>>> = maps
            .iter()
            .map(|map| {
                (0..2 * n)
                    .map(|i| {
                        (0..2 * n)
                            .map(|j| {
                                DyadicDisk::real(map.get(i, j).expect("in range"), COVECTOR_BITS)
                            })
                            .collect()
                    })
                    .collect()
            })
            .collect();
        let transposed = |matrix: &[Vec<DyadicDisk>]| -> Vec<Vec<DyadicDisk>> {
            (0..matrix.len())
                .map(|j| matrix.iter().map(|row| row[j].clone()).collect())
                .collect()
        };
        // Forward: r_t = −y_t/2 − f₁ at each crossing, y_t = X_t(−h²K_t f₁ + 2hC f₂).
        let mut residues = Vec::with_capacity(ticks);
        let mut vector = of(&eigen.right);
        for ([solve, stiffness, _, _], map) in operands.iter().zip(&map_disks) {
            let (first, second) = vector.split_at(n);
            let pushed = apply(stiffness, first);
            let stored = apply(&capacity, second);
            let y = apply(
                solve,
                &combine(&pushed, &-h_square.clone(), &stored, &twice_h),
            );
            residues.push(combine(&y, &-half.clone(), first, &-Rat::one()));
            vector = apply(map, &vector);
        }
        // Backward: a_t = X_t u_t at each crossing, u_t = h²b₁ + 2hb₂.
        let mut lifts = vec![Vec::new(); ticks];
        let mut vector = of(&eigen.left);
        for tick in (0..ticks).rev() {
            let [solve, _, _, _] = &operands[tick];
            let (first, second) = vector.split_at(n);
            let u = combine(first, &h_square, second, &twice_h);
            lifts[tick] = apply(solve, &u);
            vector = apply(&transposed(&map_disks[tick]), &vector);
        }
        let covector = (0..ticks)
            .map(|tick| {
                let [_, _, d_re, d_im] = &operands[tick];
                [d_re, d_im].map(|variation| {
                    let moved = apply(variation, &residues[tick]);
                    lifts[tick]
                        .iter()
                        .zip(&moved)
                        .fold(DyadicDisk::zero(), |sum, (a, m)| {
                            sum.add(&a.mul(m, COVECTOR_BITS), COVECTOR_BITS)
                        })
                        .mul(&inverse, COVECTOR_BITS)
                        .disk()
                        .real_part()
                })
            })
            .collect();
        Ok(MemberCovector::Resolved {
            member,
            multiplier,
            covector,
        })
    }

    /// Each crossing's variation along a move `δ` of the amplitudes:
    /// `ΔT_t = ∂T_t/∂Re z · Re δ_t + ∂T_t/∂Im z · Im δ_t`.
    fn crossing_moves(
        &self,
        member: usize,
        amplitudes: &[GaussianRat],
        direction: &[GaussianRat],
    ) -> Result<(Vec<ExactRatMatrix>, Vec<ExactRatMatrix>), HnnError> {
        let mut maps = Vec::with_capacity(amplitudes.len());
        let mut moves = Vec::with_capacity(amplitudes.len());
        for (tick, (amplitude, delta)) in amplitudes.iter().zip(direction).enumerate() {
            let (map, [re, im]) = self.crossing_variation(member, amplitude, tick)?;
            moves.push(re.scaled(&delta.re).add(&im.scaled(&delta.im))?);
            maps.push(map);
        }
        Ok((maps, moves))
    }

    /// [proved-derived; implemented-exact] **The monodromy's variation, forward and in reverse**
    /// ([`TurnVariation`]): exact, and equal by the product rule.
    pub fn turn_variation(
        &self,
        member: usize,
        amplitudes: &[GaussianRat],
        direction: &[GaussianRat],
    ) -> Result<TurnVariation, HnnError> {
        let (maps, moves) = self.crossing_moves(member, amplitudes, direction)?;
        let n = 2 * self.material.width();
        let identity = ExactRatMatrix::identity(n)?;
        let (mut product, mut tangent) = (identity.clone(), ExactRatMatrix::zero(n, n)?);
        for (map, moved) in maps.iter().zip(&moves) {
            tangent = moved.multiply(&product)?.add(&map.multiply(&tangent)?)?;
            product = map.multiply(&product)?;
        }
        let ticks = maps.len();
        let mut prefix = vec![identity.clone(); ticks + 1];
        for tick in 0..ticks {
            prefix[tick + 1] = maps[tick].multiply(&prefix[tick])?;
        }
        let mut suffix = vec![identity; ticks + 1];
        for tick in (0..ticks).rev() {
            suffix[tick] = suffix[tick + 1].multiply(&maps[tick])?;
        }
        let mut reverse = ExactRatMatrix::zero(n, n)?;
        for tick in 0..ticks {
            reverse = reverse.add(
                &suffix[tick + 1]
                    .multiply(&moves[tick])?
                    .multiply(&prefix[tick])?,
            )?;
        }
        Ok(TurnVariation {
            monodromy: product,
            forward: tangent,
            reverse,
        })
    }

    /// [proved-derived; implemented-exact] **The directional derivative of a member's `log |μ|`
    /// along a move `δ`, three ways** ([`DirectionalRoutes`]): the covector paired with `δ`
    /// (`Σ_t` of its enclosures times `Re δ_t`, `Im δ_t`), the eigen-pairing on the exact forward
    /// variation, and the trace of the adjugate against it over `μ p′`; `None` when the member's
    /// covector is refused.
    pub fn directional_routes(
        &self,
        member: usize,
        amplitudes: &[GaussianRat],
        direction: &[GaussianRat],
        grain: u32,
    ) -> Result<Option<DirectionalRoutes>, HnnError> {
        let (maps, product, scale) = self.turn_monodromy(member, amplitudes)?;
        let characteristic = integer_characteristic(&product);
        let growth = growth_of(&characteristic, &scale, grain);
        let MemberCovector::Resolved {
            multiplier,
            covector,
            ..
        } = self.member_covector(
            member,
            amplitudes,
            &maps,
            &product,
            &scale,
            &characteristic,
            &growth,
        )?
        else {
            return Ok(None);
        };
        let mut paired = ExactInterval::point(Rat::zero());
        for ([re, im], delta) in covector.iter().zip(direction) {
            for (entry, coordinate) in [(re, &delta.re), (im, &delta.im)] {
                let (a, b) = (&entry.lower * coordinate, &entry.upper * coordinate);
                paired = ExactInterval {
                    lower: &paired.lower + a.clone().min(b.clone()),
                    upper: &paired.upper + a.max(b),
                };
            }
        }
        let variation = self.turn_variation(member, amplitudes, direction)?.forward;
        let Some(eigen) = EigenDisks::of(&product, &characteristic, &scale, &multiplier, &growth)?
        else {
            return Ok(None);
        };
        let Some(denominator) = eigen.denominator() else {
            return Ok(None);
        };
        let eigen_route = bilinear_disks(&eigen.left, &variation, &eigen.right)
            .div(&denominator, COVECTOR_BITS)
            .map(|d| d.real_part());
        // tr(adj(μ − M) ΔM)/(μ χ′(μ)) = tr(B ΔM)/(μ p′(s)) in the chart (module header).
        let n = variation.rows();
        let mut trace = Disk::real(Rat::zero());
        for i in 0..n {
            for j in 0..n {
                let entry = variation.get(j, i)?;
                if !entry.is_zero() {
                    trace = trace.add(
                        &eigen.adjugate[i][j].scale(entry, COVECTOR_BITS),
                        COVECTOR_BITS,
                    );
                }
            }
        }
        let trace_route = eigen
            .slope
            .mul(&multiplier.disk, COVECTOR_BITS)
            .inverse(COVECTOR_BITS)
            .map(|inverse| trace.mul(&inverse, COVECTOR_BITS).real_part());
        let (Some(eigen_route), Some(trace_route)) = (eigen_route, trace_route) else {
            return Ok(None);
        };
        Ok(Some(DirectionalRoutes {
            covector: paired,
            eigen: eigen_route,
            trace: trace_route,
        }))
    }
}

/// The joint reading of the members' enclosures: the largest member's.
fn joint_of(members: &[Growth]) -> Growth {
    Growth {
        lower: members
            .iter()
            .map(|growth| growth.lower.clone())
            .max()
            .expect("a bank has a member"),
        upper: members
            .iter()
            .map(|growth| growth.upper.clone())
            .max()
            .expect("a bank has a member"),
    }
}

// -------------------------------------------------------------------------------------------
// the scalar ring's lattice tick in fixed-denominator integers

/// [definition; agent-inferred, October 10; the
/// [LibriSpeech programme record](../../../../research/records/2026-10-10_LIBRISPEECH_IS_THE_PAIRED_ACOUSTIC_PROGRAMME_AND_ITS_INGESTION_CONTRACT.md)
/// §3, M1] **A scalar ring's lattice tick, in fixed-denominator integers.** It realizes
/// [`ResonatorOperands::step`] on a lattice `2^(−L)`, exactly, for a ring whose capacity, stiffness and
/// dissipation are scalar multiples `cI`, `kI`, `dI`. That ring has one pump phase with no pump,
/// schedule, saturation or loaded law, an exact solve, and an integer hop `h`. Its operator
/// `M = 2C + (h/Y)I + hD + (h²/2)K = mI` is scalar, so the coordinates decouple.
///
/// **The tick.** With the state `u = Uδ`, `w = Wδ`, the drive `a = Aδ` (`δ = 2^(−L)`, all integers),
/// `c = c_n/c_d`, `k = k_n/k_d`, `m = m_n/m_d` and `P = c_d k_d m_n`, the solve's image is
/// `(2cw + ha − hku)/m = δ (αW + βA − γU)/P` with `α = 2c_n k_d m_d`, `β = h c_d k_d m_d`,
/// `γ = h k_n c_d m_d`. The carried remainder is `r = δρ/P`, with `ρ` an integer. Per coordinate:
///
/// ```text
/// X  = αW + βA − γU + ρ
/// q  = ⌊(2X + P) / (2P)⌋                  the rate qδ, ties upward (Lattice::div_rem)
/// ρ′ = X − qP                             the remainder ρ′δ/P, in [−δ/2, δ/2)
/// U′ = U + hq,  W′ = 2q − W               on the lattice, with no remainder of their own
/// ```
///
/// **The balance closes identically.** With `port = h(a·ω − ω²/Y)`, `dissipation = hdω²` and
/// `chart = ω(mω − right)`, the identity `E′ − E = port − dissipation + chart` holds for every rate
/// `ω = qδ`: it is the algebra of `U′`, `W′` and `m`. The chart is `δ² m q (ρ − ρ′)/P`. Its bound
/// `|ω| · ‖M‖ · δ` (the exact solve's certificate is zero) holds because `|ρ − ρ′| < P`, which is the
/// remainders' interval. The tick checks that interval. The bit identity with
/// [`ResonatorOperands::step`] is the consumer equation of the tests.
#[derive(Clone, Debug)]
pub struct ScalarLatticeKernel {
    pub(crate) operands: ResonatorOperands,
    lattice: Lattice,
    pub(crate) binding: std::sync::Arc<KernelBinding>,
    hop: i128,
    alpha: BigInt,
    beta: BigInt,
    gamma: BigInt,
    denominator: BigInt,
}

/// What identifies a scalar lattice kernel's law: its capacity, stiffness and dissipation scalars, its
/// admittance, hop and lattice. Two kernels with equal bindings have the same tick and the same receipt; a
/// shared remainder denominator `P` alone does not (it is a representation, not provenance).
#[derive(Clone, Debug, PartialEq, Eq)]
struct KernelBinding {
    capacity: Rat,
    stiffness: Rat,
    dissipation: Rat,
    admittance: Rat,
    hop: Rat,
    exponent: u32,
}

/// [definition] **A scalar lattice kernel's carried state**: each coordinate's displacement `U` and
/// velocity `W` on the lattice, the remainder numerator `ρ` over `P·2^L` of the carried midpoint rate,
/// and the tick count. It is opaque and bound to its kernel's law (`KernelBinding`): a tick refuses a
/// state opened by a kernel of another law.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KernelState {
    pub(crate) tick: usize,
    pub(crate) displacement: Vec<i128>,
    pub(crate) velocity: Vec<i128>,
    pub(crate) remainder: Vec<BigInt>,
    binding: std::sync::Arc<KernelBinding>,
}

impl KernelState {
    /// The ticks taken.
    pub fn tick(&self) -> usize {
        self.tick
    }

    /// Each coordinate's displacement `U` on the lattice.
    pub fn displacement(&self) -> &[i128] {
        &self.displacement
    }

    /// Each coordinate's velocity `W` on the lattice.
    pub fn velocity(&self) -> &[i128] {
        &self.velocity
    }
}

impl ScalarLatticeKernel {
    /// The kernel of `operands` on `lattice`, refused unless the ring is the admitted class (above).
    pub fn of(operands: &ResonatorOperands, lattice: Lattice) -> Result<Self, HnnError> {
        let refuse = |what| HnnError::Resonator { ring: operands.ring, what };
        if operands.phases.len() != 1
            || operands.schedule.is_some()
            || operands.material.pump().is_some()
            || operands.material.saturation().is_some()
            || operands.phases[0].loaded_law.is_some()
            || !matches!(operands.phases[0].solve, PhaseSolve::Exact(_))
        {
            return Err(refuse("the integer lattice kernel admits one unpumped, unscheduled, linear phase with an exact solve"));
        }
        let (capacity, _, dissipation) = operands.material.forms();
        let stiffness = &operands.phases[0].stiffness;
        let scalar = |matrix: &ExactRatMatrix| -> Option<Rat> {
            let n = matrix.rows();
            let diagonal = matrix.get(0, 0).ok()?.clone();
            for i in 0..n {
                for j in 0..n {
                    let entry = matrix.get(i, j).ok()?;
                    if (i == j && *entry != diagonal) || (i != j && !entry.is_zero()) {
                        return None;
                    }
                }
            }
            Some(diagonal)
        };
        let (c, k, d) = match (scalar(capacity), scalar(stiffness), scalar(dissipation)) {
            (Some(c), Some(k), Some(d)) => (c, k, d),
            _ => return Err(refuse("the integer lattice kernel admits scalar capacity, stiffness and dissipation")),
        };
        let h = &operands.step;
        if !h.is_integer() || !h.is_positive() {
            return Err(refuse("the integer lattice kernel admits a positive integer hop"));
        }
        let hop = h.to_integer().to_i128().ok_or(refuse("the hop fits the kernel's integers"))?;
        let m = integer(2) * &c + h / &operands.admittance + h * &d + h * h * &k / integer(2);
        if !m.is_positive() {
            return Err(refuse("the operator's scalar is positive"));
        }
        let (cn, cd) = (c.numer().clone(), c.denom().clone());
        let (kn, kd) = (k.numer().clone(), k.denom().clone());
        let (mn, md) = (m.numer().clone(), m.denom().clone());
        let hb = BigInt::from(hop);
        let binding = std::sync::Arc::new(KernelBinding {
            capacity: c.clone(),
            stiffness: k.clone(),
            dissipation: d.clone(),
            admittance: operands.admittance.clone(),
            hop: h.clone(),
            exponent: lattice.exponent(),
        });
        Ok(Self {
            operands: operands.clone(),
            lattice,
            binding,
            hop,
            alpha: BigInt::from(2) * &cn * &kd * &md,
            beta: &hb * &cd * &kd * &md,
            gamma: &hb * &kn * &cd * &md,
            denominator: &cd * &kd * &mn,
        })
    }

    /// The lattice it carries.
    pub fn lattice(&self) -> Lattice {
        self.lattice
    }

    /// The remainder denominator `P` (the remainder is `ρδ/P`).
    pub fn denominator(&self) -> &BigInt {
        &self.denominator
    }

    /// The drive coefficient `β` of `X = αW + βA − γU + ρ`.
    pub fn drive_coefficient(&self) -> &BigInt {
        &self.beta
    }

    /// The ring's coordinates.
    pub fn width(&self) -> usize {
        self.operands.width()
    }

    /// The state at rest.
    pub fn at_rest(&self) -> KernelState {
        let n = self.width();
        KernelState {
            tick: 0,
            displacement: vec![0; n],
            velocity: vec![0; n],
            remainder: vec![BigInt::zero(); n],
            binding: self.binding.clone(),
        }
    }

    /// A value on the lattice as its integer, or `None` off the lattice or past `i128`.
    pub fn on_lattice(&self, value: &Rat) -> Option<i128> {
        let scaled = value * Rat::from_integer(BigInt::one() << self.lattice.exponent() as usize);
        if !scaled.is_integer() {
            return None;
        }
        scaled.to_integer().to_i128()
    }

    /// Whether `ρ` lies in `[−P/2, P/2)`: the remainder's interval, `2ρ ∈ [−P, P)`.
    fn admits(&self, rho: &BigInt) -> bool {
        let twice: BigInt = rho << 1usize;
        twice >= -&self.denominator && twice < self.denominator
    }

    /// Whether `state` is this kernel's: of its width and opened under its law. Every read of a state
    /// (a tick, a step, its rational form) admits it here first.
    fn admit(&self, state: &KernelState) -> Result<(), HnnError> {
        let n = self.width();
        if state.displacement.len() != n || state.velocity.len() != n || state.remainder.len() != n {
            return Err(HnnError::Shape { what: "a kernel state (the ring's width)", expected: n, found: state.displacement.len() });
        }
        if !std::sync::Arc::ptr_eq(&state.binding, &self.binding) && *state.binding != *self.binding {
            return Err(HnnError::Resonator { ring: self.operands.ring, what: "a kernel state is read only by a kernel of its own law" });
        }
        Ok(())
    }

    /// The tick's staged result: the carried rates `q` and the next state, or a typed refusal.
    fn staged(&self, state: &KernelState, drive: &[i128]) -> Result<(Vec<i128>, KernelState), HnnError> {
        let n = self.width();
        let ring = self.operands.ring;
        self.admit(state)?;
        if drive.len() != n {
            return Err(HnnError::Shape { what: "a kernel tick's drive (the ring's width)", expected: n, found: drive.len() });
        }
        if !state.remainder.iter().all(|rho| self.admits(rho)) {
            return Err(HnnError::Resonator { ring, what: "the kernel's carried remainder lies in [−P/2, P/2)" });
        }
        let overflow = || HnnError::Resonator { ring, what: "the kernel's lattice integers and clock fit their carriers" };
        let tick = state.tick.checked_add(1).ok_or_else(overflow)?;
        let two_p: BigInt = &self.denominator << 1usize;
        let mut rates = Vec::with_capacity(n);
        let mut next = KernelState {
            tick,
            displacement: Vec::with_capacity(n),
            velocity: Vec::with_capacity(n),
            remainder: Vec::with_capacity(n),
            binding: self.binding.clone(),
        };
        for i in 0..n {
            let (u, w, a) = (state.displacement[i], state.velocity[i], drive[i]);
            let x: BigInt = &self.alpha * w + &self.beta * a - &self.gamma * u + &state.remainder[i];
            let top: BigInt = (&x << 1usize) + &self.denominator;
            let mut q = &top / &two_p;
            if (&top % &two_p).is_negative() {
                q -= 1;
            }
            let rho = &x - &q * &self.denominator;
            if !self.admits(&rho) {
                return Err(HnnError::Resonator { ring, what: "the kernel's remainder lies in [−P/2, P/2)" });
            }
            let q = q.to_i128().ok_or_else(overflow)?;
            next.displacement.push(self.hop.checked_mul(q).and_then(|hq| u.checked_add(hq)).ok_or_else(overflow)?);
            next.velocity.push(q.checked_mul(2).and_then(|two_q| two_q.checked_sub(w)).ok_or_else(overflow)?);
            next.remainder.push(rho);
            rates.push(q);
        }
        Ok((rates, next))
    }

    /// **One tick** with the drive `A` (lattice integers, one per coordinate). Returns each coordinate's
    /// carried rate `q`. Atomic: refused, with the state unchanged, at a drive or state of the wrong
    /// width, a state of another kernel, a carried remainder outside `[−P/2, P/2)`, or a value past its
    /// carrier.
    pub fn tick(&self, state: &mut KernelState, drive: &[i128]) -> Result<Vec<i128>, HnnError> {
        let (rates, next) = self.staged(state, drive)?;
        *state = next;
        Ok(rates)
    }

    /// **One tick read as the reference step**: the whole [`ResonatorStep`] that
    /// [`ResonatorOperands::step`] returns on the lattice, from the kernel's integers. Every balance term is
    /// rebuilt from its law, so the tick's identity with the reference covers each field. Atomic, as
    /// [`ScalarLatticeKernel::tick`].
    pub fn step(&self, state: &mut KernelState, drive: &[i128]) -> Result<ResonatorStep, HnnError> {
        let (rates, next) = self.staged(state, drive)?;
        let unit = self.lattice.unit();
        let on = |v: &[i128]| v.iter().map(|&x| Rat::from_integer(BigInt::from(x)) * &unit).collect::<Vec<_>>();
        let (u, w, a) = (on(&state.displacement), on(&state.velocity), on(drive));
        let (u_next, w_next, rate) = (on(&next.displacement), on(&next.velocity), on(&rates));
        let operands = &self.operands;
        let h = &operands.step;
        let (capacity, _, dissipation) = operands.material.forms();
        let phase = &operands.phases[0];
        let right = sub(&add(&scale(&integer(2), &capacity.apply(&w)?), &scale(h, &a)), &scale(h, &phase.stiffness.apply(&u)?));
        let output = sub(&a, &scale(&(integer(2) / &operands.admittance), &rate));
        let before = operands.energy_at(0, &u, &w)?;
        let after = operands.energy_at(0, &u_next, &w_next)?;
        let port = h * &operands.admittance / integer(4) * (dot(&a, &a) - dot(&output, &output));
        let dissipation_work = h * dot(&rate, &dissipation.apply(&rate)?);
        let chart = dot(&rate, &sub(&phase.operator.apply(&rate)?, &right));
        let chart_bound = l1(&rate) * (operands.certificate(0) * sup(&right) + &phase.operator_norm * &unit);
        let stored = capacity.apply(&add(&w_next, &w_next))?;
        let stiffened = phase.stiffness.apply(&add(&u_next, &u_next))?;
        let split_bound = &unit * (l1(&stored) + l1(&stiffened)) / integer(2);
        let (_, remainders) = self.rational(&next)?;
        let step = ResonatorStep {
            drive: a,
            input: [u, w],
            right,
            output,
            phase: 0,
            before,
            after,
            pump: Rat::zero(),
            port,
            dissipation: dissipation_work,
            integration: Rat::zero(),
            chart,
            split: Rat::zero(),
            state: [u_next, w_next],
            rate,
            bound: &chart_bound + &split_bound,
            chart_bound,
            split_bound,
            remainders,
        };
        *state = next;
        Ok(step)
    }

    /// The rational state `[u, w]` and remainders of [`ResonatorOperands::step`] as the kernel's integers:
    /// `None` when a state entry is off the lattice or past `i128`, a remainder family has the wrong width,
    /// a rate remainder is not a multiple of `δ/P` in `[−δ/2, δ/2)`, or a state remainder is nonzero.
    pub fn integers(&self, state: [&[Rat]; 2], remainders: &ResonatorRemainders, tick: usize) -> Option<KernelState> {
        let n = self.width();
        if state[0].len() != n || state[1].len() != n {
            return None;
        }
        let zero = |v: &[Rat]| (v.is_empty() || v.len() == n) && v.iter().all(Zero::is_zero);
        if !zero(&remainders.state[0]) || !zero(&remainders.state[1]) {
            return None;
        }
        let displacement = state[0].iter().map(|x| self.on_lattice(x)).collect::<Option<Vec<_>>>()?;
        let velocity = state[1].iter().map(|x| self.on_lattice(x)).collect::<Option<Vec<_>>>()?;
        let scale = Rat::from_integer(&self.denominator << self.lattice.exponent() as usize);
        let remainder = match remainders.rate.len() {
            0 => vec![BigInt::zero(); n],
            len if len == n => remainders
                .rate
                .iter()
                .map(|r| {
                    let scaled = r * &scale;
                    (scaled.is_integer() && self.admits(&scaled.to_integer())).then(|| scaled.to_integer())
                })
                .collect::<Option<Vec<_>>>()?,
            _ => return None,
        };
        Some(KernelState { tick, displacement, velocity, remainder, binding: self.binding.clone() })
    }

    /// The carried state as the rational state `[u, w]` and remainders of [`ResonatorOperands::step`].
    /// Refused, typed, for a state of another width or law: its integers are read only on the lattice and
    /// denominator they were carried on.
    pub fn rational(&self, state: &KernelState) -> Result<([Vec<Rat>; 2], ResonatorRemainders), HnnError> {
        self.admit(state)?;
        let unit = self.lattice.unit();
        let on = |v: &[i128]| v.iter().map(|&x| Rat::from_integer(BigInt::from(x)) * &unit).collect::<Vec<_>>();
        let over = Rat::new(BigInt::one(), &self.denominator << self.lattice.exponent() as usize);
        let rate = state.remainder.iter().map(|r| Rat::from_integer(r.clone()) * &over).collect();
        let n = self.width();
        Ok((
            [on(&state.displacement), on(&state.velocity)],
            ResonatorRemainders { rate, state: [vec![Rat::zero(); n], vec![Rat::zero(); n]] },
        ))
    }
}

// -------------------------------------------------------------------------------------------
// the region moment: a ring's innovation over a receiving region, relative to its free evolution

/// [definition; agent-inferred, October 10; the
/// [LibriSpeech programme record](../../../../research/records/2026-10-10_LIBRISPEECH_IS_THE_PAIRED_ACOUSTIC_PROGRAMME_AND_ITS_INGESTION_CONTRACT.md)
/// §5, N1′; Codex's source review] **A ring's region moment, read relative to its free evolution.** On
/// the exact linear law a tick is `x′ = A x + B a` (`x = (u, w)`, both realified coordinates kept), with
/// `A` and `B` read from [`ResonatorOperands::step`] without a lattice. Over a receiving region of `R`
/// ticks the drive's contribution is the region's moment
///
/// ```text
/// m = Σ_j A^(R−1−j) B a_j = p(A) B        p(z) = Σ_j a_j z^(R−1−j), the region's sample polynomial
/// ```
///
/// On the lattice kernel each tick also carries the remainder's change, `x_(j+1) = A x_j + B a_j +
/// Σ_i V_i (r_(j,i) − r_(j+1,i))`, `V_i = h e_(u_i) + 2 e_(w_i)`. So `x_end − A^R x_start = m + e_R` with
/// the tape-free residual `e_0 = 0`, `e_(j+1) = A e_j + Σ_i V_i (r_(j,i) − r_(j+1,i))`. The corrected moment is
/// the exact drive moment. `A` is the free evolution of the open port (it radiates through `Y`), not a
/// pure rotation, so subtracting `A^R x_start` removes the whole free term.
///
/// It is a receiving face, not an encoding: its fibre is `{a on the PCM lattice : K_R a = m}`, joined over
/// every ring on the same source `a`, and nothing here reconstructs the source.
#[derive(Clone, Debug)]
pub struct RegionReceiver {
    kernel: ScalarLatticeKernel,
    coordinate: usize,
    free: ExactRatMatrix,
    drive: Vec<Rat>,
    residual: Vec<Vec<Rat>>,
    capacity: Rat,
    stiffness: Rat,
    powers: std::collections::BTreeMap<usize, IntegralColumns>,
    columns: std::collections::BTreeMap<usize, IntegralColumns>,
    residual_columns: std::collections::BTreeMap<usize, Vec<IntegralColumns>>,
    horner_stride: usize,
    read_regions: usize,
    costs: RegionCosts,
}

/// [definition] **A region receiver's measured costs** (the reviewer's acceptance (vi)), in nanoseconds of wall
/// time, accumulated over the regions read: the one-time formation of `K_R`'s and the residual's columns and of
/// `A^R`, and the per-region kernel stream with its residual, the dot, the Horner check and the free evolutions.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RegionCosts {
    pub columns: u128,
    pub residual_columns: u128,
    pub power: u128,
    pub stream: u128,
    pub dot: u128,
    pub horner: u128,
    pub evolution: u128,
    /// The opening and closing reads and the raw and corrected moments' assembly.
    pub assembly: u128,
    /// The relative transports' rational forms and classes.
    pub relative: u128,
}

/// A region's resident columns in their integral chart: integer numerators over one common denominator, so
/// that a region's dot accumulates in integers and divides once per entry.
#[derive(Clone, Debug)]
struct IntegralColumns {
    denominator: BigInt,
    numerators: Vec<Vec<BigInt>>,
}

impl IntegralColumns {
    /// `M x` for the matrix held row by row: the integer rows against `x`'s integral chart, one division per entry.
    fn apply(&self, x: &[Rat]) -> Vec<Rat> {
        let denominator = crate::ratio::linear::vector::common_denominator(x.iter());
        let scale = Rat::from_integer(denominator.clone());
        let numerators: Vec<BigInt> = x.iter().map(|v| (v * &scale).to_integer()).collect();
        let over = &self.denominator * &denominator;
        self.numerators
            .iter()
            .map(|row| {
                let sum = row.iter().zip(&numerators).fold(BigInt::zero(), |acc, (a, b)| acc + a * b);
                Rat::new(sum, over.clone())
            })
            .collect()
    }

    fn of(columns: &[Vec<Rat>]) -> Self {
        let denominator = crate::ratio::linear::vector::common_denominator(columns.iter().flatten());
        let numerators = columns
            .iter()
            .map(|column| column.iter().map(|x| (x * Rat::from_integer(denominator.clone())).to_integer()).collect())
            .collect();
        Self { denominator, numerators }
    }
}

/// [definition] **One receiving region's reading**: its native origin tick and extent, the corrected
/// moment `m`, the lattice residual `e_R`, and the raw `x_end − A^R x_start = m + e_R` it was checked on.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RegionReading {
    pub origin: usize,
    pub extent: usize,
    pub moment: Vec<Rat>,
    pub residual: Vec<Rat>,
    pub raw: Vec<Rat>,
    /// The producing ring's law and driven coordinate: a reading is compared only with readings of its own
    /// producer. Its public payload fields can still be edited after a reading is cloned, and equal law and
    /// coordinate do not identify one continuing source passage, so readings are diagnostic receipts, not native
    /// authority.
    binding: std::sync::Arc<KernelBinding>,
    coordinate: usize,
}

/// [definition; Codex's derivation] **The relative transport of two region moments** in the storage metric
/// `G = diag(k, c)` on the driven coordinate's plane `(u, w)`. The pair `(p, n)` is carried undivided,
/// with `Q = pᵀGp`, `H = pᵀGn`, `Z = det(p, n)` and `N = nᵀGn`. Where `Q, N > 0` the unique
/// orientation-preserving `G`-similarity carrying `p` to `n` is `T = (1/Q)[[H, −cZ], [kZ, H]]`, with `T p = n`,
/// `det T = N/Q` and `TᵀGT = (N/Q) G`. The boost squared is the typed ratio `N/Q`, read as its exact dyadic
/// exponent. The turn's quadrant comes from the signs of `(H, Z)` and its octant from `H²` against `kcZ²`. The
/// frame is `(u, w)`, whose orientation is opposite to the section reader's `(w, u)`. Two region endpoints fix
/// the turn modulo a whole turn only: no winding is read. The kind is the
/// [`crate::geometry::motion::MoveKind`] law read in `G`: rest, start and stop where a moment is zero, with
/// no chosen ratio.
///
/// **A decoder's obligation** (Codex's review): the comparison is `m_next = T A^(R_next) m_previous`, not
/// `T m_previous`. A decoder needs the declared material and coordinate, each native extent, an absolute anchor
/// for each nonzero connected span, the rest, start and stop cases with the branch and grain fibres, and the
/// all-rings-on-one-source fibre `{a in the PCM domain : K_(b,R) a = m_b for every ring b}`. A start cannot be
/// decoded from `T` alone. These readings are receiving diagnostics, not encoding authority.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RelativeTransport {
    pub kind: crate::geometry::motion::MoveKind,
    pub q: Rat,
    pub h: Rat,
    pub z: Rat,
    pub n: Rat,
    /// The turn's quadrant `0..4` counterclockwise in `(u, w)` from the signs of `(H, Z)`, half-open toward
    /// the positive turn: `None` where a moment is zero.
    pub quadrant: Option<u8>,
    /// Whether the turn lies nearer its quadrant's `H` axis than its `Z` axis (`H² > kcZ²`); `None` where a
    /// moment is zero or on the diagonal.
    pub nearer_axis: Option<bool>,
    /// The exact dyadic exponent `e` with `2^e ≤ N/Q < 2^(e+1)`: `None` where a moment is zero.
    pub boost: Option<i64>,
}

impl RegionReceiver {
    /// The region receiver of `kernel`'s ring, driven on `coordinate`. `A` and `B` are read from the
    /// ring's exact step on basis states and a basis drive.
    pub fn of(kernel: &ScalarLatticeKernel, coordinate: usize) -> Result<Self, HnnError> {
        let operands = &kernel.operands;
        let n = operands.width();
        if !kernel.binding.capacity.is_positive() || !kernel.binding.stiffness.is_positive() {
            return Err(HnnError::Resonator {
                ring: operands.ring,
                what: "the relative transport's storage metric G = diag(k, c) is positive (k > 0, c > 0)",
            });
        }
        if coordinate >= n {
            return Err(HnnError::Shape { what: "the region receiver's driven coordinate", expected: n, found: coordinate });
        }
        let zero = vec![Rat::zero(); n];
        let rest = ResonatorRemainders::default();
        let image = |u: &[Rat], w: &[Rat], a: &[Rat]| -> Result<Vec<Rat>, HnnError> {
            let step = operands.step(0, a, [u, w], &rest, None)?;
            Ok([step.state[0].clone(), step.state[1].clone()].concat())
        };
        let mut columns = Vec::with_capacity(2 * n);
        for i in 0..2 * n {
            let mut basis = vec![Rat::zero(); 2 * n];
            basis[i] = Rat::one();
            columns.push(image(&basis[..n], &basis[n..], &zero)?);
        }
        let rows = (0..2 * n).map(|r| (0..2 * n).map(|c| columns[c][r].clone()).collect()).collect();
        let free = ExactRatMatrix::new(rows).map_err(|_| HnnError::Resonator { ring: operands.ring, what: "the free tick is a square matrix" })?;
        let mut unit = zero.clone();
        unit[coordinate] = Rat::one();
        let drive = image(&zero, &zero, &unit)?;
        let h = operands.step.clone();
        let residual = (0..n)
            .map(|i| {
                let mut v = vec![Rat::zero(); 2 * n];
                v[i] = h.clone();
                v[n + i] = integer(2);
                v
            })
            .collect();
        Ok(Self {
            kernel: kernel.clone(),
            coordinate,
            free,
            drive,
            residual,
            capacity: kernel.binding.capacity.clone(),
            stiffness: kernel.binding.stiffness.clone(),
            powers: std::collections::BTreeMap::new(),
            columns: std::collections::BTreeMap::new(),
            residual_columns: std::collections::BTreeMap::new(),
            horner_stride: 1,
            read_regions: 0,
            costs: RegionCosts::default(),
        })
    }

    /// The costs measured so far.
    pub fn costs(&self) -> RegionCosts {
        self.costs
    }

    /// The free tick `A`.
    pub fn free(&self) -> &ExactRatMatrix {
        &self.free
    }

    /// The drive column `B`.
    pub fn drive(&self) -> &[Rat] {
        &self.drive
    }

    /// `A^ticks` applied to `x`: the power is read once by its owner (`power_reduced`) and held row by row in its
    /// integral chart as the navigator's resident face.
    fn free_evolution(&mut self, ticks: usize, x: &[Rat]) -> Result<Vec<Rat>, HnnError> {
        if !self.powers.contains_key(&ticks) {
            let started = std::time::Instant::now();
            let power = self
                .free
                .power_reduced(ticks as u64)
                .map_err(|_| HnnError::Resonator { ring: self.kernel.operands.ring, what: "the free evolution's power" })?;
            self.powers.insert(ticks, IntegralColumns::of(&power.to_rows()));
            self.costs.power += started.elapsed().as_nanos();
        }
        let started = std::time::Instant::now();
        let image = self.powers[&ticks].apply(x);
        self.costs.evolution += started.elapsed().as_nanos();
        Ok(image)
    }

    /// `K_R`'s columns `A^(R−1−j) B`, `j = 0..R`, held as the navigator's resident face once read, in their
    /// integral chart.
    fn kernel_columns(&mut self, extent: usize) -> Result<IntegralColumns, HnnError> {
        if let Some(columns) = self.columns.get(&extent) {
            return Ok(columns.clone());
        }
        let started = std::time::Instant::now();
        let width = self.drive.len();
        let mut columns = vec![Vec::new(); extent];
        let mut column = self.drive.clone();
        for slot in columns.iter_mut().rev() {
            *slot = column.clone();
            column = self.free.apply(&column).map_err(|_| HnnError::Shape { what: "the free tick's column", expected: width, found: column.len() })?;
        }
        let integral = IntegralColumns::of(&columns);
        self.columns.insert(extent, integral.clone());
        self.costs.columns += started.elapsed().as_nanos();
        Ok(integral)
    }

    /// Declare the Horner identity `p(A) B = K_R a` to be checked on every `stride`-th region read (the first
    /// region always), the other two consumer equations on every region. A stride of `0` is refused.
    pub fn with_horner_stride(mut self, stride: usize) -> Result<Self, HnnError> {
        if stride == 0 {
            return Err(HnnError::Unadmitted { reason: "a Horner stride of at least one region" });
        }
        self.horner_stride = stride;
        Ok(self)
    }

    /// The residual's columns `A^(R−1−j) V_i`, `j = 0..R`, per coordinate `i`, held once read in their integral
    /// chart.
    fn residual_kernel(&mut self, extent: usize) -> Result<Vec<IntegralColumns>, HnnError> {
        if let Some(columns) = self.residual_columns.get(&extent) {
            return Ok(columns.clone());
        }
        let started = std::time::Instant::now();
        let width = self.drive.len();
        let mut all = Vec::with_capacity(self.residual.len());
        for v in &self.residual {
            let mut columns = vec![Vec::new(); extent];
            let mut column = v.clone();
            for slot in columns.iter_mut().rev() {
                *slot = column.clone();
                column = self.free.apply(&column).map_err(|_| HnnError::Shape { what: "the residual's column", expected: width, found: column.len() })?;
            }
            all.push(IntegralColumns::of(&columns));
        }
        self.residual_columns.insert(extent, all.clone());
        self.costs.residual_columns += started.elapsed().as_nanos();
        Ok(all)
    }

    /// **`K_R a`**: the moment as the dot of the region's amplitudes with `A^(R−1−j) B`.
    pub fn moment(&self, amplitudes: &[Rat]) -> Result<Vec<Rat>, HnnError> {
        let width = self.drive.len();
        let mut column = self.drive.clone();
        let mut moment = vec![Rat::zero(); width];
        for a in amplitudes.iter().rev() {
            for (m, c) in moment.iter_mut().zip(&column) {
                *m += a * c;
            }
            column = self.free.apply(&column).map_err(|_| HnnError::Shape { what: "the free tick's column", expected: width, found: column.len() })?;
        }
        Ok(moment)
    }

    /// **`p(A) B` by Horner**: the region's sample polynomial evaluated at the free tick.
    pub fn horner(&self, amplitudes: &[Rat]) -> Result<Vec<Rat>, HnnError> {
        let width = self.drive.len();
        let mut acc = vec![Rat::zero(); width];
        for a in amplitudes {
            acc = self.free.apply(&acc).map_err(|_| HnnError::Shape { what: "the free tick's accumulator", expected: width, found: acc.len() })?;
            for (x, b) in acc.iter_mut().zip(&self.drive) {
                *x += a * b;
            }
        }
        Ok(acc)
    }

    /// **One receiving region read on the kernel**: the kernel takes the region's drive (lattice integers on
    /// the driven coordinate) from `state`, the residual `e_R` is carried tick by tick, and the corrected
    /// moment is checked three ways: `x_end − A^R x_start − e_R = K_R a = p(A) B`. Refused, typed, when any of
    /// them disagrees; the kernel state advances only when all hold.
    pub fn read(&mut self, state: &mut KernelState, drive: &[i128]) -> Result<RegionReading, HnnError> {
        let ring = self.kernel.operands.ring;
        let n = self.kernel.width();
        let extent = drive.len();
        let unit = self.kernel.lattice().unit();
        let flat = |x: &([Vec<Rat>; 2], ResonatorRemainders)| [x.0[0].clone(), x.0[1].clone()].concat();
        let opening = self.kernel.rational(state)?;
        let origin = state.tick();
        let mut staged = state.clone();
        // e_R = Σ_j A^(R−1−j) Σ_i V_i (r_(j,i) − r_(j+1,i)), streamed tick by tick on the resident columns: the
        // remainder changes are the kernel's integers ρ_j − ρ_(j+1) over P·2^L, read from the carried state alone.
        let residual_columns = self.residual_kernel(extent)?;
        let scale = self.kernel.denominator() << self.kernel.lattice().exponent() as usize;
        let stream_started = std::time::Instant::now();
        let mut sums: Vec<Vec<BigInt>> = vec![vec![BigInt::zero(); 2 * n]; n];
        for (j, &a) in drive.iter().enumerate() {
            let mut tick = vec![0i128; n];
            tick[self.coordinate] = a;
            let before: Vec<BigInt> = staged.remainder.clone();
            self.kernel.tick(&mut staged, &tick)?;
            for i in 0..n {
                let change = &before[i] - &staged.remainder[i];
                if !change.is_zero() {
                    for (sum, x) in sums[i].iter_mut().zip(&residual_columns[i].numerators[j]) {
                        *sum += &change * x;
                    }
                }
            }
        }
        self.costs.stream += stream_started.elapsed().as_nanos();
        let mut residual = vec![Rat::zero(); 2 * n];
        for (i, sum) in sums.iter().enumerate() {
            let denominator = &residual_columns[i].denominator * &scale;
            for (e, x) in residual.iter_mut().zip(sum) {
                *e += Rat::new(x.clone(), denominator.clone());
            }
        }
        let closing = self.kernel.rational(&staged)?;
        let carried = self.free_evolution(extent, &flat(&opening))?;
        let assembly_started = std::time::Instant::now();
        let raw: Vec<Rat> = flat(&closing).iter().zip(&carried).map(|(x, y)| x - y).collect();
        let moment: Vec<Rat> = raw.iter().zip(&residual).map(|(x, e)| x - e).collect();
        self.costs.assembly += assembly_started.elapsed().as_nanos();
        let amplitudes: Vec<Rat> = drive.iter().map(|&a| Rat::from_integer(BigInt::from(a)) * &unit).collect();
        let columns = self.kernel_columns(extent)?;
        let dot_started = std::time::Instant::now();
        let mut sum = vec![BigInt::zero(); 2 * n];
        for (&a, column) in drive.iter().zip(&columns.numerators) {
            if a != 0 {
                for (m, c) in sum.iter_mut().zip(column) {
                    *m += c * a;
                }
            }
        }
        let over = &columns.denominator << self.kernel.lattice().exponent() as usize;
        let dotted: Vec<Rat> = sum.into_iter().map(|x| Rat::new(x, over.clone())).collect();
        self.costs.dot += dot_started.elapsed().as_nanos();
        let horner = self.read_regions % self.horner_stride == 0;
        let horner_started = std::time::Instant::now();
        let horner_holds = !horner || self.horner(&amplitudes)? == moment;
        self.costs.horner += horner_started.elapsed().as_nanos();
        if dotted != moment || !horner_holds {
            return Err(HnnError::Resonator { ring, what: "a region's corrected moment is its drive moment K_R a = p(A) B" });
        }
        self.read_regions += 1;
        *state = staged;
        Ok(RegionReading { origin, extent, moment, residual, raw, binding: self.kernel.binding.clone(), coordinate: self.coordinate })
    }

    /// **The relative transport** of region `next` against the free evolution of region `previous`'s moment
    /// through `next`'s extent, on the driven coordinate's plane: `m_next = T A^(R_next) m_previous`. Refused,
    /// typed, unless both readings are this receiver's own (its law and coordinate), of the ring's width, and
    /// consecutive (`previous.origin + previous.extent = next.origin`).
    pub fn relative(&mut self, previous: &RegionReading, next: &RegionReading) -> Result<RelativeTransport, HnnError> {
        let ring = self.kernel.operands.ring;
        let n = self.kernel.width();
        for reading in [previous, next] {
            let own = std::sync::Arc::ptr_eq(&reading.binding, &self.kernel.binding) || *reading.binding == *self.kernel.binding;
            if !own || reading.coordinate != self.coordinate {
                return Err(HnnError::Resonator { ring, what: "a region reading is compared only by its own producer's receiver" });
            }
            if reading.moment.len() != 2 * n {
                return Err(HnnError::Shape { what: "a region reading's moment (twice the ring's width)", expected: 2 * n, found: reading.moment.len() });
            }
        }
        if previous.origin.checked_add(previous.extent) != Some(next.origin) {
            return Err(HnnError::Resonator { ring, what: "relative transports compare consecutive regions" });
        }
        let carried = self.free_evolution(next.extent, &previous.moment)?;
        let (i, j) = (self.coordinate, n + self.coordinate);
        let started = std::time::Instant::now();
        let transport = relative_transport(
            [&carried[i], &carried[j]],
            [&next.moment[i], &next.moment[j]],
            &self.stiffness,
            &self.capacity,
        )?;
        self.costs.relative += started.elapsed().as_nanos();
        Ok(transport)
    }
}

/// [definition] **The relative transport of `p` to `n` in `G = diag(k, c)`** ([`RelativeTransport`]). Read in
/// integers: `p`, `n`, `k` and `c` in their integral charts, the four forms as integers over positive
/// denominators, the classes from integer signs and comparisons, and only the four stored forms normalized.
/// Refused, typed, unless `G` is positive (`k > 0`, `c > 0`): on a degenerate metric a nonzero moment can have
/// zero quadrance, and the zero cases would misread it.
pub fn relative_transport(p: [&Rat; 2], n: [&Rat; 2], k: &Rat, c: &Rat) -> Result<RelativeTransport, HnnError> {
    use crate::geometry::motion::MoveKind;
    if !k.is_positive() || !c.is_positive() {
        return Err(HnnError::Unadmitted { reason: "the relative transport's storage metric G = diag(k, c) is positive" });
    }
    let chart = |v: [&Rat; 2]| -> (BigInt, [BigInt; 2]) {
        let d = crate::ratio::linear::vector::common_denominator(v.iter().copied());
        let scale = Rat::from_integer(d.clone());
        (d, [(v[0] * &scale).to_integer(), (v[1] * &scale).to_integer()])
    };
    let (dp, pi) = chart(p);
    let (dn, ni) = chart(n);
    let (kn, kd) = (k.numer().clone(), k.denom().clone());
    let (cn, cd) = (c.numer().clone(), c.denom().clone());
    let (kw, cw) = (&kn * &cd, &cn * &kd); // k and c over the common kd·cd
    let qi = &kw * &pi[0] * &pi[0] + &cw * &pi[1] * &pi[1];
    let hi = &kw * &pi[0] * &ni[0] + &cw * &pi[1] * &ni[1];
    let zi = &pi[0] * &ni[1] - &pi[1] * &ni[0];
    let big_ni = &kw * &ni[0] * &ni[0] + &cw * &ni[1] * &ni[1];
    let kc = &kd * &cd;
    let q = Rat::new(qi.clone(), &kc * &dp * &dp);
    let h = Rat::new(hi.clone(), &kc * &dp * &dn);
    let z = Rat::new(zi.clone(), &dp * &dn);
    let big_n = Rat::new(big_ni.clone(), &kc * &dn * &dn);
    let (p_zero, n_zero) = (qi.is_zero(), big_ni.is_zero());
    let kind = match (p_zero, n_zero) {
        (true, true) => MoveKind::Rest,
        (true, false) => MoveKind::Start,
        (false, true) => MoveKind::Stop,
        _ if p[0] == n[0] && p[1] == n[1] => MoveKind::FreeFall,
        _ if q == big_n => MoveKind::Turn,
        _ if zi.is_zero() && hi.is_positive() => MoveKind::Boost,
        _ => MoveKind::TurnAndBoost,
    };
    let (quadrant, nearer_axis, boost) = if p_zero || n_zero {
        (None, None, None)
    } else {
        // Half-open quadrants of the turn, cos ∝ H and sin ∝ Z (positive denominators): [0, π/2), [π/2, π),
        // [π, 3π/2), [3π/2, 2π).
        let quadrant = if hi.is_positive() && !zi.is_negative() {
            0
        } else if !hi.is_positive() && zi.is_positive() {
            1
        } else if hi.is_negative() && !zi.is_positive() {
            2
        } else {
            3
        };
        // H² against kcZ², both scaled by (kd·cd·dp·dn)²: Hi² against kn·cn·kd·cd·Zi².
        let axis = &hi * &hi;
        let cross = &kn * &cn * &kc * &zi * &zi;
        let nearer = if axis == cross { None } else { Some(axis > cross) };
        // N/Q = Ni·dp² / (Qi·dn²): its exact dyadic exponent from the bit lengths.
        let (a, b) = (&big_ni * &dp * &dp, &qi * &dn * &dn);
        let e0 = a.bits() as i64 - b.bits() as i64;
        let below = if e0 >= 0 { a < (&b << e0 as usize) } else { (&a << (-e0) as usize) < b };
        (Some(quadrant), nearer, Some(if below { e0 - 1 } else { e0 }))
    };
    Ok(RelativeTransport { kind, q, h, z, n: big_n, quadrant, nearer_axis, boost })
}

/// **The similarity `T = (1/Q)[[H, −cZ], [kZ, H]]`** of a relative transport, `None` where a moment is zero.
pub fn similarity(transport: &RelativeTransport, k: &Rat, c: &Rat) -> Option<[[Rat; 2]; 2]> {
    if transport.q.is_zero() || transport.n.is_zero() {
        return None;
    }
    let q = &transport.q;
    Some([[&transport.h / q, -(c * &transport.z) / q], [k * &transport.z / q, &transport.h / q]])
}

// -------------------------------------------------------------------------------------------
// the reference change at a junction port

/// [definition] **A junction port's reference change** (Lean `two_port_reference_balance`): the
/// reflection `Γ` and the power transmission fraction `T` of a wave arriving at the port. The
/// tests' reading of the executed Swing against it (no running consumer since batch H, September
/// 30: `propagation::Operands::port_scatterings` is the tests').
#[cfg(test)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct PortScattering {
    pub reflection: Rat,
    pub transmission: Rat,
}

#[cfg(test)]
impl PortScattering {
    /// `Γ² + T = 1`.
    pub(crate) fn balances(&self) -> bool {
        &self.reflection * &self.reflection + &self.transmission == Rat::one()
    }
}

/// **The reference change at port `port` of a junction** (module header): port 0 is the ring's
/// storage port (admittance `Y`), port `1 + i` the `i`-th incident contact (conductance `G_i`). The
/// rest of the junction is one reference `G_rest = W − G_p`.
#[cfg(test)]
pub(crate) fn port_scattering(
    admittance: &Rat,
    conductances: &[&Rat],
    port: usize,
) -> Result<PortScattering, HnnError> {
    let total = conductances
        .iter()
        .fold(admittance.clone(), |sum, g| sum + *g);
    let own = if port == 0 {
        admittance.clone()
    } else {
        conductances
            .get(port - 1)
            .map(|g| (*g).clone())
            .ok_or(HnnError::Shape {
                what: "a junction port (the storage port, then each contact)",
                expected: conductances.len() + 1,
                found: port,
            })?
    };
    let rest = &total - &own;
    if !own.is_positive() || !rest.is_positive() {
        return Err(HnnError::NonpositiveDeclaration);
    }
    let sum = &own + &rest;
    Ok(PortScattering {
        reflection: (&own - &rest) / &sum,
        transmission: integer(4) * &own * &rest / (&sum * &sum),
    })
}
