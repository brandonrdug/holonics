//! **The constitution `Θ`: its one owner, per locus and factored, and its deposition.**
//!
//! [definition] `Θ` is the medium (design (a), "The one object"). [`Constitution`] is its one owner:
//! every learned map, the standings `q` included, a commit counter and the bit budget `B_Θ`.
//! The certified deposition below and [`response`]'s declared local material response share the
//! native numerical writer. The latter bounds its requested metric displacement and reads actual
//! held material work; it issues no score or joint-step certificate. Its fields are private;
//! successor formation and the collapse at an aeon boundary are its mutators (guard 4). It holds
//! the current parameters and their normal statistics, and no list of deposits, updates, gradients
//! or producers. The guarantee is structural, the struct's own private fields; the doctest shows
//! only that no field named `deposits` exists (`E0609`, no such field), and the runtime guard
//! (`tests/guards.rs`, guard 4) reads the loci and statistics after deposits:
//!
//! ```compile_fail,E0609
//! use holonics::hnn::Constitution;
//! // No journal by that name: a constitution has no `deposits` field (guard 4).
//! fn replay(theta: &Constitution) -> usize {
//!     theta.deposits.len()
//! }
//! ```
//!
//! [definition] **Loci** ([`Locus`]). Per ring `g`: its element (the passive factor `f_g` with
//! `W_s,g = −f_g f_gᵀ`, the contrast port `W_c,g`, the skew slices `A_ρ = u_ρ v_ρᵀ − v_ρ u_ρᵀ`), its
//! standing `q_g`, on a source ring its source ports (`E_g` and the factored pair port `E_g^(δ)`),
//! on a receiving ring its receiving map `R` and the receiving parametron's landmark tree
//! (the landmark tree, `compression::landmark::context::Landmarks`), both at the receiving locus. Per contact `a`: its channel's
//! square factors (`C_a = c_a c_aᵀ`, `K_a = b_a b_aᵀ`, `D_a = F_a F_aᵀ`). The junction admittance `Y_g` and the
//! contact conductance `G_a` (`Y_a`, `β_a`, the screws) are declared on the field in campaign 1; the
//! collapse names them as loci, but they carry no learned value.
//!
//! [definition] **Deposition** (design (a), `deposit`; Lean `HNN/Normal`), the exact update `Δ` of
//! each locus at the predecessor's lattice-valued operands:
//!
//! ```text
//! ΔH_U = Σ_t w f_t f_tᵀ ,            ΔW_U = η_U Σ_t w g_t (H_U'⁻¹ f_t)ᵀ ,  H_U' the carried successor Gram    per linear locus (E_g, R, W_c)
//! Δh_x = Σ_t w |f_t|² ,              Δx = η_x G_x / h_x' ,                 h_x' the carried successor statistic  per factor family
//! n_s(t) += 1, β_s ← β_s k_s(t)/q    per reached comparison, on the path its address a opens (target t)       the landmark tree
//! ```
//!
//! [definition; agent-inferred, September 29] **The certified step** (the
//! [lessons record](../../../../research/records/2026-09-29_LESSONS_THE_FAILURES_THAT_REPEATED_AFTER_THEY_WERE_RECORDED.md),
//! lesson 6; `holon::deposition::CertifiedStep`; Lean `Holon/Deposition.{certified_step_descends,
//! gauss_newton_curvature, joint_cauchy_schwarz}`, `HNN/Normal.certified_normal_step`). The declared
//! step `γ_U = 1` is retired: it moved a locus by the whole covector reaching it, which sums every
//! station and every re-entry of the source times the readout's gain, and at `K = 4` it overshot
//! (the source port's entries 1, 6, 26, 316). A normal law prepares its **unit step**
//! `D = Σ_t w g_t (X̂ f_t)ᵀ` ([`NormalLaw::prepare`]), and the deposit reads, per linear locus:
//!
//! ```text
//! a = Σ_t w ⟨g_t, D f_t⟩            the unit step's first-order decrease, checked ≥ 0 (descent after pullback and chart)
//! b = Σ_t w |D f_t|²                its feature moves
//! C = s · κ² · b                    its own curvature along the ray, s = ½
//! c = max_t |w g_t|_∞               the lattice's covector scale
//! η = the largest 2^k with η C ≤ a and η c ≤ 1, then the joint moves   (holon::deposition::{CertifiedStep, JointReading})
//! ```
//!
//! `s = ½` bounds the station score's curvature in its realified logits: the magnitude part is a
//! base-two softmax, whose Hessian is `ln 2 (diag p − p pᵀ) ⪯ (ln 2 / 2) I ⪯ ½ I`, and the phase part
//! `½ q_t Δ²` in `Δ = φ^T − Im f_t / 2` has curvature `q_t / 4 ≤ ¼` (`hnn::ratio`). `κ²` is the
//! certified gain from the locus's output to the stacked station logits, read from the deposit's
//! [`Reach`] and the medium's energy law ([`Constitution::amplitude`]): the receiving map's certified
//! spectral bound `‖R‖₂²` ("The tightened certificate" below), the admittances `Y`, and the per-tick
//! amplitude growth `1 + ω` of the word, `ω` the contrast ports' certified bound
//! (`holon::deposition::active_growth`):
//!
//! ```text
//! R_g      κ² = 1                                                   each sample one station's logits
//! E_g      κ² = d · ‖R‖² · (Y_g/Y_R) · Σ_j (Σ_(n: T_n ≤ T_j) (1+ω)^(T_j − T_n))²      d phases, re-entries T_n, stations T_j
//! W_c,r    κ² = ‖R‖² · (Y_r/Y_R) · Σ_j Σ_(τ < T_j) (1+ω)^(2(T_j − τ − 1))               every tick the port acts at
//! ```
//!
//! A station's anchor is the junction's participation mean, so `|v_R|² ≤ (4/h)P/Y_R` for the power
//! `P` its change carries; an injection `δs` at ring `g` carries `(h/4)Y_g|δs|²`, an element output
//! the same at its ring; each passive tick keeps the power and a contrast port's tick multiplies it
//! by at most `(1 + ω)²`. The gains are read at the end of each ray (the triangle on the norms,
//! `‖R + ηD‖₂ ≤ ‖R‖₂ + η‖D‖₂`, `‖W + ηD‖₁ ≤ ‖W‖₁ + η‖D‖₁`), so a step that raises another locus's
//! gain is halved until every certificate holds at its own ray (the projection;
//! [`Constitution::deposited`]). The
//! gains read the medium passive but for the contrast ports, whose growth `(1 + ω)²` they carry,
//! and the resonators not certified passive, whose growth is their Floquet reach ("The pumped
//! medium's reach", below); a declared boost's signed stiffness stores indefinite energy, so no step
//! is certified through it ([`HnnError::ActiveContact`]).
//!
//! [definition; agent-inferred, September 29] **The pumped medium's reach** (the
//! [parametron's record](../../../../research/records/2026-09-29_THE_PARAMETRON_RE_DERIVED_THE_PUMP_READS_RELATIVE_PHASE_AND_THE_FLOQUET_CERTIFICATE_DECIDES_THE_LOCK.md)
//! §1.8, its consumer equation; the
//! [reach's record](../../../../research/records/2026-09-29_THE_CERTIFIED_STEP_READS_THE_FLOQUET_REACH_PINNED_BEFORE_ITS_RUNS.md);
//! Lean `HNN/Floquet.{floquet_span_reach, partial_period_le_pow}`, `Holon/Deposition` §10). A
//! resonator is **certified passive** when it is unpumped and its stiffness `K ⪰ 0` by exact
//! inertia (`C, D ⪰ 0` by declaration): its tick keeps or dissipates `diag(K, C)`. Any other (a pump,
//! or a signed stiffness) is read by its Floquet monodromy over its pump's period on the exact law
//! (`hnn::ring::Floquet`), decided at its resonator lattice's grain `2^(−g)`, and bounded
//! (`hnn::ring::FloquetBound::reach`): a span of `s` ticks from any pump phase carries the ring's
//! state energy by at most
//!
//! ```text
//! reach_r(s) = (γ_hi/γ_lo) · max_(0 ≤ o < T) ρ^(2m_o) (max_t σ_t²)^(s − T m_o),   m_o = ⌊(s − o)/T⌋
//! ```
//!
//! with `G ≻ 0`, `M_TᵀGM_T ⪯ ρ²G`, `T_tᵀGT_t ⪯ σ_t²G` and `γ_lo I ⪯ G ⪯ γ_hi I` each decided by
//! inertia. The metric is attained by any means ([`RingReach`]): the ladder of growths
//! `ρ₀(1 + 2^k)`, `|k| ≤ g`, above the decided `ρ₀`, each attained by the exact Stein solve and
//! certified, climbed from `k = 0` toward the least reach at the longest span; each span's reach is
//! the least of the certified bounds'. [measured, the reach's record] The decided growth's own
//! metric is ill-conditioned near a multiplier on or near its circle (on the chain's edge rings
//! `γ_hi/γ_lo` lies between `2^16` and `2^17`), and the ladder lowers the reach at the longest span
//! by many binary orders there. The medium's **span factor** is
//! `F(s) = ∏_r max_(s′ ≤ s) reach_r(s′)` over those rings (`holon::deposition::span_factors`,
//! Lean `pumped_span_factor`): a difference carried by several rings within a span of `s` ticks is
//! carried by each for at most `s`, and the running maximum does not fall. The consumer equation
//! enters every gain but the receiving map's (each sample one station's logits):
//!
//! ```text
//! E_g        κ² = d ‖R‖² (Y_g/Y_R) Σ_j (Σ_(n: T_n ≤ T_j) (1+ω)^(T_j − T_n))² F(T_j − min_n T_n)     (entry_span_gain)
//! W_c,r …    κ² = ‖R‖² (Y_r/Y_R) Σ_j Σ_(τ < T_j) (1+ω)^(2(T_j − τ − 1)) F(T_j − τ)                 (station_tick_gain)
//! ```
//!
//! and likewise every factor family's tick sum (the element's, the standing's, a channel's and an
//! unpumped resonator's): each span's energy gain is the medium's `(1 + ω)^(2(s − 1))` times the
//! rings' `F(s)` (`span_transport_compose`), and the gain over the stations and ticks is the sum of
//! the span gains (`station_tick_gain`, Cauchy–Schwarz over the ticks). With every resonator
//! certified passive there is no factor, and every gain is read exactly as before.
//! - **The ring's own gains are held.** A step of a reach-read ring's own gain families moves its
//!   monodromy along the ray, and one certificate read at the ray's start does not cover its
//!   interior; a pumped ring's stiffness is indefinite, so its storage growth has no certificate at
//!   the commit either. Those families are held (their statistic moves, their entries do not) and
//!   named ([`PumpedReading::held`]), always for a pumped ring, and for a signed stiffness unless
//!   the readout is zero along the whole joint ray (then every gain is zero, whatever the reach).
//! - **The refusal stays where no certificate exists.** A ring whose decided certificate is refused
//!   (the Stein solve singular at the decided growth, `ρ₀² = μ_iμ_j`) refuses the deposit
//!   ([`HnnError::UncertifiedGain`], with its reason). [measured, source-inspected] The exact
//!   placement leaves that only to a degenerate tie: every finite monodromy has a certificate at
//!   every growth above its spectral radius.
//! - [scope] The consumer equation reads the pumped ring's undriven reach (the executed tick with
//!   its port terminated, `hnn::ring`'s monodromy) as the transport of the difference its state
//!   carries within a span, composed with the medium's passive and contrast ticks. The loop through
//!   the field's return into the pumped ring within one span (the port's feedback, a supply-rate
//!   certificate `E_G(x′) ≤ σ²E_G(x) + supply(e, s′)` of the driven ring) is not certified here: its
//!   statement is owed in #62, with the reach along a ring's own gain ray (a tube of monodromies)
//!   and a modulated pump's passage-dependent schedule. [`DepositReading::pumped`] reports each ring's
//!   decision, bounds and reach, the span factor at the longest span and the families held.
//!
//! [agent-inferred, October 8; finite native contact scope] The exact source-bound
//! ContactCut consumer instead reads `word::finite_gain` on the complete loaded field,
//! including return ports, at the producing absolute clock. Its positive wave-chart
//! metric bounds every finite tick uniformly along the joint unsigned C/K/D factor
//! ray; fixed ring material needs no global Floquet stability hypothesis. The generic
//! and charted consumers above retain their conditional scope. This closes a finite
//! gain input to the existing Gauss--Newton proposal, not its owed full nonlinear
//! second derivatives. `DepositReading::loaded` records which consumer actually ran.
//!
//! [definition; agent-inferred, September 29] **The factor families' certified step** (the
//! [factor step's record](../../../../research/records/2026-09-29_THE_FACTOR_FAMILIES_CERTIFIED_STEP_PINNED_BEFORE_ITS_RUNS.md);
//! Lean `Holon/Deposition.{factor_unit_step_alignment, square_ray_move, square_ray_deriv_bound,
//! contracting_resolvent, transit_difference_power}`). The declared factor step `η_x = ½` is
//! retired: it moved the standing past the entry bound on text and grew a contact's storage by up to
//! `2²⁸` in one deposit. A factor family `x` steps by the same certificate as a linear locus, in the
//! same loop and the same joint certificate. Its metric is its carried statistic `h_x′ = h_x + e`
//! (`e`, the feature energy of what reached it), so its unit step is `D = G_x / h_x′`:
//!
//! ```text
//! a = ⟨G_x, D⟩ = |G_x|² / h_x′          checked ≥ 0 (factor_unit_step_alignment)
//! c = max_t |g_t|_∞                     the covector one return carries at the family's output (FactorStep::covector)
//! C = s · κ²_ℓ · b(η)                   its own curvature; b(η) the output's moves along the whole ray [0, η], read at its end
//! η = the largest 2^k with ηC ≤ a and ηc ≤ 1, halved with every other locus until each certificate and the joint one hold
//! ```
//!
//! Each family's output is its carriers applied to its feature, so its moves read the Schur test
//! `S(X) = ‖X‖₁‖X‖_∞ ≥ ‖X‖₂²` on the unit step and on the factor at the ray's end,
//! `S(X + ηD) ≤ (‖X‖₁ + η‖D‖₁)(‖X‖_∞ + η‖D‖_∞)` (the square's move along its ray,
//! `square_ray_deriv_bound`: `‖∂_t (x + tD)(x + tD)ᵀ‖ ≤ 2‖D‖(‖x‖ + η‖D‖)`):
//!
//! ```text
//! family          output per return                    b(η)                                                          κ²
//! f_g             −f fᵀ x̄_t                            4 S(D) S(f + ηD) e                                            the element's at g
//! (u_ρ, v_ρ)_g    Σ_ρ σ_ρ(u_ρv_ρᵀ − v_ρu_ρᵀ) x̄_t        8 (S(dU) S(V + η dV) + S(U + η dU) S(dV)) e                   the element's at g
//! q_g             Σ_ρ (M D)_ρ A_ρ,r x̄_t,r (lock chart)  4 |D|²_∞ Σ_r S(U_r) S(V_r) e_r over its chart's rings r        N_g · max_r the element's at r
//! c_a, b_a, F_a   2 c cᵀ(w − ω), h b bᵀ(u + ½hω), h F Fᵀ ω   (16, 4h², 4h²) · S(D) S(x + ηD) e                     the channel's at a
//! g_(r,i)         g_i² × base_i                         |D|² e ((|g_i| + η|D|) / |g_i|)²,  e from ∂(output)/∂g_i        the resonator's at r
//! (e, a, b)_(g,o) Σ_ρ e_ρ a_ρᵀ M_c b_ρ                   3 k e Σ_ρ (|De_ρ|² A_ρ B_ρ + E_ρ |Da_ρ|² B_ρ + E_ρ A_ρ |Db_ρ|²)   the source's at g
//! ```
//!
//! with `X_ρ = 2|x_ρ|² + 2η²|Dx_ρ|²` for `x ∈ {e, a, b}` (`|x + tDx|² ≤ X_ρ` on the ray), `k` the pair
//! port's rank, `N_g` the rings of the standing's lock chart whose term is nonzero (their moves add by
//! Cauchy–Schwarz), and `M` the contrast map, whose blocks are coordinate matchings, so
//! `|(M D)_r|_∞ ≤ |D|_∞`. A channel's and a loaded resonator's output is the right-hand side of their
//! solve `m ζ = r`, `m ⪰ 1` (so `|δζ| ≤ |δr|`, `contracting_resolvent`), whose difference state carries
//! at most `P |δζ|²` (`transit_difference_power`):
//!
//! ```text
//! channel a      κ² = ‖R‖² (4 / (h Y_R)) P_a Σ_j Σ_(τ < T_j) (1+ω)^(2(T_j − τ − 1)),   P_a = G_a/(2h) + ½ (G_a/h)² ‖C_a‖ + ⅛ G_a² ‖K_a‖
//! resonator r    the channel's with G = 2Y_r (one port of admittance Y_r)
//! ```
//!
//! `G_a ≤ Y_a` at every lift when `β_a ≥ 0` (`G_a = 2^(−β_a Q_a/2) Y_a`, `Q_a ≥ 0`); a channel family
//! through a contact with `β_a < 0` is refused ([`HnnError::UncertifiedConductance`]). The storage
//! norms are read at their families' rays. The element's gain is the contrast port's
//! (`(h/4)Y_r|δs|²` is its output's power, the element's solve `(I − ½K)⁻¹` a contraction), so the
//! standing's is read at each ring its lock chart moves. The standing's certificate holds in its
//! declared lock chart (Lean `HNN/Normal.standing_deposit`), where the element reads the contrast's
//! move as its classes' tangent; the element itself reads only the classes, so a class that crosses
//! its node jumps, which no curvature bounds: the standing's fold, below, holds the step in its
//! lobes and gives the crossing to the lock. No part of this reads a codec, an alphabet or a
//! terrain.
//!
//! [definition; agent-inferred, September 29] **The standing's fold: nodes, lobes, amplitudes and
//! the lock's half-turn** (the
//! [fold's record](../../../../research/records/2026-09-29_THE_STANDINGS_FOLD_PINNED_BEFORE_ITS_RUNS.md);
//! Lean `HNN/Normal` §6, "The standing's fold"). The tightened certificate's receipt located the
//! copy's regression here: the standings were founded at `q = 0`, on the fold, and the element
//! reads them only through their sheet classes, so the certified steps' crossings flipped slices'
//! signs, jumps no curvature bounds. The contrast `Δ = M q` of the lock chart ([`Field::contrast`])
//! is a standing pattern: `Δ_ρ = 0` is a **node**, the sign classes `σ_ρ = sign Δ_ρ` (`sign 0 = +1`)
//! are its **lobes**, `|Δ_ρ|` its **amplitude**, and adjacent lobes are in antiphase, so a crossing
//! is the half-turn `e^{iπ}` of the parametron's sheet.
//! - **The founding.** The standing is founded as a standing wave with declared lobes: on each
//!   connected component `C` of the chart's coordinates, `M_C q_C = k u_C 𝟙`, every slice at the
//!   component's first lattice unit in the `+1` lobe (`u_C` the coarsest standing unit among its
//!   rings, `k` the least positive integer with `k M_C⁻¹ 𝟙` integral). [agent-inferred] The `+1` lobe
//!   is the sheet the tie rule already read at `q = 0`, so the founding element `Σ_ρ A_ρ` is exactly
//!   the declared one; only the amplitude leaves the node (Lean `founding_off_node`). The prediction
//!   field's chain `0 — 1 — 2` is unimodular at every coordinate and founds at `(2, 3, 2)` units
//!   (`chain_founding`). A component whose chart is singular cannot place its declared lobes off the
//!   node: a single channel's two ends read `Δ` and `−Δ`, so its kernel fixes their sum
//!   (`channel_fixed_node`). It stays on its node, and its slices are the field's **fixed nodes**
//!   (`Constitution::fixed_nodes`, the tests' reading): no within-lobe move reaches them, and only the lock can turn
//!   them. Campaign 1's field has them (the channel between rings 2 and 3 past ring 1's width); the
//!   prediction field has none.
//! - **Within a lobe.** A standing's move is read on its carried lattice successor, exactly as the
//!   carry takes it, against the contrasts of every ring: its step stays in every lobe it reaches,
//!   with no slice carried onto its node from off it, the lattice form of `η |(M D)_ρ| < |Δ_ρ|`
//!   wherever the move points toward the node (Lean `lobe_of_step_bound`). Where the chart's
//!   certified step would leave a lobe, the families whose moves reach the crossed slices are halved
//!   together (the joint ray scaled) until none leaves; a family whose step falls below half its
//!   fine lattice's unit on its widest entry would move nothing and is dropped ([`LobeReading`]).
//!   Along such a move every class is kept (`lobe_ray_keeps_class`), so the element, and every score
//!   read through it, does not move (`lobe_move_is_null`): the standing's realized move and decrease
//!   are zero, it leaves the joint certificate, and the deposit descends by the other families'
//!   `½ Σ η a` (`lobe_deposit_descends`). Its own lock-chart certificate (`ηC ≤ a`, `ηc ≤ 1`) still
//!   rates its amplitude. [measured, the record's development reads] The joint certificate no longer
//!   counts the lock chart's decrease of a move the realized score never makes, so the other
//!   families' joint steps are those their own moves certify.
//! - **At a node: the lock's half-turn.** The crossings the chart's step offered are the lock's
//!   proposal ([`LockProposal`]): the standings at the chart's certified step, turning each proposed
//!   sheet by a half-turn. It is a separate move and a commit of its own ([`Constitution::locked`]),
//!   taken by the machine that holds the epoch's comparison only where the lock's exact comparison
//!   of the comparison's code at both sheets says the turned sheets are strictly better
//!   ([`crate::holon::deposition::strictly_better`]: the turned code's enclosure lies strictly below
//!   the held one's). It is the two-state lock's own decision, no threshold: with the sheets'
//!   weights `a = 2^(−ℓ_turned)`, `K = 2^(−ℓ_held)`, the lock's face `θ = a/(a + K)` exceeds `½`
//!   exactly when `K < a` (Lean `lock_face_decides`), and the strict comparison descends across the
//!   jump (`lock_flip_descends`). [agent-inferred] **The consumer equation for the parametron's
//!   lock** (`hnn::ring`, the parametron worker's target): the merged lock, reading the exchange
//!   polynomial `Π = 1 + a/K` and its face `θ = a/(a + K)` on the two sheets, turns the sheet exactly
//!   when `θ > ½`, `lock(a, K) = turn ⇔ a > K`, so `strictly_better(held, turned)` is its decision on
//!   exact code enclosures. A port that does not read the comparison twice takes the held step and
//!   no half-turn, which is lawful: nothing jumps uncertified. [historical] The linear readout took
//!   the lock through its comparison's code (`hnn::prediction::comparison_code`, read by the
//!   notebook's retired batch comparison), both retired (N2, batch H; at
//!   [`f5fd8f3b`](https://github.com/brandonrdug/holonics/blob/f5fd8f3b/crates/holonics/src/hnn/prediction.rs)).
//!
//! [definition; agent-inferred, September 29] **The tightened certificate** (the
//! [tightening's record](../../../../research/records/2026-09-29_THE_TIGHTENED_CERTIFICATE_PINNED_BEFORE_ITS_RUNS.md);
//! Lean `Holon/Deposition.{joint_move_triangle, joint_step_descends, gram_certificate_bound,
//! adjoint_gram_certificate_bound, entrywise_error_bound}`). The factor families' certified steps sat
//! below their lattice units on the prediction field (`2⁻²³` to `2⁻⁷`) because the curvature
//! multiplied loose upper bounds. Two of them are replaced by sharper proved ones; no limit moves
//! (`ηc ≤ 1` and each family's own `ηC ≤ a` stay):
//! - **The joint moves, not the count `B`.** The families' logit moves along the joint ray add, and
//!   the count `B` charged every family as if all stepped along the worst joint direction together
//!   (`joint_cauchy_schwarz`). The cross terms are bounded instead by Cauchy–Schwarz on the joint ray
//!   (`joint_move_triangle`): with `m_ℓ = √(κ²_ℓ b_ℓ)` at its dyadic ceiling
//!   (`holon::deposition::root_ceiling`), the joint curvature term is at most `s (Σ η_ℓ m_ℓ)²`, and
//!   the certificate is
//!   ```text
//!   η_ℓ C_ℓ ≤ a_ℓ,  η_ℓ c_ℓ ≤ 1  (each family, C_ℓ = s κ²_ℓ b_ℓ)      s (Σ_ℓ η_ℓ m_ℓ)² ≤ Σ_ℓ η_ℓ a_ℓ  (jointly)
//!   ```
//!   which descends by `½ Σ η_ℓ a_ℓ` through `certified_step_descends` (`joint_step_descends`: the
//!   joint term apportioned to the families by their decreases). A family whose move is small next
//!   to its decrease no longer pays for the others' moves: the count charged it `B` times its own.
//!   [agent-inferred] The steps start at each family's own certificate and, while the joint one
//!   fails, the family whose halving gains it most, `½ η (s m (2 Σ η m − ½ η m) − a)`, is halved (the
//!   first in the deposit's order at a tie); a gain is positive for some family whenever the joint
//!   certificate fails, so the halving ends.
//! - **The readout's spectral bound, not its Schur test.** `‖R‖₂²` is read by the Gram certificate
//!   (`holon::deposition::spectral_norm`): `R` on a dyadic face of 16 significant bits,
//!   `R = 2^e N + E_f` with `|E_f| ≤ 2^(e−1)` entrywise (`entrywise_error_bound`), the Gram of
//!   `N`'s smaller side over the integers, and a rational `μ` taken only where `μ I − G ⪰ 0` is
//!   decided by exact inertia (`gram_certificate_bound`, `adjoint_gram_certificate_bound`); then
//!   `‖R‖₂ ≤ 2^e(√μ + ½√(rows · columns))`. The receiving map's unit step is read the same way, and
//!   the readout at its ray's end is `(‖R‖₂ + η‖D‖₂)²`. The contrast ports' `ω` keeps its Schur
//!   test (on the prediction field `(1 + ω)²` stays within `(1 + 2⁻⁵)²`).
//!
//! The certificate reads no codec: the same `Constitution::deposited` runs on every field.
//! [measured, the record's development reads] On the text's choosing pairs the two together raise
//! the factor families' steps by about `2⁵` (the joint moves about `2³`, the spectral readout about
//! `2²`). The stations' sum is not loose there: the stacked Gram `Σ_j P_jᵀ RᵀR P_j` of the 32
//! stations' rotations of the one anchor reads `m ‖R‖₂²` within a factor 2. The bounds that stay (by
//! source inspection, in the record): the factor families' moves read through their feature energy
//! `Σ|x̄|²` (the deposit carries no feature Gram), and `s = ½`.
//!
//! [scope] The certificate is the Gauss–Newton curvature of the section's score along each locus's
//! step, the other loci's moves entering through the joint triangle; the model's own second-order terms (the
//! bilinear coupling of `R` and `E`, a contrast port acting on its own downstream contrast, a square
//! factor's own `2D Dᵀ` along its ray, the element's and the transit's resolvents differentiated
//! twice) are not certified here: their statements are owed in #62. The executed word's deviation
//! from the exact law is the lattice word's certificate (owed in #62).
//!
//! [definition; agent-inferred, September 29] **The committed energy bound, enforced at the
//! commit** (Lean `Holon/Deposition.{committed_energy_bound, active_element_growth}`). The storage
//! a deposit changes (every contact's `C_a`, `K_a` and every unpumped resonator's `C`, `K`) is
//! certified `Q_(k+1) ⪯ (1 + ε_k) Q_k` by inertia before publication, and a deposit no dyadic
//! `ε_k` of the declared search certifies is refused ([`HnnError::UncertifiedStorage`]); the product
//! `∏(1 + ε_k)` since the founding is kept ([`Constitution::storage_product`]). The one learned
//! relation in the word that injects power is the contrast port, which is passive only at `W_c = 0`
//! (Lean `HNN/Word.contrastPort_active`), so it is not projected: its certified bound `ω` enters the
//! bound as the per-tick growth `(1 + ω)²`, read at every certified step. `E` and `R` are the
//! source's input map and the receiver's readout: `E` supplies the injection whose power the bound
//! scales, and `R` does no work on the field; both gains enter the certified step. A refinement's
//! committed energy is then at most `(1 + ε_k)` times its driven bound
//! `(Σ_n (1+ω)^(T − T_n) √P_inj + (1+ω)^T √(T · r))²`, `r` its executed residual's certified bound.
//! [historical] The linear readout read that bound after every commit
//! (`hnn::prediction::RefinementBalance::energy_bound`, retired with the readout, batch H; at
//! [`f5fd8f3b`](https://github.com/brandonrdug/holonics/blob/f5fd8f3b/crates/holonics/src/hnn/prediction.rs));
//! the storage growth's certificate stays enforced at every commit here.
//!
//! [historical; September 29–30] **The bank's learning path, a comparison beside the logits, is
//! retired** (batch H; source at
//! [`f5fd8f3b`](https://github.com/brandonrdug/holonics/blob/f5fd8f3b/crates/holonics/src/hnn/constitution.rs):
//! `BankReach`, its curvature and trust scale, the returns read beside the logits' samples in
//! [`NormalLaw::prepare`], `StepReading::bank`). Its second order in the certified step (the
//! curvature `C_bank = Σ (2Â₂/A₀ + (81/4) â₂/a₀)`, the trust scale `c_bank = max √(16 â₂/a₀)` and
//! the joint certificate's endpoint term) is Lean's `HNN/BankFace.{bank_score_endpoint,
//! bank_score_trust, log_one_add_ge, resonance_gain, joint_descends_beside}`; the release's own
//! comparison replaced it (`hnn::executed`, which steps `E` through
//! [`Constitution::stepped_source`]).
//!
//! [definition; agent-inferred] **The landmark tree at the receiving locus.** The receiving map `R` keeps
//! the prox step on its reached covectors (the lattice deposit and the lattice word), the covector of the ratio read on
//! the combined face (`hnn::receiving::ReceivingRead::combined`). Beside it the receiving
//! parametron stores its landmark tree (`compression::landmark::context::Landmarks`, declared from the receiver by
//! `hnn::receiving::landmark_declaration`), which each reached comparison deposits on the path its
//! causal address opens ([`LandmarkStep`], in cell order); its counts are integers of half-units
//! and its mixture ratios are carried by the owner's β chart, so no lattice carry and no clock is
//! read for it. It shares the locus's diamond row (retained always) and its collapse rule (never
//! released): Lean `Compression/Landmark/Context/Tree.release_rule` proves that nodes deeper than `D` are releasable
//! (the tree founds none) and that a retention is lawful exactly when it refines the causal
//! signature; it does not prove that no shallower merge is lawful, and the collapse attempts none.
//! The region table is retired from Rust, its laws staying in Lean `HNN/RegionCounts`; it
//! is the depth-one forced case of the whole-cell emission (`|A|`-ary masses at a node; Lean
//! `Compression/Landmark/Context/Tree.depth_one_is_the_whole_cell_table`), not of this tree, which emits the cell's odometer
//! digits (its depth-one forced case is a product of binary KT faces). The first repair's exogenous law
//! and standing read are retired: the tree's face contains the marginal (Lean `HNN/TargetFace`'s
//! finite-chart obstruction stays a theorem).
//!
//! [definition; agent-inferred] **The carrier lattice and the budgeted release** (Lean
//! `HNN/LatticeDeposit`). Exact rational deposition compounds: the maps that form each other's
//! covectors (`E`, `R`, `W_c` through the word's inverses) feed their denominators into the next
//! deposit (measured on the chain control: 1,126 → 10,883 → 623,415 bits over two deposits). By
//! CLAUDE.md's exact representation law ("when a value outgrows its carrier, it is rebased,
//! factored or re-represented with its decoder and residual"), with the Ratio's `div_rem` and the
//! carry cocycle (`Geometry/PhaseCarry.carry_cocycle`: helix = circle + carry, the lattice
//! coordinate the winding and the remainder its phase), every entry of a locus `ℓ` (its maps,
//! factors and statistics) lives on the field's declared lattice `2^(−L_ℓ)ℤ` ([`Lattice`],
//! `Field::lattice`) with a carried remainder `r`. A remainder carried exactly keeps a bounded
//! magnitude but a denominator that accumulates every update's, and releasing it at the aeon
//! collapse bounds neither its bits (an aeon is a first-passage time of the joint clock's carry
//! chain, with no upper bound) nor the drift (the releases add across aeons). The retention law
//! applied to the whole admitted future gives the budget instead: the total released since a
//! locus's founding stays below the one-unit deviation the lattice rule certifies. Each locus keeps
//! a **deposit clock** `m` ([`Constitution::clock`]): the count of epochs at the locus's section,
//! the deposits that reached it with a nonzero update. It starts at the locus's founding (the
//! field's mount, or a later founding), is not reset at an aeon boundary, and ends when the collapse
//! releases the locus whole. [definition] It is the flux reading of the aeon epoch owner at that
//! section: the constitution's commits are occurrences and its deposits the passages between them,
//! the locus's section is crossed by exactly the deposits that move it, and the section's reading of
//! the aeon since the founding is its flux, forward minus backward crossings
//! ([`crate::aeon::epochs`], [`crate::aeon::Epochs::flux`]; Lean
//! `Aeon/Clock/Epoch.{reading_eq_crossings, crossings_concat}`). Deposits only advance the
//! commits, so every crossing is forward and the flux is the count (the monotone case, as for a
//! ring section on the clock lift, `Epoch.monotone_count_is_flux`). The count is kept and the
//! ticks are not: the budgeted carry reads only `m`, so the count is the sufficient statistic of
//! the epochs for the admitted future, and it adds under concatenation across aeons
//! (`crossings_concat`). A deposit carries each entry at the precision of the Elias-gamma length
//! of `m` ([`gamma_length`], the field's own natural code) through [`BudgetedCarry`]:
//!
//! ```text
//! u = 2^(−L_ℓ) ,  k_m = 2⌊log₂ m⌋ + 1
//! y   = Δ + r_prev                                   exact
//! y   = y_f + e ,   y_f ∈ 2^(−L−k_m)ℤ nearest, ties upward ,   e ∈ [−½·2^(−L−k_m), ½·2^(−L−k_m))
//! y_f = q u + r ,   q nearest, ties upward ,   r ∈ [−u/2, u/2) ∩ 2^(−L−k_m)ℤ
//! entry += q u ;  carry r ;  release e (exact, in the deposit's reading)
//! ```
//!
//! The applied steps, the carried remainder and the released residuals equal the exact sum of the
//! updates, per entry (`lattice_deposit_accounting`); the releases of one entry since the locus's
//! founding sum to less than `u/2` (Kraft for the Elias-gamma lengths, `gamma_kraft_lt_one`,
//! `release_bounded_since_founding`), so the word always reads within one unit of the exact
//! accumulation of what reached the locus (`within_one_unit_since_founding`), which moves a linear
//! read (the normal-law maps `E_g`, `R`, `W_c`) by at most `X_ℓ 2^(−L_ℓ) ≤ 1/(2L_R)`, below every
//! admitted receiver's grain (`remainder_below_grain`); the factor loci enter the word as products
//! of their factors, and their bound is the word-level certificate owed in #62. A carried remainder is `ρ·2^(−L−k_m)` with `|ρ| ≤ 2^(k_m−1)`, so it
//! takes `O(L + log m)` bits (`remainder_numerator_bounded`, `remainder_rat_bits_bounded`). An
//! entry whose update is zero moves nothing and releases nothing (`carry_entry_zero`: its remainder
//! already lies on the finer lattice), and a deposit with no nonzero update at `ℓ` leaves the locus
//! and its clock (`carry_zero`). The aeon collapse releases no remainder of a retained locus and
//! resets no clock. Within one deposit an entry's updates compose exactly before its one release (a
//! residual staged by an earlier step of the same deposit is taken back into `y`), so each clock
//! value releases at most once per entry. [open] The counterfactual bound (how far the carried
//! trajectory is from the one whose updates are computed at never-rounded operands) is
//! `Objects/CommitRebase`'s `commit_chain_residual`, `Σ K^(n−1−i) r_i`, and needs a Lipschitz bound
//! `K` of the deposit map, which is owed. [measured, October 7] The fixed contact observation
//! certified a positive step but released every factor displacement, while only its normal
//! statistic moved (record `2026-10-07_ONE_CURRENT_REACHES_THE_CONTACT_RETURN_AND_THE_RECEIVING_BOUNDARY`).
//! This release is a coefficient representation residual, not physical heat/work and not an
//! affirmed extinction at receiver tolerance. A finite Reach's squared power gain does not supply
//! the common invariant chart and all-word contraction required by the extinction law; the
//! coefficient-to-receiver norm, unit and admitted-future join remains owed in #62.
//! Brandon may override this choice.
//!
//! [definition; agent-inferred, October 7] **Unresolved physical material is retained exactly.**
//! C/K/D factor carriers and their three normalization carriers instead use one coarse split:
//! `delta + r_old = q u + r_new`, `value_new = value_old + q u`, `r_new in [-u/2,u/2)`.
//! The same constitution owns value, normalization and unresolved direction; its common Resident
//! owns the physical current receiving their eventual finite reaction. There is no fine release
//! at these carriers: the next
//! admitted deposition and a lossless rebase consume this one contemporary rational aggregate,
//! never an update list or a retained Word. Its actual numerator/denominator bits enter B_Theta,
//! and an over-budget successor is refused before publication. No logarithmic gamma bit bound,
//! all-future extinction, full nonlinear score decrease or immediate storage move is asserted.
//! The existing contact consumer retains its paired source/clock/chart and finite held-momentum
//! work account; [`DepositReading::unresolved_contact_material`] names its unresolved successor.
//! This repairs future contact accumulation, not residuals already released by older commits.
//! Other carrier families keep the separately declared gamma approximation and its open future
//! sensitivity obligations. These coarse identities consume `HNN/LatticeDeposit.{div_rem_spec,
//! rem_bounds}` directly. No step, material unit, observed target or acceptance changes.
//!
//! A [`NormalLaw`] keeps `W` and its Gram `H` of the locus's own width (no global Gram), each
//! carried, and the **solved chart** `X̂ ≈ H⁻¹` of the carried Gram (the lattice word, Lean
//! `HNN/LatticeWord`; [`SolvedChart`]): a lattice matrix on `2^(−L_s)ℤ` with its certified left
//! residual `δ = ‖1 − X̂H‖∞`, computed exactly, warm-started from the previous chart at each deposit
//! and refined by rounded Newton–Schulz steps until `δ ≤ δ_ℓ`, both declared by rule
//! ([`ChartRule`]) so that the prox identity's released residual moves a read by less than the
//! receiver's grain. The exact solved chart it replaces grew by the Hadamard bound of the carried
//! Gram (0.40 Mbit over 24 epochs of the standing real cut, still growing). [proved-derived;
//! formal-checked] **The carried Gram stays positive
//! definite with no clamp** (Lean `carried_gram_posDef`, `carried_gram_posDef_rule`): every entry
//! of `H` is within one unit of the exact Gram `H_exact = I + Σ w f fᵀ ⪰ I`
//! (`within_one_unit_since_founding`), so `|vᵀ(H − H_exact)v| ≤ u(Σ|v_i|)² ≤ n·u·|v|²` for its
//! width `n`, and since the lattice rule's `X_ℓ` is at least `n`, `n·u ≤ 1/(2L_R)` and
//! `H ⪰ (1 − 1/(2L_R)) I` since the locus's founding. `B` is not carried: under `W H = B` it is
//! `W H`, and the prox step `W' = W + γ G X̂` (Lean `HNN/Normal.normal_prox_step` at the exact
//! inverse, `HNN/LatticeWord.prox_chart_residual` at the chart) needs only `W`, the chart of `H'` and
//! `G`. The factor carriers keep `C`, `K`, `D` and `−W_s` positive semidefinite as
//! squares, with no clamp and no projection (Lean `factorCarrier_psd`). [agent-inferred] `h_x` is a
//! statistic like `H`: it accumulates over deposits, starting at 1, so a factor step is
//! preconditioned by its family's own feature energy.
//!
//! [definition; agent-inferred, October 8] **The receiving law's face masses and phase
//! statistics.** A receiving sample's covector is `q − p̃` on its class entries (the odometer chart
//! of `hnn::ratio`), one equation in two distributions, so the masses `p̃` that the class metric, the
//! Fisher face and the located prior's terms read are the face's own where its producer carries them
//! ([`Sample::masses`]: the action path's soft observed World face, whose `q̃` is no class) and the
//! one-hot reconstruction otherwise ([`face_masses`]). The reconstruction is exact for a one-hot `q`
//! and was wrong for a soft one (it accepted `p̃ = (⅚, ⅙)` for `(½, ½)` against `q̃ = (⅔, ⅓)`), a
//! located cause repaired here, in its owner, before its new consumer. Beside its Gram `H` and the
//! prior's pair, the receiving law keeps the exact statistics of the phase comparison its readings
//! made ([`NormalLaw::phase_statistics`], `hnn::phase_family`): per class the sums
//! `S_c = Σ w q_c f fᵀ`, `m_c = Σ w q_c t_c f`, `s_c = Σ w q_c t_c²` of the doubled lifted phase
//! target `t_c = 2 φ_q,c` the readings observed, with the declared cell count `N`. They are
//! absorbed in the deposit's own successor ([`absorb_phase`]), through the map in force before it and
//! only for the readings that reached the locus, so they are a quotient of those readings
//! sufficient for the phase comparison's quadratic (no reading, tape or journal is kept), and a
//! checkpoint writes and restores them whole ([`write_phase`]). Their entries are exact rationals
//! that grow with the readings, and every one is charged among the law's entries in `B_Θ`
//! ([`Constitution::carrier_bits`]); the Lean counterpart is owed (#62).
//!
//! [definition] **The budget and its answer** (design (d), R3 §5; amended October 11): the successor is computed exactly
//! and its exact bits (every numerator and denominator: the lattice entries, the carried remainders,
//! the statistics and the solved charts at their lattices) are counted before publication, over the
//! resident's retention: the loci its admitted family's collapse keeps, which are what it holds
//! after the collapse, or every unreleased locus when no family is declared (record B §8;
//! [`Constitution::deposited_within`], the lock's half-turn, the re-base and the executed source
//! move alike). [definition; agent-inferred, October 11; the
//! [forgetting record](../../../../research/records/2026-10-11_A_BUDGET_NEVER_STOPS_DEPOSITION_IT_FORGETS_PRECISION_AND_CONFIDENCE_AT_RETAINED_ADDRESSES.md)]
//! A certified deposit past `B_Θ` is answered, never stopped: the predecessor forgets its carried
//! precision below the fine lattice and then the confidence at its least evidenced addresses
//! ([`Forgetting`], [`NormalLaw::confidence_forgotten`]), the same deposit is retried on it, and the
//! successor forgets what the deposit added, each forgetting named in the reading with its exact
//! released parts and probes, and its effect on the deposit's own update read
//! ([`DepositReading::answer_change`]). No forgetting moves a present reading; each changes future
//! learning, a declared adaptive action, never retention. Only a successor that every admitted
//! forgetting leaves past `B_Θ` is refused with [`HnnError::ConstitutionBudget`], naming the loci
//! that grew most; the predecessor stays published and the next deposit is taken on its own. The
//! lock's half-turn, a contact's re-base and the executed source move remain single moves refused
//! past `B_Θ`. The lattice bounds the entries' bits (`lattice_bits_bounded`) and the clock the
//! bounded carriers' remainders (`remainder_rat_bits_bounded`); exact unresolved contact material
//! instead pays its actual rational bits. [`Constitution::carrier_bits`] reads the three parts
//! separately, and [`DepositReading`] the released residuals and their bits, with each chart's
//! certificate and released prox residual ([`ChartReading`]). The deposit clocks,
//! like the commit counter, are counters of `⌈log₂ m⌉` bits and are not counted against `B_Θ`.
//!
//! | Lean | Rust |
//! |---|---|
//! | `HNN/Normal.normal_prox_step` at the carried Gram, with `HNN/LatticeDeposit.within_one_unit_since_founding` | [`NormalLaw`]: `W` is the prox iterate at the carried Gram `H'` (`B` is not carried, so `W` is not the minimizer of the accumulated `J(W)`), and `H` stays within one unit of the exact statistic `I + Σ w f fᵀ` |
//! | `HNN/Normal.normal_prox_step`, `depositLocus_solves`; `HNN/LatticeWord.{prox_chart_residual, prox_chart_certificate}` | [`NormalLaw::deposited`] (the step at the carried Gram through the executed chart, its residual released and reported: [`ChartReading`]) |
//! | `HNN/LatticeWord.{deposition_residual_sum, deposition_chart_balance, deposition_chart_certificate, carryDefect, carry_value_eq, carryDefect_bounded, carried_deposition_balance}` | [`NormalLaw::deposited`] (the deposition's one balance on the published map and Gram, with their carry terms) |
//! | `HNN/LatticeWord.{nsStep, newton_schulz_left, rounded_refinement_residual_left, rounded_refinement_certificate_left, rowNorm, latticeChart}` | [`SolvedChart`] (the certificate and the rounded refinement) |
//! | `HNN/LatticeWord.{rounded_residual_refinement_left, rounded_residual_refinement_certificate_left, solvedRefine, solved_refinement_certificate, solved_refinement_stays}` | [`SolvedChart`] (the refinement with the residual rounded too, and the mirrored triangle) |
//! | `HNN/LatticeWord.{warm_start_residual, warm_start_certificate}` | [`SolvedChart`] (why the warm start takes the deposition's rank-one steps) |
//! | `HNN/LatticeWord.{warm_start_window, warm_start_window_exact, warm_start_window_certificate}` | [`SolvedChart`] (the rank-one warm start after a deposition keeps the chart's residual) |
//! | `HNN/LatticeWord.{chart_release_read, carried_chart_release_read}` | [`ChartRule::read`] (the released prox residual's move of a read) |
//! | `HNN/LatticeWord.{roundedIter_certificate, newton_schulz_iter_left, inverse_chart_deviation}` | [`ChartRule`] (the lattice `L_s`, the target `δ_ℓ`, the refinement count) |
//! | `HNN/Normal.normalStatistic_standing`, `objective_eq_statisticObjective`, for its statistic `H` only (carried on the lattice) | [`NormalLaw::gram`] (keeps `H`, never the samples) |
//! | `HNN/Ratio.{odometer_covector_descends, odometer_eq_face_at_integer_cells}` (the covector `q̃ − p̃`, whose masses are the face's own) | [`Sample::masses`], [`face_masses`] |
//! | `HNN/Ratio.receivingPhase_phase_pullback` (the phase part `+q_c Δ_c / 2` of the descent covector); the statistics' Lean counterpart is owed (#62) | [`NormalLaw::phase_statistics`], [`absorb_phase`] (`hnn::phase_family::PhaseStatistics`) |
//! | `HNN/Normal.deposit_local`, `windowGram_apply_eq_zero` | [`Constitution::deposited`] (per locus, only what reached it inside its causal diamond) |
//! | `HNN/Normal.reaction_deposit_storage_unchanged`, `reaction_deposits_keep_committed_energy`; `Holon/Deposition.committed_energy_bound` | [`DepositReading::storage_growth`], [`Constitution::storage_product`] (refused when uncertified: [`HnnError::UncertifiedStorage`]) |
//! | `Holon/Deposition.{certified_step_descends, quadratic_upper_model, gauss_newton_curvature, joint_cauchy_schwarz}`, `HNN/Normal.certified_normal_step` | [`NormalLaw::prepare`] (the unit step and its readings), [`Constitution::deposited`] (the certified steps: [`StepReading`]) |
//! | `Holon/Deposition.{active_element_growth, active_energy_growth}` | [`Constitution::amplitude`] (the per-tick growth `1 + ω`) |
//! | `HNN/Floquet.{floquet_span_reach, partial_period_le_pow}`, `Holon/Deposition.{span_transport_compose, station_tick_gain, entry_span_gain, runningMax, le_runningMax, runningMax_mono, pumped_span_factor}` | the pumped medium's reach ([`RingReach`], [`MediumReach`], [`Constitution::medium_reach`], [`PumpedReading`], `Reach`'s gains, `holon::deposition::span_factors`) |
//! | `Holon/Deposition.{factor_unit_step_alignment, square_ray_move, square_ray_deriv_bound, contracting_resolvent, transit_difference_power}` with `certified_step_descends`, `gauss_newton_curvature` | the factor families' certified step ([`FactorStep`], [`Family`], [`StepReading`], [`Constitution::deposited`]) |
//! | `Holon/Deposition.{joint_move_triangle, joint_step_descends, gram_certificate_bound, adjoint_gram_certificate_bound, entrywise_error_bound}` | the tightened certificate ([`Constitution::deposited`], [`DepositReading::joint`], [`StepReading::bound`]; `holon::deposition::{JointReading, spectral_norm}`) |
//! | `HNN/Normal.factorCarrier_psd` | the factor families ([`FactorGradient`]) |
//! | `HNN/Normal.standing_deposit`, `sheetClass_locally_constant` | [`FactorGradient::Standing`] |
//! | `HNN/Normal.{lobe_of_step_bound, lobe_ray_keeps_class, lobe_move_is_null, lobe_deposit_descends}` | the lobe law ([`Constitution::deposited`], [`LobeReading`]; the standing out of the joint certificate) |
//! | `HNN/Normal.{lock_face_decides, lock_flip_descends}` | the lock's half-turn ([`LockProposal`], [`Constitution::locked`], `holon::deposition::strictly_better`) |
//! | `HNN/Normal.{founding_off_node, chain_founding, channel_fixed_node}` | the founding ([`Constitution::initial`]; `Constitution::{fixed_nodes, standing_contrasts}` the tests' readings) |
//! | `HNN/LatticeDeposit.{quot, rem, div_rem_spec, rem_bounds, quot_eq_zero_of_bounds, fine}` | [`Lattice::div_rem`] (the carry's fine split), [`Lattice::div_rem_coordinate`] (its coarse split) |
//! | `HNN/FiniteDecrease.{split_spec, split_bounds, quot_ne_zero_of_half_lt, first_reach_endpoint}` | the declared first-reach step: `first_reach_scan`, `Constitution::{first_reach, deposited_with_contact_spans_at}` (crate-internal; one candidate whose only certificate is the a posteriori admission `hnn::word::continuation::FiniteDecrease`) |
//! | `HNN/LatticeDeposit.{gammaLength, gamma_kraft_lt_one}` | [`gamma_length`] |
//! | `HNN/LatticeDeposit.{carry, release, carry_accounting, lattice_deposit_accounting, carry_zero, carry_entry_zero, carry_entry_below_grain}` | [`BudgetedCarry`], the separately bounded carriers; physical factors and normalization consume `div_rem_spec`/`rem_bounds` directly |
//! | `HNN/LatticeDeposit/Rebase.{Carried.rebase, rebase_value_add_rem, rebase_onLattice, history_accounting, history_release_lt, history_within_founding_unit}` | `BudgetedCarry::rebase` (crate-internal), the re-base onto a finer lattice; [`Constitution::rebased`] at a contact's channel, which the declared schedule never calls |
//! | `HNN/LatticeDeposit.{rem_bounds, carried_remainder_bounded, remainder_numerator_bounded, remainder_rat_bits_bounded}` | [`Constitution::carried_remainders`], [`CarrierBits::remainders`]; gamma bit bounds exclude exact contact factor/normalization remainders |
//! | `HNN/LatticeDeposit.{release_bounded, release_bounded_since_founding, within_one_unit_since_founding, remainder_below_grain}` | [`DepositReading::released`] |
//! | `HNN/LatticeDeposit.{carried_gram_posDef, carried_gram_posDef_rule}` | [`NormalLaw::gram`] (the carried Gram) |
//! | owed (#62, October 11): (i) the principal block of an exact Gram `⪰ I` beside the prior is `⪰ I`, so the kept carried block stays within one unit of it and `carried_gram_posDef` applies after a confidence forgetting; (ii) a precision forgetting releases at most one fine unit per entry at its own clock value, so the releases since founding stay below one unit and the carried Gram within `3/2` units of its exact statistic, positive definite under the lattice rule `n·u ≤ 1/(2L_R)` | [`NormalLaw::confidence_forgotten`] (certified at each forgetting by exact inertia), [`Forgetting`] |
//! | `HNN/LatticeDeposit.{lattice_bits_bounded, lattice_rat_bits_bounded}` | [`Constitution::carrier_bits`] |
//! | `HNN/LatticeDeposit.lattice_deposit_descends` | [`Constitution::deposited`] with `hnn::retention::collapse` |
//! | `HNN/Ring.gain_backtrack_midpoint` | [`GainBacktrack`], [`DepositReading::backtracks`] |

pub mod coarsening;
pub mod consolidation;
pub mod response;
mod release;
pub(crate) mod migration_profile;
pub use release::ReceivingReleaseState;

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

use num_bigint::BigInt;
use num_traits::{One, Signed, ToPrimitive, Zero};
use rayon::prelude::*;

use crate::compression::landmark::context::{Landmarks, Letter, TreeStanding};
use crate::hnn::HnnError;
use crate::hnn::contact::{
    certify_boost, contact_conductances, signed_form_certifies, signed_stiffness,
};
use crate::hnn::field::{ConstitutionRead, Field, lattice_exponent};
use crate::hnn::moment::PairPort;
use crate::hnn::paired::PortSymmetry;
use crate::hnn::phase_family::PhaseStatistics;
use crate::hnn::port::Deposit;
use crate::hnn::propagation::gram;
use crate::hnn::realization::{indexed, outer_integral};
use crate::hnn::receiving::{ReceivingStep, landmark_declaration, receiving_population};
use crate::hnn::ring::{
    Floquet, FloquetBound, FloquetReading, ResonatorMaterial, ResonatorOperands, attain_metric,
};
use crate::hnn::word::ReceptionCarry;
use crate::holon::deposition::{
    CertifiedStep, CommittedEnergyBound, JointReading, halved_while_landing, root_ceiling,
    schur_norms, significant, span_factors, spectral_norm, sqrt_ceiling,
};
use crate::ratio::linear::inertia::{SymmetricForm, inertia};
use crate::ratio::linear::vector::{
    Chart, IntegralMatrix, integer_dot, integral, lcm, matrix_form,
};
use crate::ratio::linear::{ExactLinearError, ExactRatMatrix};
use crate::ratio::algebraic::ExactInterval;
use crate::ratio::{Rat, rat, integer};
use crate::receiver::population::PortPopulation;
use crate::receiver::population::port::PortReading;

/// The declared constitution budget of campaign 1: `B_Θ = 2^33` exact bits.
pub const CAMPAIGN_ONE_BUDGET: u64 = 1 << 33;

/// [definition; agent-inferred, September 30] **The founding modulus** on the lattice
/// `2^(−lattice)ℤ` (Lean `HNN/IndexedOpen.IsFounding`; [`Constitution::founding_transport`]): the
/// greatest `ρ₀ = k 2^(−lattice)` with `ρ₀^period ≤ 2^(−chart)`, `k` the integer `period`-th root
/// of `2^(lattice·period − chart)`, read exactly. `None` where the lattice cannot carry it
/// (`lattice·period < chart`, or `k = 0`).
pub fn founding_modulus(lattice: u32, period: u64, chart: u32) -> Option<Rat> {
    let power = (u64::from(lattice) * period).checked_sub(u64::from(chart))?;
    let root = (num_bigint::BigUint::one() << usize::try_from(power).ok()?)
        .nth_root(u32::try_from(period).ok()?);
    let modulus = Rat::new(BigInt::from(root), BigInt::one() << lattice as usize);
    modulus.is_positive().then_some(modulus)
}

// -------------------------------------------------------------------------------------------
// the carrier lattice

/// [definition; agent-inferred] **A declared carrier lattice** `2^(−L)ℤ` (Lean
/// `HNN/LatticeDeposit`): the Ratio's division with remainder at a dyadic unit. See the module
/// header for the law and its source.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Lattice {
    exponent: u32,
}

impl Lattice {
    pub const fn new(exponent: u32) -> Self {
        Self { exponent }
    }

    /// `L`.
    pub fn exponent(&self) -> u32 {
        self.exponent
    }

    /// `2^L`.
    fn scale(&self) -> BigInt {
        BigInt::one() << self.exponent as usize
    }

    /// The unit `2^(−L)`.
    pub fn unit(&self) -> Rat {
        Rat::new(BigInt::one(), self.scale())
    }

    /// Whether `value` lies on the lattice (Lean `OnLattice`).
    pub fn contains(&self, value: &Rat) -> bool {
        (self.scale() % value.denom()).is_zero()
    }

    /// **Division with remainder at the nearest lattice point, ties upward** (Lean
    /// `HNN/LatticeDeposit.{quot, rem, div_rem_spec, rem_bounds}`): `value = q·2^(−L) + r` with
    /// `q = ⌊value·2^L + ½⌋`, so `−2^(−L−1) ≤ r < 2^(−L−1)`, and a remainder alone divides to
    /// `q = 0` (`quot_eq_zero_of_bounds`). It is the budgeted carry's **fine split** (Lean `fine`,
    /// `release`), at the fine lattice `2^(−L−k_m)ℤ`. Read in the value's own chart: for
    /// `value = a/b` in lowest terms, `q = ⌊(2a·2^L + b)/2b⌋`, and the remainder's numerator
    /// `a·2^L − bq` shares only powers of two with its denominator `b·2^L` (`gcd(a, b) = 1`), so it
    /// is reduced by a shift: one integer division and no `gcd` of the value's size.
    pub fn div_rem(&self, value: &Rat) -> (BigInt, Rat) {
        let (numerator, denominator) = (value.numer(), value.denom());
        let scaled = numerator << self.exponent as usize;
        let top: BigInt = (&scaled << 1usize) + denominator;
        let bottom: BigInt = denominator << 1usize;
        let (mut quotient, residue) = (&top / &bottom, &top % &bottom);
        if residue.is_negative() {
            quotient -= 1;
        }
        let remainder = scaled - denominator * &quotient;
        if remainder.is_zero() {
            return (quotient, Rat::zero());
        }
        let whole = denominator << self.exponent as usize;
        let shift = remainder
            .trailing_zeros()
            .unwrap_or(0)
            .min(whole.trailing_zeros().unwrap_or(0));
        (quotient, Rat::new_raw(remainder >> shift, whole >> shift))
    }

    /// The SAME nearest-point split of a positive-denominator integral chart.
    /// Reduction commutes with its integer quotient. Only the returned exact
    /// residual is normalized; the large incoming product need not be a Rat first.
    fn div_rem_parts(&self, numerator: &BigInt, denominator: &BigInt) -> (BigInt, Rat) {
        let scaled = numerator << self.exponent as usize;
        let top: BigInt = (&scaled << 1usize) + denominator;
        let bottom: BigInt = denominator << 1usize;
        let (mut quotient, residue) = (&top / &bottom, &top % &bottom);
        if residue.is_negative() { quotient -= 1; }
        let remainder = scaled - denominator * &quotient;
        (quotient, crate::ratio::canonical_ratio(remainder, denominator << self.exponent as usize))
    }

    /// [definition; agent-inferred, October 11; the library endgame record §6, L1] **The levels a
    /// carried move needs to take a coordinate** (the grain follows the move; Lean
    /// `HNN/LatticeDeposit/Rebase.rebase_lands_of_half_lt`): the least `j ≥ 0` with
    /// `2^(−L−j)/2 < |r|`, so that the division with remainder at `2^(−L−j)` gives `r` a nonzero
    /// quotient. `None` for `r = 0`, which no level lands, or past `u32` levels. The one owner of
    /// the law: the HNN channel's refinement (`Constitution::refined_below_grain`) and the holon
    /// locus's (`holon::deposition::land_on_grain`) both read it.
    pub fn levels_to_land(&self, remainder: &Rat) -> Option<u32> {
        let largest = remainder.abs();
        if largest.is_zero() {
            return None;
        }
        let mut levels = 0u32;
        let mut half = self.unit() * rat(1, 2);
        while half >= largest {
            half = half * rat(1, 2);
            levels = levels.checked_add(1)?;
        }
        Some(levels)
    }

    /// The finer lattice `2^(−L−levels)ℤ`, `None` past `u32` exponents.
    pub fn finer(&self, levels: u32) -> Option<Self> {
        self.exponent.checked_add(levels).map(Self::new)
    }

    /// **The same division of a point given by its coordinate on a finer lattice** `2^(−L−k)ℤ`
    /// (Lean `quot`, `rem` at a point of `OnLattice (L + k)`): `P·2^(−L−k) = q·2^(−L) + ρ·2^(−L−k)`
    /// with `q = ⌊(P + 2^(k−1)) / 2^k⌋` (ties upward) and `ρ = P − q·2^k ∈ [−2^(k−1), 2^(k−1))`. It is
    /// the budgeted carry's **coarse split** of the fine point; at `k = 0` the point is on the
    /// lattice and `ρ = 0`.
    pub fn div_rem_coordinate(&self, point: &BigInt, finer: u32) -> (BigInt, BigInt) {
        if finer == 0 {
            return (point.clone(), BigInt::zero());
        }
        let quotient = (point + (BigInt::one() << (finer - 1) as usize)) >> finer as usize;
        let remainder = point - (&quotient << finer as usize);
        (quotient, remainder)
    }
}

/// [definition; agent-inferred] **The precision of the budgeted carry at deposit clock `m`**: the
/// Elias-gamma length `k_m = 2⌊log₂ m⌋ + 1` of `m` (Lean `HNN/LatticeDeposit.gammaLength`, `k_0 = 1`),
/// the field's own natural code (`field.rs`, `describe`). Its weights `2^(−k_m)` sum to less than one
/// over every FINITE positive-clock prefix (`gamma_kraft_lt_one`); the infinite sum is one.
pub fn gamma_length(clock: u64) -> u32 {
    2 * clock.max(1).ilog2() + 1
}

/// [definition; agent-inferred] **One deposit's budgeted carry at one locus** (Lean
/// `HNN/LatticeDeposit.{step, carry, release}`; the module header states the law): the locus's
/// lattice `2^(−L)ℤ`, the clock `m` the deposit advances it to (its precision `k_m` names the fine
/// lattice `2^(−L−k_m)ℤ` for bounded carriers; physical factor/normalization carriers keep the
/// whole exact coarse remainder), and what the deposit does there, staged by carrier and entry until it
/// publishes: each entry's released residual `e` (exact) and its applied coordinate `q`, and whether
/// any update at the locus was nonzero (only then does the clock advance).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BudgetedCarry {
    lattice: Lattice,
    clock: u64,
    staged: BTreeMap<(Carrier, usize), (Rat, BigInt)>,
    moved: bool,
    backtracks: Vec<GainBacktrack>,
}

/// [definition; agent-inferred] **A loaded resonator gain's backtrack** (the loaded resonator's repair; the
/// rule of [`Constitution::deposited`]): a candidate step that would carry gain family `family` of
/// ring `ring` from `from > 0` to `candidate ≤ 0` carries it to `to` instead, the midpoint `from/2`
/// of the admissible side `(0, from]` split at the locus's lattice by the carry's own nearest point,
/// ties upward (toward `from`): `to = ⌈q/2⌉·2^(−L)` for `from = q·2^(−L)`, exactly `from/2` when `q`
/// is even, and `from` itself at the lattice's first point `q = 1`. The substitute step `to − from`
/// lies on the lattice, so the carry moves the gain by exactly that step and its remainder stays in
/// its cell (Lean `HNN/Ring.gain_backtrack_midpoint`: the coordinate `⌊(q + 1)/2⌋ ∈ [1, q]`).
/// Deposition never releases a family: a zero amplitude would zero its covector for every later
/// word, and release belongs to campaign 3's collapse law with its receipt. Every substitution is
/// named in the deposit's reading ([`DepositReading::backtracks`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GainBacktrack {
    pub ring: usize,
    pub family: usize,
    pub from: Rat,
    pub candidate: Rat,
    pub to: Rat,
}

impl BudgetedCarry {
    /// At a locus's lattice, for the deposit that advances its clock to `clock` (`m ≥ 1`).
    pub fn new(lattice: Lattice, clock: u64) -> Self {
        Self {
            lattice,
            clock,
            staged: BTreeMap::new(),
            moved: false,
            backtracks: Vec::new(),
        }
    }

    /// The gain backtracks this deposit took at the locus ([`GainBacktrack`]).
    pub fn backtracks(&self) -> &[GainBacktrack] {
        &self.backtracks
    }

    /// `m`, the clock the deposit advances the locus to.
    pub fn clock(&self) -> u64 {
        self.clock
    }

    /// `k_m`.
    pub fn precision(&self) -> u32 {
        gamma_length(self.clock)
    }

    /// Whether any update at the locus was nonzero, so the clock advances (Lean `carry_zero`
    /// otherwise).
    pub fn moved(&self) -> bool {
        self.moved
    }

    /// **The released residuals** `e ≠ 0`, exact, by carrier and entry (Lean `release`): each at most
    /// `½·2^(−L−k_m)` (`release_bounded`) at bounded carriers. Physical contact factors and their
    /// normalization retain the exact coarse remainder and release nothing here.
    pub fn released(&self) -> Vec<(Carrier, usize, Rat)> {
        self.staged
            .iter()
            .filter(|(_, (residual, _))| !residual.is_zero())
            .map(|((carrier, entry), (residual, _))| (*carrier, *entry, residual.clone()))
            .collect()
    }

    /// The number of entries whose applied lattice coordinate `q` is nonzero (review R5).
    pub fn stepped(&self) -> u64 {
        self.staged
            .values()
            .filter(|(_, quotient)| !quotient.is_zero())
            .count() as u64
    }

    /// Whether any entry of a family's carriers took a nonzero applied coordinate `q`
    /// ([`Family::carries`]).
    fn family_moved(&self, family: Family) -> bool {
        self.staged
            .iter()
            .any(|((carrier, _), (_, quotient))| family.carries(carrier) && !quotient.is_zero())
    }

    /// The locus's lattice `2^(−L)ℤ`, the one this deposit carries on.
    pub fn lattice(&self) -> Lattice {
        self.lattice
    }

    /// [definition; agent-inferred] **The re-base onto the finer lattice** `2^(−L−j)ℤ` (Lean
    /// `HNN/LatticeDeposit/Rebase.Carried.rebase`), of every array the locus carries, before the
    /// deposit stages anything. Each carried remainder `r` is divided at the finer unit
    /// `u′ = 2^(−L−j)`, `r = q′u′ + r′` with `r′ ∈ [−u′/2, u′/2)` ([`Lattice::div_rem`]); the entry
    /// takes `q′u′` and `r′` is carried. The clock is kept, so the precision schedule `k_m`
    /// continues, and nothing is released.
    ///
    /// [proved-derived; formal-checked] Per entry, `entry′ + r′ = entry + r`
    /// (`rebase_value_add_rem`), a lattice entry lands on the finer lattice (`rebase_onLattice`),
    /// and over any history of deposits and re-bases the releases since the founding stay below
    /// half the founding unit (`history_release_lt`), the entry within `u₀/2 + u/2` of the exact
    /// accumulation (`history_within_founding_unit`). The bound is in the founding unit `u₀`, not
    /// the current `u`.
    ///
    /// [definition; agent-inferred] The lattice rule founds one lattice per locus; a refining grain (`HNN/Ratio/Resolution.grainRead_of_refined`, dyadic
    /// `2^⌈log₂ L(N)⌉`) re-bases by the levels its exponent grew, and so does a deposit's channel
    /// frozen at its unit ([`GrainRefinement`]). Refused once the deposit has
    /// staged an entry (its applied coordinates are in the coarser unit), past a `u32` exponent,
    /// and for a remainder whose entry the array does not have.
    pub(crate) fn rebase(
        &mut self,
        levels: u32,
        arrays: &mut [(&mut Carry, &mut [Rat])],
    ) -> Result<(), HnnError> {
        let refused = HnnError::Rebase {
            exponent: self.lattice.exponent,
            levels,
            staged: self.staged.len(),
        };
        let exponent = self.lattice.exponent.checked_add(levels);
        let (Some(exponent), true) = (exponent, self.staged.is_empty()) else {
            return Err(refused);
        };
        for (carry, entries) in arrays.iter() {
            if let Some(&index) = carry.0.keys().next_back()
                && index >= entries.len()
            {
                return Err(HnnError::Shape {
                    what: "re-based carrier",
                    expected: entries.len(),
                    found: index + 1,
                });
            }
        }
        let finer = Lattice::new(exponent);
        for (carry, entries) in arrays.iter_mut() {
            let remainders = std::mem::take(&mut carry.0);
            for (index, remainder) in remainders {
                let (quotient, rest) = finer.div_rem(&remainder);
                if !quotient.is_zero() {
                    entries[index] = &entries[index] + Rat::new(quotient, finer.scale());
                }
                if !rest.is_zero() {
                    carry.0.insert(index, rest);
                }
            }
        }
        self.lattice = finer;
        Ok(())
    }
}

/// [definition] **The carried remainders of one lattice-valued array** (Lean `Carried.rem`), by
/// flat entry index; a zero remainder is not stored, so two carriers with one content compare equal.
/// Physical contact factors/normalization keep an arbitrary exact rational in the coarse cell;
/// other carriers keep the separately declared gamma-grid remainder.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Carry(BTreeMap<usize, Rat>);

impl Carry {
    /// Apply one existing normal direction directly in its integral product chart.
    /// This is the same exact/gamma carry, not a new precision or response policy.
    fn deposit_map_parts(&mut self, at: &mut BudgetedCarry, lattice: Lattice,
        exact: bool, entries: &mut [Rat], (numerators, denominator): &Chart) {
        let moving: Vec<_> = numerators.iter().enumerate()
            .filter(|(_,n)| !n.is_zero())
            .map(|(i,_)| (i, at.staged.remove(&(Carrier::Map,i)), self.0.remove(&i)))
            .collect();
        if moving.is_empty() { return; }
        at.moved = true;
        let precision = at.precision();
        let steps: Vec<_> = moving.into_par_iter().map(|(i, staged, previous)| {
            let (staged, applied) = staged.unwrap_or_else(|| (Rat::zero(),BigInt::zero()));
            let previous = previous.unwrap_or_else(Rat::zero);
            let (mut numerator, mut denominator) = (numerators[i].clone(),denominator.clone());
            // Combine rational addends in one unreduced positive-denominator chart.
            let add = |numerator: &mut BigInt, denominator: &mut BigInt, value: &Rat| {
                if value.is_zero() { return; }
                let common = lcm(denominator, value.denom());
                *numerator = &*numerator * (&common / &*denominator)
                    + value.numer() * (&common / value.denom());
                *denominator = common;
            };
            add(&mut numerator,&mut denominator,&staged);
            let (quotient, remainder, residual) = if exact {
                add(&mut numerator,&mut denominator,&previous);
                let (q,r)=lattice.div_rem_parts(&numerator,&denominator);
                (q,r,Rat::zero())
            } else {
                let exponent = lattice.exponent + precision;
                let carried = match dyadic_coordinate(&previous,exponent) {
                    Some(p)=>p,
                    None=>{add(&mut numerator,&mut denominator,&previous);BigInt::zero()}
                };
                let (point,residual)=Lattice::new(exponent).div_rem_parts(&numerator,&denominator);
                let (q,r)=lattice.div_rem_coordinate(&(point+carried),precision);
                (q,Rat::new(r,BigInt::one()<<exponent as usize),residual)
            };
            let entry = &entries[i]+Rat::new(quotient.clone(),lattice.scale());
            let applied=applied+quotient;
            let staged=if exact || !residual.is_zero() || !applied.is_zero() {
                Some((residual,applied))
            } else {None};
            (i,CarriedEntry {entry,remainder,staged})
        }).collect();
        for (i,step) in steps {self.adopt(at,Carrier::Map,i,&mut entries[i],step);}
    }

    /// The carried remainder at flat entry `index` (zero where none is stored).
    pub(crate) fn remainder(&self, index: usize) -> Rat {
        self.0.get(&index).cloned().unwrap_or_else(Rat::zero)
    }

    /// The nonzero carried remainders, by flat entry index.
    pub(crate) fn remainders(&self) -> impl Iterator<Item = (usize, &Rat)> {
        self.0.iter().map(|(index, remainder)| (*index, remainder))
    }

    /// **One entry's budgeted deposit** (Lean `carry`, `carry_accounting`): `y = Δ + r_prev` split at
    /// the fine lattice `2^(−L−k_m)ℤ` into `y_f + e` and `y_f` at the lattice into `q·2^(−L) + r`; the
    /// entry moves by `q·2^(−L)`, `r` is carried and `e` is staged for release. Contact factors and
    /// normalization instead divide y directly at the coarse unit and retain its exact remainder.
    /// A zero update moves
    /// nothing and releases nothing (`carry_entry_zero`). A residual staged by an earlier step of the
    /// same deposit at this entry is taken back into `y`, so the deposit releases once per entry.
    fn deposit(
        &mut self,
        at: &mut BudgetedCarry,
        carrier: Carrier,
        index: usize,
        entry: &mut Rat,
        update: &Rat,
    ) {
        if update.is_zero() {
            return;
        }
        at.moved = true;
        let staged = at.staged.remove(&(carrier, index));
        let previous = self.0.remove(&index);
        let carried = carried_entry(&at.lattice, at.precision(), carrier, entry, update, staged, previous);
        self.adopt(at, carrier, index, entry, carried)
    }

    /// Carry a whole flat array's update, entry by entry.
    ///
    /// [definition; agent-inferred] Each entry's step reads only its own update, staged residual
    /// and carried remainder, and writes only its own: the entries run together
    /// (`hnn::realization`), and their results are taken into the carry and the budgeted
    /// carry afterwards, in entry order.
    pub(crate) fn deposit_all(
        &mut self,
        at: &mut BudgetedCarry,
        carrier: Carrier,
        entries: &mut [Rat],
        updates: &[Rat],
    ) {
        self.deposit_all_on(at, at.lattice, carrier, entries, updates);
    }

    fn deposit_all_on(
        &mut self, at: &mut BudgetedCarry, lattice: Lattice, carrier: Carrier,
        entries: &mut [Rat], updates: &[Rat],
    ) {
        let moving: Vec<(usize, Option<Staged>, Option<Rat>)> =
            (0..entries.len().min(updates.len()))
                .filter(|&index| !updates[index].is_zero())
                .map(|index| {
                    (
                        index,
                        at.staged.remove(&(carrier, index)),
                        self.0.remove(&index),
                    )
                })
                .collect();
        if moving.is_empty() {
            return;
        }
        at.moved = true;
        let precision = at.precision();
        let current: &[Rat] = entries;
        let carried: Vec<(usize, CarriedEntry)> = moving
            .into_par_iter()
            .map(|(index, staged, previous)| {
                (
                    index,
                    carried_entry(
                        &lattice,
                        precision,
                        carrier,
                        &current[index],
                        &updates[index],
                        staged,
                        previous,
                    ),
                )
            })
            .collect();
        for (index, step) in carried {
            self.adopt(at, carrier, index, &mut entries[index], step);
        }
    }

    /// Take one entry's carried step into the array, the carry and the budgeted carry.
    fn adopt(
        &mut self,
        at: &mut BudgetedCarry,
        carrier: Carrier,
        index: usize,
        entry: &mut Rat,
        step: CarriedEntry,
    ) {
        *entry = step.entry;
        if !step.remainder.is_zero() {
            self.0.insert(index, step.remainder);
        }
        if let Some(staged) = step.staged {
            at.staged.insert((carrier, index), staged);
        }
    }

    /// The remainder at an entry.
    pub(crate) fn at(&self, index: usize) -> Rat {
        self.0.get(&index).cloned().unwrap_or_else(Rat::zero)
    }

    fn bits(&self) -> u64 {
        self.0.values().map(bits).sum()
    }

    /// [definition; agent-inferred, October 11; the
    /// [forgetting record](../../../../research/records/2026-10-11_A_BUDGET_NEVER_STOPS_DEPOSITION_IT_FORGETS_PRECISION_AND_CONFIDENCE_AT_RETAINED_ADDRESSES.md)
    /// §2] **The precision below the fine lattice released**: each carried remainder `r` that does
    /// not lie on the fine lattice `2^(−L−k)ℤ` of the precision `k` is split there,
    /// `r = P·2^(−L−k) + e` at the nearest point (ties upward), and `P·2^(−L−k)` is carried while `e`
    /// is released, exactly, by entry. A remainder already on that lattice (every gamma-carried one,
    /// since `k` only grows with the clock) is left. The remainder lies in `[−u/2, u/2)`, so `P` lies
    /// in `[−2^(k−1), 2^(k−1)]`; at the upper end the point is taken one below (`|e|` then at most one
    /// fine unit), so the carried remainder stays in its cell and no lattice entry moves: every
    /// present reading, which reads the entries, is unchanged. Returns `(entry, e)` for each nonzero
    /// release. It is the exact remainder of the physical contact carriers (`carried_entry`) that has
    /// precision below the fine lattice. Under the same next update `Δ` its release changes that
    /// entry's applied coordinate by at most one lattice unit; it is reported, never a silent
    /// rounding.
    fn released_below(&mut self, lattice: &Lattice, precision: u32) -> Vec<(usize, Rat)> {
        let exponent = lattice.exponent + precision;
        let fine = Lattice::new(exponent);
        let edge = BigInt::one() << (precision.max(1) - 1) as usize;
        let mut released = Vec::new();
        for (index, remainder) in std::mem::take(&mut self.0) {
            let entry_profile = migration_profile::Span::begin("carry.entry", Some(index));
            if let Some(profile) = &entry_profile { profile.operand("before", index, remainder.numer().bits(), remainder.denom().bits()); }
            if dyadic_coordinate(&remainder, exponent).is_some() {
                self.0.insert(index, remainder);
                continue;
            }
            // div_rem already returns the canonical exact released part,
            // reduced by powers of two only. Recomputing r-kept would ask the
            // generic rational subtractor to normalize the old wide archive.
            let split_profile = migration_profile::Span::begin("carry.fine_div_rem", Some(index));
            let (mut point, mut release) = fine.div_rem(&remainder);
            drop(split_profile);
            if point >= edge {
                let clamp_profile = migration_profile::Span::begin("carry.positive_clamp", Some(index));
                let clamped = &edge - 1;
                let correction = Rat::new(&point - &clamped, fine.scale());
                release = crate::ratio::add_canonical(&release, &correction);
                point = clamped;
                drop(clamp_profile);
            }
            let kept = Rat::new(point, fine.scale());
            if let Some(profile) = &entry_profile {
                let check_profile = migration_profile::Span::begin("carry.exact_reconstruction", Some(index));
                let reconstructed = crate::ratio::add_canonical(&kept, &release);
                assert!(reconstructed.numer() == remainder.numer() && reconstructed.denom() == remainder.denom(), "migration split keeps its original exact signed operand");
                profile.operand("kept", index, kept.numer().bits(), kept.denom().bits());
                profile.operand("signed_release", index, release.numer().bits(), release.denom().bits());
                drop(check_profile);
            }
            if !kept.is_zero() {
                self.0.insert(index, kept);
            }
            if !release.is_zero() {
                released.push((index, release));
            }
        }
        released
    }
}

/// An entry's staged residual `e` and applied coordinate `q` within one deposit.
type Staged = (Rat, BigInt);

/// **One entry's carried step**, read alone: the entry moved by `q·2^(−L)`, the remainder `r` to
/// carry, and the residual and coordinate to stage (none when both are zero).
struct CarriedEntry {
    entry: Rat,
    remainder: Rat,
    staged: Option<Staged>,
}

/// **One entry's budgeted deposit** of a nonzero update ([`Carry::deposit`], Lean `carry`,
/// `carry_accounting`) at the lattice and precision of its locus's deposit, from the entry, the
/// residual and coordinate an earlier step of the same deposit staged there, and the remainder the
/// entry carries.
///
/// Contact factors and normalization use one exact coarse division instead, with no fine release.
/// For other carriers, [proved-derived] the two splits compose into one floor.
/// With `y = Δ + r_prev` and `k = k_m ≥ 1`,
/// the applied coordinate is `q = ⌊y·2^L + 1/2 + 2^(−k−1)⌋` (Lean
/// `HNN/LatticeDeposit.{quot_fine_eq_floor, step_coordinate_eq_floor}`). So `q` moves only where
/// `y` crosses `(z − 1/2)·2^(−L) − 2^(−L−k−1)`, half a fine unit below the boundary of one rounding
/// at the lattice.
fn carried_entry(
    lattice: &Lattice,
    precision: u32,
    carrier: Carrier,
    entry: &Rat,
    update: &Rat,
    staged: Option<Staged>,
    previous: Option<Rat>,
) -> CarriedEntry {
    let (staged, applied) = staged.unwrap_or_else(|| (Rat::zero(), BigInt::zero()));
    let previous = previous.unwrap_or_else(Rat::zero);
    if matches!(carrier, Carrier::Factor(_) | Carrier::FactorScale(_)) {
        // [definition; agent-inferred, October 7] No admitted-future kernel certifies dropping
        // a physical C/K/D direction or its normalization. Keep one exact contemporary
        // remainder in this same constitution. Its actual bits enter B_Theta before publication.
        let moving = crate::ratio::add_canonical(
            &crate::ratio::add_canonical(update, &staged), &previous);
        let (quotient, remainder) = lattice.div_rem(&moving);
        let entry = entry + Rat::new(quotient.clone(), lattice.scale());
        let applied = applied + quotient;
        return CarriedEntry {
            entry,
            remainder,
            staged: (!applied.is_zero()).then_some((Rat::zero(), applied)),
        };
    }
    let exponent = lattice.exponent + precision;
    // y = Δ + staged + r_prev. The carried remainder lies on the fine lattice of an earlier
    // clock, so it moves the fine point by its own coordinate and adds nothing to `e`.
    let mut moving = if staged.is_zero() {
        update.clone()
    } else {
        crate::ratio::add_canonical(update, &staged)
    };
    let carried = match dyadic_coordinate(&previous, exponent) {
        Some(coordinate) => coordinate,
        None => {
            moving = crate::ratio::add_canonical(&moving, &previous);
            BigInt::zero()
        }
    };
    let (point, residual) = Lattice::new(exponent).div_rem(&moving);
    let point = point + carried;
    // y_f = P·2^(−L−k): its coordinate at the lattice, nearest, ties upward.
    let (quotient, coordinate) = lattice.div_rem_coordinate(&point, precision);
    let remainder = Rat::new(coordinate, BigInt::one() << exponent as usize);
    let entry = entry + Rat::new(quotient.clone(), lattice.scale());
    let applied = applied + quotient;
    let staged = (!residual.is_zero() || !applied.is_zero()).then_some((residual, applied));
    CarriedEntry {
        entry,
        remainder,
        staged,
    }
}

/// The coordinate of `value` on `2^(−S)ℤ`, when it lies there (`None` otherwise).
fn dyadic_coordinate(value: &Rat, exponent: u32) -> Option<BigInt> {
    let denominator = value.denom();
    let twos = denominator.trailing_zeros().unwrap_or(0);
    (denominator.bits() == twos + 1 && twos <= u64::from(exponent))
        .then(|| value.numer() << (u64::from(exponent) - twos) as usize)
}

/// Carry a matrix update onto a lattice-valued matrix, refusing a mismatched shape.
fn carried_matrix(
    carry: &mut Carry,
    at: &mut BudgetedCarry,
    carrier: Carrier,
    matrix: &ExactRatMatrix,
    update: &ExactRatMatrix,
    what: &'static str,
) -> Result<ExactRatMatrix, HnnError> {
    if (update.rows(), update.columns()) != (matrix.rows(), matrix.columns()) {
        return Err(HnnError::Shape {
            what,
            expected: matrix.rows() * matrix.columns(),
            found: update.rows() * update.columns(),
        });
    }
    let mut entries = matrix.entries().to_vec();
    carry.deposit_all(at, carrier, &mut entries, update.entries());
    flat_matrix(matrix.rows(), matrix.columns(), entries)
}

fn flat_matrix(rows: usize, columns: usize, entries: Vec<Rat>) -> Result<ExactRatMatrix, HnnError> {
    let rows_vec: Vec<Vec<Rat>> = if columns == 0 {
        vec![Vec::new(); rows]
    } else {
        entries.chunks(columns).map(<[Rat]>::to_vec).collect()
    };
    Ok(ExactRatMatrix::shaped(rows, columns, rows_vec)?)
}

/// [definition] **The constitution's bits by carrier** (the budget's parts): the lattice entries
/// (maps, factors, statistics), their carried remainders, and the solved charts `X̂ ≈ H⁻¹` of the
/// carried Grams at their lattices, with their certificates; each value counted by its numerator's
/// and denominator's bits.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CarrierBits {
    pub entries: u64,
    pub remainders: u64,
    pub solved: u64,
}

impl CarrierBits {
    pub fn total(&self) -> u64 {
        self.entries + self.remainders + self.solved
    }

    fn add(&mut self, other: CarrierBits) {
        self.entries += other.entries;
        self.remainders += other.remainders;
        self.solved += other.solved;
    }
}

// -------------------------------------------------------------------------------------------
// loci

/// [definition] **A locus of the constitution**, as the collapse and the budget name it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Locus {
    /// Ring `g`'s element: `W_s`, the slices, `W_c` (edge `g → g`).
    Element(usize),
    /// Ring `g`'s junction: `Y_g` (edges `g → g`, `g → h`), declared.
    Junction(usize),
    /// Contact `a`'s channel: `c_a`, `b_a`, `F_a` and its matchings.
    Channel(usize),
    /// Contact `a`'s conductance `G_a`: `Y_a`, `β_a` and the pair geometry, declared.
    Conductance(usize),
    /// Ring `g`'s source ports `E_g`, `E_g^(δ)`, `I_g`.
    SourcePort(usize),
    /// Ring `g`'s standing `q_g`.
    Standing(usize),
    /// Ring `g`'s loaded resonator's declared squared gains `(C,K,D,pump[,beta])`.
    Resonator(usize),
    /// Ring `g`'s receiving map `R`.
    ReceivingMap(usize),
}

impl Locus {
    /// **The design's operator-entry count** of a locus: an element's `n_g²`, a channel's `3k_a²`
    /// (its `C`, `K`, `D`), four scalar resonator gains, and zero for the other loci (design (a),
    /// retention item 3, the count the retired `release.py` reported:
    /// [`d4596102`](https://github.com/brandonrdug/holonics/blob/d4596102/research/notebook/hnn_design/release.py)).
    pub fn entries(&self, field: &Field) -> usize {
        match *self {
            Locus::Element(ring) => field.ring(ring).width().pow(2),
            Locus::Resonator(_) => 4,
            Locus::Channel(contact) => 3 * field.contact(contact).width().pow(2),
            _ => 0,
        }
    }
}

// -------------------------------------------------------------------------------------------
// steps

// -------------------------------------------------------------------------------------------
// the solved chart

/// `⌈log₂ x⌉` for `x ≥ 1` (`0` at `x ≤ 1`).
fn ceil_log2(x: u128) -> u32 {
    if x <= 1 {
        0
    } else {
        128 - (x - 1).leading_zeros()
    }
}

/// The existing finite prior-grid scope, retained for prior movement and its saved-state guard.
/// Host Gram/chart/residual integer decoders are not bounded by this primitive-frame constant.
pub(crate) const RESIDUAL_SHIFT: u32 = 125;

/// [definition; agent-inferred] **The chart rule of a normal law's locus** (the lattice word; Lean
/// `HNN/LatticeWord.{prox_chart_certificate, rounded_refinement_certificate_left,
/// roundedIter_certificate}`), declared from the locus's carrier lattice `L_ℓ` and the finest
/// admitted receiver grain `L_R`, as `L_ℓ` is from `L_R` and `X_ℓ`:
///
/// ```text
/// target     δ_ℓ = 2^(−D_ℓ) ,   D_ℓ = 2L_ℓ + 1 − ⌊log₂ L_R⌋        (so δ_ℓ ≤ L_R·2^(−2L_ℓ−1))
/// lattice    L_s = D_ℓ + ⌈log₂ n⌉ + ⌈log₂ ‖H'‖∞⌉ + 2                (n the Gram's width)
/// ```
///
/// **Why the target.** At an executed chart `X̂` of the carried successor Gram `H'`, the map step
/// `ΔW = γ Σ w g fᵀX̂` leaves the prox identity `(W + ΔW)H' = WH' + γG` (`G = Σ w g fᵀ`) with the
/// released residual `ρ = γG(1 − X̂H')` (`prox_chart_residual`, summed over the returns that
/// reached the locus), `‖ρ‖∞ ≤ ‖γG‖∞ δ` (`prox_chart_certificate`). The map differs from the exact
/// prox step's by `−ρH'⁻¹`, so a read at an operand `x` moves by
/// `|ρ_i H'⁻¹ x| ≤ ‖ρ_i‖₂‖x‖₂/λ_min(H') ≤ ‖ρ‖∞‖x‖₁/c`, with `c = 1 − 1/(2L_R)` the carried Gram's
/// margin (`carried_gram_posDef_rule`; the bound is
/// `HNN/LatticeWord.{chart_release_read, carried_chart_release_read}`).
/// One return of a unit-scale covector (`‖wηg‖∞ ≤ 1`, the lattice rule's assumption, which the
/// certified step enforces) and a feature
/// `‖f‖₁ ≤ X_ℓ` read at an operand `‖x‖₁ ≤ X_ℓ` therefore moves by at most `X_ℓ²δ/c`; the lattice
/// rule's `2L_R X_ℓ ≤ 2^(L_ℓ)` makes that at most `2^(2L_ℓ)δ/(2L_R(2L_R − 1)) ≤ 1/(4L_R)` at
/// `δ ≤ δ_ℓ`: the chart's release moves a read by no more than a carried remainder does
/// (`remainder_below_grain`), below the receiver's grain. Each deposit reports the bound its own
/// returns reach ([`ChartReading::read`]), so the unit-scale assumption is measured, as the lattice
/// rule's is.
///
/// **Why the lattice.** A rounded refinement that forms the whole product adds to the certificate
/// the chart's rounding `‖ΔH'‖∞ ≤ n·2^(−L_s)/2·‖H'‖∞` and the residual's rounding at the chart's
/// lattice, `‖(R̃ − R)X̂H'‖∞ ≤ n·2^(−L_s)/2·(1 + δ)` (`rounded_residual_refinement_certificate_left`);
/// together at most `2n·2^(−L_s)‖H'‖∞ ≤ δ_ℓ/2`, so from any certificate at most `δ_ℓ` every rounded
/// refinement stays at most `δ_ℓ` (`roundedIter_certificate` at `c = δ_ℓ ≤ 1/2`), and from above it
/// the certificates fall to the fixed point near `δ_ℓ/2`. The executed step forms the upper
/// triangle and mirrors it (`refined`), which carries the residual's rounding transposed through
/// `X̂`, where `X̂H' ≈ 1` no longer absorbs it: `‖1 − X''H'‖∞ ≤ δ² + n·2^(−L_s)/2·(1 + 2‖X̂‖∞)‖H'‖∞`
/// (`solved_refinement_certificate`), and the certificate stays at most `δ_ℓ` when twice that
/// rounding term is (`solved_refinement_stays`). The rule counts `n` and `‖H'‖∞` but not `‖X̂‖∞`.
/// [open] (#62) the lattice owes `⌈log₂(1 + 2‖X̂‖∞)⌉` more bits, or the step owes the whole product.
/// Every certificate is computed exactly, so a refinement the lattice does not carry restarts cold
/// and, short of `δ_ℓ` within the rule's count, is refused
/// ([`ExactLinearError::InverseCertificateFailure`]); no chart above `δ_ℓ` is released. The Gram's
/// own norm is read at each deposit, as the clock's Elias-gamma length is. [agent-inferred,
/// October 15] The formula is a sufficient search horizon, not a retained precision requirement.
/// Actual preparation starts on the current grid, refines after failed certificates, then tests
/// directly rounded coarser grids against the SAME actual Gram and target. Every accepted codec
/// change reports `X_fine = X_coarse + Delta_X`; the executed normal step uses the new chart and
/// reports its own prox/read residual. This is a declared numerical policy, not equality of
/// arbitrary future learning. Confidence forgetting separately changes the actual Gram
/// ([`SolvedChart::reduced`]); a numerical coarsening does not perform that material action.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChartRule {
    lattice: Lattice,
    grain: u128,
}

impl ChartRule {
    /// At a locus's carrier lattice and the finest admitted receiver grain `L_R ≥ 1`.
    pub fn new(lattice: Lattice, grain: u128) -> Self {
        Self {
            lattice,
            grain: grain.max(1),
        }
    }

    /// `L_ℓ`'s lattice.
    pub fn lattice(&self) -> Lattice {
        self.lattice
    }

    /// `L_R`.
    pub fn grain(&self) -> u128 {
        self.grain
    }

    /// `D_ℓ = 2L_ℓ + 1 − ⌊log₂ L_R⌋` (at least 1).
    pub fn target_exponent(&self) -> u32 {
        (2 * self.lattice.exponent() + 1)
            .saturating_sub(self.grain.ilog2())
            .max(1)
    }

    /// `δ_ℓ = 2^(−D_ℓ)`.
    pub fn target(&self) -> Rat {
        Lattice::new(self.target_exponent()).unit()
    }

    /// `L_s = D_ℓ + ⌈log₂ n⌉ + ⌈log₂ ‖H'‖∞⌉ + 2` for a Gram of width `n` whose norm has
    /// `⌈log₂ ‖H'‖∞⌉ = norm`.
    pub fn exponent(&self, width: usize, norm: u32) -> u32 {
        self.target_exponent() + ceil_log2(width as u128) + norm + 2
    }

    /// **The most a released prox residual of norm `‖ρ‖∞ ≤ released` moves a read** at an operand
    /// of ℓ1 norm `X_ℓ ≤ 2^(L_ℓ)/(2L_R)`: `released · X_ℓ/c ≤ released · 2^(L_ℓ)/(2L_R − 1)`.
    pub fn read(&self, released: &Rat) -> Rat {
        released * Rat::new(self.lattice.scale(), BigInt::from(self.grain) * 2 - 1)
    }

    /// The quantitative premise of `read` and the cold refinement count:
    /// `H >= c I`, with `c = 1 - 1/(2 L_R)`. A positive Gram or a certified
    /// inverse alone does not supply this margin. Read the actual rounded `H`
    /// that the chart will invert; equality at the margin is admitted.
    fn admit_gram_margin(&self, gram: &[Vec<Rat>]) -> Result<(), HnnError> {
        let refused = || HnnError::Unadmitted {
            reason: "a solved Gram at its ChartRule read margin",
        };
        let n = gram.len();
        if gram.iter().any(|row| row.len() != n) {
            return Err(refused());
        }
        let margin = Rat::one() - Rat::new(BigInt::one(), BigInt::from(self.grain) * 2);
        let mut difference = gram.to_vec();
        for (i, row) in difference.iter_mut().enumerate() {
            row[i] -= &margin;
        }
        let form = SymmetricForm::from_rows(difference).map_err(|_| refused())?;
        if inertia(&form).negative != 0 {
            return Err(refused());
        }
        Ok(())
    }

    /// **The refinements one phase may take**: from the scaled identity `2^(−a)I`,
    /// `a = ⌈log₂ ‖H'‖∞⌉`, the residual `1 − 2^(−a)H'` has spectrum in `[0, 1 − 2^(−a)c]`, and
    /// `k` refinements raise it to the `2^k`-th power (`newton_schulz_iter_left`); its row
    /// certificate is at most `√n` times its spectral radius, so
    /// `a + ⌈log₂(D_ℓ + ⌈log₂ n⌉ + 2)⌉ + 4` refinements reach `δ_ℓ` with the rounding's margin.
    fn refinements(&self, width: usize, norm: u32) -> u32 {
        let depth = u128::from(self.target_exponent() + ceil_log2(width as u128) + 2);
        norm + ceil_log2(depth) + 4
    }
}

/// [definition; agent-inferred] **The solved chart** `X̂ ≈ H⁻¹` of a normal law's carried Gram
/// (the lattice word; Lean `HNN/LatticeWord`): a symmetric lattice matrix on `2^(−L_s)ℤ` with its certified
/// left residual `δ = ‖1 − X̂H‖∞`, computed exactly. The Gram is its prior `2^k I` off its
/// **support** (the rows where a deposit moved it: `H = 2^k I + Σ w f fᵀ` moves only rows some
/// feature reached), and the chart is `2^(−k) I` there, exact on its lattice (`L_s ≥ k`); the chart
/// is carried on the support as exact host integer coordinates with their dyadic decoder and
/// counted reduced-ratio bits. A wide coordinate composes integer limbs; it does not widen the
/// physical `ChartWords` primitive or change the chart's decoded matrix. Every product is exact.
/// The founding chart is exact: `H_0 = 2^k I`,
/// `X̂ = 2^(−k) I`, `δ = 0` ([`SolvedChart::founded`]; `k = 0` is [`SolvedChart::identity`], every
/// law's but a receiving map's declared otherwise, `ReceiverDeclaration::receiving_prior`, and a
/// located prior's chart re-founded at each moved `k`, [`SolvedChart::moved`]).
///
/// A deposit ([`SolvedChart::deposited`]) moves the Gram to `H' = H + Σ w f fᵀ` (carried) and the
/// chart in three stages, each on the successor's lattice:
///
/// ```text
/// warm start   X₀ = X̂ − X̂F(Ω⁻¹ + FᵀX̂F)⁻¹FᵀX̂      the returns F that reached the locus, Ω = diag(w), one rank-one step each, rounded
///              1 − X₀(H + FΩFᵀ) = (1 − X̂FS⁻¹Fᵀ)(1 − X̂H)                                              (exact identity)
/// certificate  δ = ‖1 − X₀H'‖∞                      exact, from integer products
/// refinement   X ← round((2 − XH')X) = round(X + R X) ,  R = 1 − XH'     until δ ≤ δ_ℓ ;  1 − X'H' = R² − (rounding)H'
/// ```
///
/// [agent-inferred] The previous chart alone is not a warm start: after a deposit it has residual
/// `(1 − X̂H) − X̂ΔH` (`warm_start_residual`), whose certificate `δ + ‖ΔH‖∞‖X̂‖∞`
/// (`warm_start_certificate`) passes 1 whenever a return's feature is large (`‖f fᵀ‖∞` up to
/// `X_ℓ²`), and the exact residual `−H⁻¹ΔH` then has spectral radius above 1, where Newton–Schulz
/// diverges. The rank-one steps of the returns that reached the locus (Sherman–Morrison, read at
/// the chart's lattice) carry the residual instead: with `S = Ω⁻¹ + FᵀX̂F` the identity above holds
/// in any ring (it expands to `X̂F[Ω − S⁻¹(Ω⁻¹ + FᵀX̂F)Ω]Fᵀ = 0`), so an exact chart stays exact and
/// a certified one keeps its residual up to `1 − X̂FS⁻¹Fᵀ` (near `H'⁻¹H`):
/// `HNN/LatticeWord.{warm_start_window, warm_start_window_exact, warm_start_window_certificate}`,
/// with the inverses as left inverses.
/// Nothing rests on it, since the certificate is computed exactly afterwards.
/// When the warm start's certificate is not below 1, or a refinement does not lower it, the chart
/// restarts from the scaled identity `2^(−a)I`, whose residual is contracting (spectrum in `[0, 1)`).
/// A refinement that does not reach `δ_ℓ` within the rule's count is refused. Sherman–Morrison and the
/// exact inversion are retired as solves: the rank-one steps are only the warm start.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SolvedChart {
    /// `L_s`: every entry lies on `2^(−L_s)ℤ`, and `L_s ≥ k`.
    exponent: u32,
    /// `k`: the Gram is `2^k I` off its support and the chart `2^(−k) I` there.
    scale: u32,
    /// The Gram's support `S`, ascending; off it the chart is `2^(−k) I`.
    support: Vec<usize>,
    /// The chart on `S × S` as integer coordinates at `2^(−L_s)`, row-major and symmetric.
    block: Vec<BigInt>,
    /// `δ = ‖1 − X̂H‖∞`, exact.
    certificate: Rat,
}

/// What one deposit's refinement of a chart read: the warm start's certificate, the refinements
/// taken, whether it restarted from the scaled identity, the reduced certified residual's bits,
/// and the certification/refinement integer workspace (including their simultaneous old/new
/// arrays). A missing certificate denotes an invalid operand extent, not a wide host product.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Refinement {
    warm: Option<Rat>,
    refinements: u32,
    cold: bool,
    residual_bits: u64,
    residual_workspace_bits: u64,
    precision: ChartPrecisionReading,
}

mod chart_precision;
pub use chart_precision::ChartPrecisionReading;

/// A carried Gram read on its support (the rows that leave its prior `2^k I`): the support, the
/// finest dyadic exponent `e_H` of its entries there, their integer coordinates at `2^(−e_H)`
/// (row-major), and `⌈log₂ ‖H‖∞⌉` over the support's rows (0 at most 1).
struct GramBlock {
    support: Vec<usize>,
    exponent: u32,
    coordinates: Vec<BigInt>,
    norm: u32,
}

impl GramBlock {
    /// Read a carried Gram (every entry on a dyadic lattice) against its prior's diagonal `prior`,
    /// refusing an entry off every dyadic lattice (a Gram that is not carried has no chart).
    /// These are host input coordinates. A fine
    /// common denominator changes their representation, without changing the decoded Gram.
    fn of(gram: &[Vec<Rat>], prior: &Rat) -> Result<Self, HnnError> {
        let support: Vec<usize> = (0..gram.len())
            .filter(|&i| {
                gram[i].iter().enumerate().any(
                    |(j, x)| {
                        if i == j { x != prior } else { !x.is_zero() }
                    },
                )
            })
            .collect();
        let s = support.len();
        let mut exponent = 0u32;
        for &i in &support {
            for &j in &support {
                let denominator = gram[i][j].denom();
                let twos = denominator.trailing_zeros().unwrap_or(0);
                if denominator.bits() != twos + 1 {
                    return Err(ExactLinearError::InverseCertificateFailure.into());
                }
                exponent = exponent.max(
                    u32::try_from(twos).map_err(|_| ExactLinearError::ExtentOverflow)?,
                );
            }
        }
        let mut coordinates = Vec::with_capacity(s * s);
        let mut widest = BigInt::one() << exponent as usize;
        for &i in &support {
            let mut row = BigInt::zero();
            for &j in &support {
                let value = &gram[i][j];
                let twos = value.denom().trailing_zeros().unwrap_or(0) as u32;
                let coordinate = value.numer() << (exponent - twos) as usize;
                row += coordinate.abs();
                coordinates.push(coordinate);
            }
            widest = widest.max(row);
        }
        let ceiling = if widest <= BigInt::one() {
            0
        } else {
            u32::try_from((&widest - BigInt::one()).bits())
                .map_err(|_| ExactLinearError::ExtentOverflow)?
        };
        let norm = ceiling.saturating_sub(exponent);
        Ok(Self {
            support,
            exponent,
            coordinates,
            norm,
        })
    }
}

/// One row of an integer product, exact: in the `i128` carrier while every partial sum fits it,
/// otherwise in bounded-bit integers (the row's bits are at most the operands' plus `⌈log₂ s⌉`).
enum ProductRow {
    Narrow(Vec<i128>),
    Wide(Vec<BigInt>),
}

impl ProductRow {
    /// Row `row · B` of an `s × s` row-major `B`.
    fn of(row: &[i128], matrix: &[i128], s: usize) -> Self {
        let mut sums = vec![0i128; s];
        let narrow = 'narrow: {
            for (k, &left) in row.iter().enumerate() {
                if left == 0 {
                    continue;
                }
                for (sum, &right) in sums.iter_mut().zip(&matrix[k * s..(k + 1) * s]) {
                    match left
                        .checked_mul(right)
                        .and_then(|term| sum.checked_add(term))
                    {
                        Some(value) => *sum = value,
                        None => break 'narrow false,
                    }
                }
            }
            true
        };
        if narrow {
            return ProductRow::Narrow(sums);
        }
        let mut sums = vec![BigInt::zero(); s];
        for (k, &left) in row.iter().enumerate() {
            if left == 0 {
                continue;
            }
            let left = BigInt::from(left);
            for (sum, &right) in sums.iter_mut().zip(&matrix[k * s..(k + 1) * s]) {
                if right != 0 {
                    *sum += &left * right;
                }
            }
        }
        ProductRow::Wide(sums)
    }

    /// The same product for host residual coordinates. Use the primitive path where its inputs
    /// fit, otherwise form the exact integer row before any rounding or retained-carrier check.
    fn of_wide(row: &[BigInt], matrix: &[BigInt], s: usize) -> Self {
        if let (Some(left), Some(right)) = (
            row.iter().map(BigInt::to_i128).collect::<Option<Vec<_>>>(),
            matrix.iter().map(BigInt::to_i128).collect::<Option<Vec<_>>>(),
        ) {
            return Self::of(&left, &right, s);
        }
        let mut sums = vec![BigInt::zero(); s];
        for (k, left) in row.iter().enumerate() {
            if left.is_zero() {
                continue;
            }
            for (sum, right) in sums.iter_mut().zip(&matrix[k * s..(k + 1) * s]) {
                if !right.is_zero() {
                    *sum += left * right;
                }
            }
        }
        Self::Wide(sums)
    }

    /// Entry `j` at the nearest point of `2^(−k)` coarser, ties upward, with its exact host decoder.
    fn nearest(&self, j: usize, k: u32) -> BigInt {
        match self {
            ProductRow::Narrow(sums) => nearest_shift_wide(&BigInt::from(sums[j]), k),
            ProductRow::Wide(sums) => nearest_shift_wide(&sums[j], k),
        }
    }
}

/// `x·2^(−k)` at its nearest integer, ties upward (Lean `quot` at a coordinate).
#[cfg(test)]
fn nearest_shift(x: i128, k: u32) -> Option<i128> {
    if k == 0 {
        return Some(x);
    }
    if k < 127
        && let Some(sum) = x.checked_add(1i128 << (k - 1))
    {
        return Some(sum >> k);
    }
    nearest_shift_wide(&BigInt::from(x), k).to_i128()
}

/// `x·2^(−k)` at its nearest integer, ties upward, in bounded-bit integers.
fn nearest_shift_wide(x: &BigInt, k: u32) -> BigInt {
    if k == 0 {
        return x.clone();
    }
    (x + (BigInt::one() << (k - 1) as usize)) >> k as usize
}

/// `numerator / denominator` at its nearest integer, ties upward (`denominator > 0`).
fn nearest_quotient(numerator: &BigInt, denominator: &BigInt) -> BigInt {
    let top: BigInt = (numerator << 1usize) + denominator;
    let bottom: BigInt = denominator << 1usize;
    let (mut quotient, residue) = (&top / &bottom, &top % &bottom);
    if residue.is_negative() {
        quotient -= 1;
    }
    quotient
}

/// A symmetric `s × s` block from its upper-triangle rows (row `i` holds columns `i..s`).
fn mirrored(s: usize, upper: Vec<Vec<BigInt>>) -> Vec<BigInt> {
    let mut block = vec![BigInt::zero(); s * s];
    for (i, row) in upper.into_iter().enumerate() {
        for (offset, value) in row.into_iter().enumerate() {
            let j = i + offset;
            block[i * s + j] = value.clone();
            block[j * s + i] = value;
        }
    }
    block
}

/// Signed integer payload bits (including zero and sign); allocation headers are separate.
fn integer_payload_bits(value: &BigInt) -> u64 {
    value.bits().max(1) + 1
}

/// **The certified residual** of a retained chart `Q / 2^L` against the host Gram `G / 2^e`:
/// `P = 2^(L+e) I - QG`, `delta = max_i sum_j |P_ij| / 2^(L+e)` exactly. The common exponent is
/// an input decoder, not a retained coefficient width. Products, sums and residuals therefore use
/// exact host integers, as do retained host coefficients with the same dyadic decoder. Parallel rows
/// read shared operands and write disjoint residuals. Shape disagreement returns `None`.
///
/// The last result is a conservative simultaneous integer-payload workspace bound from the ACTUAL
/// operand bit widths: input Gram/chart, common power, all residuals and parallel row product,
/// accumulation, subtraction and absolute-sum temporaries. It is not heap/RSS or warm-start cost.
fn certified(
    block: &[BigInt],
    gram: &[BigInt],
    s: usize,
    shift: u32,
) -> Option<(Vec<BigInt>, Rat, u64)> {
    let extent = s.checked_mul(s)?;
    if block.len() != extent || gram.len() != extent {
        return None;
    }
    let products = (0..extent).into_par_iter().map(|at| {
        let (i,j) = (at / s, at % s);
        (0..s).map(|k| &block[i*s+k] * &gram[k*s+j]).sum()
    }).collect::<Vec<BigInt>>();
    certified_product(block, gram, s, shift, &products)
}

// Same exact P, norm and conservative native workspace, from a realized QH.
fn certified_product(block: &[BigInt], gram: &[BigInt], s: usize, shift: u32,
    products: &[BigInt]) -> Option<(Vec<BigInt>, Rat, u64)> {
    let extent = s.checked_mul(s)?;
    if block.len() != extent || gram.len() != extent || products.len() != extent { return None; }
    let one = BigInt::one() << shift as usize;
    let rows: Vec<(Vec<BigInt>, BigInt)> = (0..s)
        .into_par_iter()
        .map(|i| {
            let mut row = Vec::with_capacity(s);
            let mut sum = BigInt::zero();
            for j in 0..s {
                let product = &products[i * s + j];
                let value = if i == j { &one - product } else { -product };
                sum += value.abs();
                row.push(value);
            }
            (row, sum)
        })
        .collect();
    let mut residual = Vec::with_capacity(extent);
    let mut widest = BigInt::zero();
    for (row, sum) in rows {
        widest = widest.max(sum);
        residual.extend(row);
    }
    Some((residual, Rat::new(widest, one), certificate_workspace(block,gram,s,shift)))
}

fn certificate_workspace(block: &[BigInt], gram: &[BigInt], s: usize, shift: u32) -> u64 {
    let extent=s*s;
    let one=BigInt::one()<<shift as usize;
    let q_bits = block.iter().map(integer_payload_bits).max().unwrap_or(2);
    let g_bits = gram.iter().map(integer_payload_bits).max().unwrap_or(2);
    let add_bits = u64::from(ceil_log2(s as u128));
    let product_bits = q_bits + g_bits + add_bits + 1;
    let residual_width = product_bits.max(u64::from(shift) + 2) + 1;
    let row_sum_bits = residual_width + add_bits + 1;
    let inputs: u64 = gram.iter().map(integer_payload_bits).sum::<u64>()
        + block.iter().map(integer_payload_bits).sum::<u64>()
        + integer_payload_bits(&one);
     inputs + extent as u64 * (residual_width + product_bits)
        + s as u64 * (4 * product_bits + 3 * residual_width + 3 * row_sum_bits)
        + 2 * row_sum_bits
}

/// **One rounded Newton–Schulz refinement, left form** (Lean `nsStep`, `newton_schulz_left`,
/// `solvedRefine`, `solved_refinement_certificate`): `X' = round(X + R̃X)` on `2^(−L_s)ℤ`, with `R̃`
/// the certified residual `P·2^(−L_s−e_H)` read at the chart's lattice. `X + RX = (2 − XH)X` is
/// symmetric for a symmetric `X` and `H`, so the upper triangle is formed and mirrored; `R̃X` is not,
/// and the mirror carries the residual's rounding transposed (`ChartRule`, "Why the lattice"). The
/// rows run together. `None` on an incomplete matrix extent.
fn refined(
    block: &[BigInt],
    residual: &[BigInt],
    s: usize,
    gram_exponent: u32,
    exponent: u32,
) -> Option<(Vec<BigInt>, u64)> {
    if block.len() != s.checked_mul(s)? || residual.len() != block.len() {
        return None;
    }
    let rounded: Vec<BigInt> = residual
        .iter()
        .map(|p| nearest_shift_wide(p, gram_exponent))
        .collect();
    let upper: Vec<Vec<BigInt>> = (0..s)
        .into_par_iter()
        .map(|i| {
            let product = ProductRow::of_wide(&rounded[i * s..(i + 1) * s], block, s);
            (i..s)
                .map(|j| &block[i * s + j] + product.nearest(j, exponent))
                .collect()
        })
        .collect();
    let q_bits = block.iter().map(integer_payload_bits).max().unwrap_or(2);
    let r_bits = rounded.iter().map(integer_payload_bits).max().unwrap_or(2);
    let product_bits = q_bits + r_bits + u64::from(ceil_log2(s as u128)) + 1;
    let inputs = residual.iter().chain(&rounded).map(integer_payload_bits).sum::<u64>()
        + block.iter().map(integer_payload_bits).sum::<u64>();
    // Include the optional narrow-input copy, both mirrored/output blocks, every parallel product
    // row and the unreduced product/accumulator/rounding/quotient/addition temporaries.
    let output_bits = q_bits.max(product_bits) + 1;
    let workspace = inputs + block.len() as u64 * (2 * output_bits + product_bits)
        + (s as u64 + 1) * block.len() as u64 * 129
        + s as u64 * (7 * product_bits + 2 * u64::from(exponent) + 4);
    Some((mirrored(s, upper), workspace))
}

/// **The warm start's rank-one steps** at the chart's lattice (Sherman–Morrison): for each return
/// `(w, f)`, with `f̃` the feature at `2^(−L_s)` and `v = X̂f̃` rounded there,
/// `X̂ ← X̂ − w v vᵀ/(1 + w f̃ᵀv)`, each entry at its nearest lattice point (upper triangle, mirrored).
/// A step whose denominator is not positive is skipped (the certificate then decides). The rows of
/// each step run together.
fn corrected(
    mut block: Vec<BigInt>,
    s: usize,
    exponent: u32,
    features: &[(&Rat, Vec<BigInt>)],
) -> Result<Vec<BigInt>, HnnError> {
    let shift = exponent as usize;
    for (weight, feature) in features {
        let reach: Vec<BigInt> = (0..s)
            .into_par_iter()
            .map(|i| {
                let mut sum = BigInt::zero();
                for (k, value) in feature.iter().enumerate() {
                    let c = &block[i * s + k];
                    if !c.is_zero() && !value.is_zero() {
                        sum += value * c;
                    }
                }
                nearest_shift_wide(&sum, exponent)
            })
            .collect();
        let energy: BigInt = feature.iter().zip(&reach).map(|(f, v)| f * v).sum();
        let denominator: BigInt = (weight.denom() << (2 * shift)) + weight.numer() * &energy;
        if !denominator.is_positive() {
            continue;
        }
        let scaled: Vec<BigInt> = reach
            .iter()
            .map(|v| (weight.numer() * v) << shift)
            .collect();
        let current = &block;
        let upper: Vec<Vec<BigInt>> = (0..s)
            .into_par_iter()
            .map(|i| {
                (i..s)
                    .map(|j| {
                        let step = nearest_quotient(&(&scaled[i] * &reach[j]), &denominator);
                        &current[i * s + j] - step
                    })
                    .collect()
            })
            .collect();
        block = mirrored(s, upper);
    }
    Ok(block)
}

/// The bits of a residual's nonzero entries `P·2^(−shift)`, each as a reduced ratio.
fn residual_bits(residual: &[BigInt], shift: u32) -> u64 {
    residual
        .iter()
        .filter(|p| !p.is_zero())
        .map(|p| {
            let twos = p.trailing_zeros().unwrap_or(0).min(u64::from(shift));
            (p >> twos as usize).bits() + u64::from(shift) - twos + 1
        })
        .sum()
}

/// The bits of the lattice value `c·2^(−L)` as a reduced ratio (numerator and denominator), as
/// [`bits`] counts it.
fn lattice_bits(c: &BigInt, exponent: u32) -> u64 {
    if c.is_zero() { return 1; }
    let twos = c.trailing_zeros().unwrap_or(0).min(u64::from(exponent));
    (c >> twos as usize).bits() + u64::from(exponent) - twos + 1
}

impl SolvedChart {
    /// **The founding chart**: `H_0 = I`, so `X̂ = I` exactly, `δ = 0`.
    pub fn identity() -> Self {
        Self {
            exponent: 0,
            scale: 0,
            support: Vec::new(),
            block: Vec::new(),
            certificate: Rat::zero(),
        }
    }

    /// **The founding chart at a scaled prior**: `H_0 = 2^k I`, so `X̂ = 2^(−k) I` exactly on
    /// `2^(−k)ℤ` (`L_s = k`), `δ = 0`. At `k = 0` it is [`SolvedChart::identity`].
    pub fn founded(scale: u32) -> Self {
        Self {
            exponent: scale,
            scale,
            ..Self::identity()
        }
    }

    /// `k`: the Gram's prior `2^k I`, which holds off the support.
    pub fn scale(&self) -> u32 {
        self.scale
    }

    /// The Gram's diagonal off the support, `2^k`.
    fn prior(&self) -> Rat {
        Rat::from_integer(BigInt::one() << self.scale as usize)
    }

    /// The chart's diagonal off the support, `2^(−k)`.
    fn off_support(&self) -> Rat {
        Rat::new(BigInt::one(), BigInt::one() << self.scale as usize)
    }

    /// `L_s`.
    pub fn exponent(&self) -> u32 {
        self.exponent
    }

    /// `δ = ‖1 − X̂H‖∞`, exact.
    pub fn certificate(&self) -> &Rat {
        &self.certificate
    }

    /// The Gram's support the chart is carried on.
    pub fn support(&self) -> &[usize] {
        &self.support
    }

    /// The chart as rows of width `n`.
    pub fn dense(&self, n: usize) -> Vec<Vec<Rat>> {
        let diagonal = self.off_support();
        let mut rows: Vec<Vec<Rat>> = (0..n)
            .map(|i| {
                let mut row = vec![Rat::zero(); n];
                row[i] = diagonal.clone();
                row
            })
            .collect();
        let (s, scale) = (self.support.len(), BigInt::one() << self.exponent as usize);
        for (a, &i) in self.support.iter().enumerate() {
            for (b, &j) in self.support.iter().enumerate() {
                rows[i][j] = Rat::new(self.block[a * s + b].clone(), scale.clone());
            }
        }
        rows
    }

    /// Its bits at its lattice as a matrix of width `n`, each entry a reduced ratio as [`bits`]
    /// counts the other carriers (off the support: `2^(−k)` on the diagonal, `0` elsewhere), with
    /// the certificate's.
    fn bits(&self, n: usize) -> u64 {
        let s = self.support.len();
        let outside = (n * n - s * s - (n - s)) as u64 + (n - s) as u64 * bits(&self.off_support());
        let block: u64 = self
            .block
            .iter()
            .map(|c| lattice_bits(c, self.exponent))
            .sum();
        outside + block + bits(&self.certificate)
    }

    /// **The reach `X̂f`** of a feature in the integral chart (`F / d`), in the integral chart
    /// (`over d·2^(L_s)`): `2^(−k) f` off the support.
    fn reach(&self, (values, denominator): &Chart) -> Chart {
        let shift = self.exponent as usize;
        let off = (self.exponent - self.scale) as usize;
        let mut reach: Vec<BigInt> = values.iter().map(|value| value << off).collect();
        let s = self.support.len();
        for (a, &i) in self.support.iter().enumerate() {
            let mut sum = BigInt::zero();
            for (b, &k) in self.support.iter().enumerate() {
                let c = &self.block[a * s + b];
                if !c.is_zero() && !values[k].is_zero() {
                    sum += &values[k] * c;
                }
            }
            reach[i] = sum;
        }
        (reach, denominator << shift)
    }

    /// The chart carried onto another support at a lattice at least as fine: an entry both
    /// supports hold moves by `2^(L − L_s)` exactly, and an index the chart did not hold enters as the
    /// prior's chart `2^(−k)` on the diagonal.
    fn carried_to(&self, support: &[usize], exponent: u32) -> Result<Vec<BigInt>, HnnError> {
        let s = support.len();
        let shift = exponent
            .checked_sub(self.exponent)
            .ok_or(ExactLinearError::ExtentOverflow)?;
        let held: BTreeMap<usize, usize> = self
            .support
            .iter()
            .enumerate()
            .map(|(a, &i)| (i, a))
            .collect();
        let width = self.support.len();
        let mut block = vec![BigInt::zero(); s * s];
        for (a, i) in support.iter().enumerate() {
            for (b, j) in support.iter().enumerate() {
                let value = match (held.get(i), held.get(j)) {
                    (Some(&p), Some(&q)) => &self.block[p * width + q] << shift as usize,
                    _ if a == b => BigInt::one() << (exponent - self.scale) as usize,
                    _ => BigInt::zero(),
                };
                block[a * s + b] = value;
            }
        }
        Ok(block)
    }

    /// The same chart on a requested grid. Finer transport is lossless; a coarser warm start
    /// rounds with its signed residual, then owes a fresh certificate before it can be used.
    fn on_grid(&self, support: &[usize], exponent: u32) -> Result<Vec<BigInt>, HnnError> {
        if exponent >= self.exponent {
            return self.carried_to(support, exponent);
        }
        let shift = self.exponent - exponent;
        Ok(self.carried_to(support, self.exponent)?.iter()
            .map(|q| nearest_shift_wide(q, shift)).collect())
    }

    /// **The successor's chart** (the type's header): the Gram `gram` is the carried successor, and
    /// `features` the returns `(w, f)` that reached the locus, in the integral chart. Refused past
    /// a non-dyadic Gram or when refinement does not reach `δ_ℓ` within the rule's count. Host
    /// encoded integer limbs and their exact payload bits do not change the decoded lattice.
    #[cfg(test)]
    fn deposited(
        &self,
        gram: &[Vec<Rat>],
        features: &[(&Rat, &Chart)],
        rule: &ChartRule,
    ) -> Result<(Self, Refinement), HnnError> {
        self.deposited_realized(gram, features, rule, &mut response::realization::HostLocalResponseArithmetic)
    }

    fn deposited_realized(&self, gram: &[Vec<Rat>], features: &[(&Rat, &Chart)], rule: &ChartRule,
        arithmetic: &mut dyn response::realization::LocalResponseArithmetic)
        -> Result<(Self, Refinement), HnnError> {
        rule.admit_gram_margin(gram)?;
        let n = gram.len();
        let carried = GramBlock::of(gram, &self.prior())?;
        let support = carried.support.clone();
        let width = support.len();
        if width == 0 {
            return Ok((Self::founded(self.scale), Refinement {
                warm: Some(Rat::zero()), refinements: 0, cold: false,
                residual_bits: 0, residual_workspace_bits: 0,
                precision: ChartPrecisionReading::default(),
            }));
        }
        chart_precision::prepare_realized(self, carried, self.scale, n, rule, arithmetic, |exponent| {
            // Every precision attempt uses the SAME original returns, not an applied update.
            let features: Vec<(&Rat, Vec<BigInt>)> = features.iter()
                .map(|(weight, (values, denominator))| {
                    let feature = support.iter().map(|&k| {
                        let value = &values[k] << exponent as usize;
                        if denominator.is_one() { value } else { nearest_quotient(&value, denominator) }
                    }).collect();
                    (*weight, feature)
                }).collect();
            corrected(self.on_grid(&support, exponent)?, width, exponent, &features)
        })
    }

    /// [definition; agent-inferred, October 4; the
    /// [prior carry's design](../../../../research/records/2026-10-04_THE_RECEIVING_PRIOR_IS_CARRIED_BESIDE_ITS_GRAM_AND_MOVES_TO_THE_CODES_CELL.md)
    /// §3] **The chart at a moved prior**: the Gram `gram` is the law's own with its diagonal moved
    /// to the prior `2^(k′)` (`H′ = H + (2^(k′) − 2^k) I`, the readings' statistic unchanged), and
    /// the chart follows at scale `k′` (off its support `2^(−k′) I`). The support block is warm-started
    /// at `x X̂` with `x = 2^(k − k′)`, exact on a lattice `|log₂ x|` finer where `x < 1`: the
    /// previous chart itself would leave the residual `1 − x⁻¹` on the support, outside the
    /// contraction at `x = ½`. It is then refined and certified against `H′` as a deposit's chart is
    /// ([`SolvedChart`]), and refused when `δ_ℓ` is not reached.
    fn moved(
        &self,
        gram: &[Vec<Rat>],
        scale: u32,
        rule: &ChartRule,
    ) -> Result<(Self, Refinement), HnnError> {
        rule.admit_gram_margin(gram)?;
        let n = gram.len();
        let moved = Self::founded(scale);
        let carried = GramBlock::of(gram, &moved.prior())?;
        let support = carried.support.clone();
        if support.is_empty() {
            return Ok((moved, Refinement {
                warm: Some(Rat::zero()), refinements: 0, cold: false,
                residual_bits: 0, residual_workspace_bits: 0,
                precision: ChartPrecisionReading::default(),
            }));
        }
        let original = self.carried_to(&support, self.exponent)?;
        chart_precision::prepare(self, carried, scale, n, rule, |exponent| {
            // One rounding of x*X at the requested grid; no repeated prior application.
            let shift = i64::from(exponent) - i64::from(self.exponent)
                + i64::from(self.scale) - i64::from(scale);
            original.iter().map(|q| {
                if shift >= 0 { Ok(q << shift as usize) } else {
                    let k = u32::try_from(-shift).map_err(|_| ExactLinearError::ExtentOverflow)?;
                    Ok(nearest_shift_wide(q, k))
                }
            }).collect()
        })
    }

    /// [definition; agent-inferred, October 11; the
    /// [forgetting record](../../../../research/records/2026-10-11_A_BUDGET_NEVER_STOPS_DEPOSITION_IT_FORGETS_PRECISION_AND_CONFIDENCE_AT_RETAINED_ADDRESSES.md)
    /// §3] **The chart at a reduced Gram** ([`NormalLaw::confidence_forgotten`]): `gram` is the actual
    /// carried Gram with its forgotten coordinates returned to the prior `2^k I`. The chart is
    /// rebuilt by the same certificate-directed grid search as a deposit, with the rule's lattice
    /// for the reduced norm as its sufficient horizon. A support that
    /// emptied founds the exact chart `2^(−k) I` (`δ = 0`). Otherwise the predecessor's chart on the
    /// remaining support, rounded to the lattice (nearest, ties upward), is the warm start, refined and
    /// certified exactly against `H′` as a deposit's chart is ([`SolvedChart`]), restarting cold where
    /// it does not contract and refused short of `δ_ℓ`. The rebuilt chart is a new executed chart, not
    /// a transport of the old one: the future updates it produces are reported, never claimed equal.
    fn reduced(&self, gram: &[Vec<Rat>], rule: &ChartRule) -> Result<(Self, Refinement), HnnError> {
        rule.admit_gram_margin(gram)?;
        let n = gram.len();
        let carried = GramBlock::of(gram, &self.prior())?;
        let support = carried.support.clone();
        if support.is_empty() {
            return Ok((Self::founded(self.scale), Refinement {
                warm: Some(Rat::zero()), refinements: 0, cold: false,
                residual_bits: 0, residual_workspace_bits: 0,
                precision: ChartPrecisionReading::default(),
            }));
        }
        chart_precision::prepare(self, carried, self.scale, n, rule,
            |exponent| self.on_grid(&support, exponent))
    }

    /// [definition; agent-inferred, October 9] **The chart symmetrized by a paired port's pairing**
    /// (`hnn::paired`, "The paired deposit"; Lean `HNN/PairedDeposit.{symmetrized_commutes,
    /// symmetrized_rowNorm_le}`): `X̂_s = ½(X̂ + Σ X̂ Σ)` on the support, exactly, on the coarsest
    /// lattice that holds the mean (the chart's own, or one level finer), so `X̂_s` commutes with `Σ`
    /// and stays symmetric. The Lean bound gives `‖1 − X̂_s H′‖∞ ≤ ‖1 − X̂H′‖∞` on the actual carried
    /// Gram; the certificate is still computed exactly here, never assumed, and refused above the
    /// rule's target. The Gram commutes with `Σ`, so its
    /// support is closed under it; a support that is not is refused. Returns the chart and the bits of
    /// its certified residual.
    fn symmetrized(
        &self,
        gram: &[Vec<Rat>],
        symmetry: &PortSymmetry,
        rule: &ChartRule,
    ) -> Result<(Self, u64, u64), HnnError> {
        let s = self.support.len();
        if s == 0 {
            return Ok((self.clone(), 0, 0));
        }
        let overflow = || HnnError::from(ExactLinearError::ExtentOverflow);
        let failure = || HnnError::from(ExactLinearError::InverseCertificateFailure);
        let position: BTreeMap<usize, usize> = self
            .support
            .iter()
            .enumerate()
            .map(|(a, &i)| (i, a))
            .collect();
        let images: Vec<usize> = self
            .support
            .iter()
            .map(|&i| position.get(&symmetry.column(i)).copied().ok_or_else(failure))
            .collect::<Result<_, HnnError>>()?;
        let mut sums = vec![BigInt::zero(); s * s];
        for a in 0..s {
            for b in 0..s {
                sums[a * s + b] = &self.block[a * s + b]
                    + &self.block[images[a] * s + images[b]];
            }
        }
        // The mean exactly, on the coarsest lattice that holds it: the chart's own when every sum is
        // even, otherwise one level finer (Epime's review, October 9: a rounded mean adds a residual
        // the averaging theorem does not cover).
        let mean_inputs_bits = self.block.iter().chain(&sums)
            .map(integer_payload_bits).sum::<u64>();
        let (block, exponent) = if sums.iter().all(|sum| (sum % 2u32).is_zero()) {
            (sums.iter().map(|sum| sum / 2).collect(), self.exponent)
        } else {
            (sums, self.exponent + 1)
        };
        let carried = GramBlock::of(gram, &self.prior())?;
        if carried.support != self.support {
            return Err(failure());
        }
        let shift = exponent
            .checked_add(carried.exponent)
            .ok_or_else(overflow)?;
        let (residual, certificate, kernel_workspace) =
            certified(&block, &carried.coordinates, s, shift).ok_or_else(overflow)?;
        let workspace = kernel_workspace + mean_inputs_bits;
        if certificate > rule.target() {
            return Err(failure());
        }
        Ok((
            Self {
                exponent,
                block,
                certificate,
                ..self.clone()
            },
            residual_bits(&residual, shift),
            workspace,
        ))
    }
}

/// **A chart refined to its rule's target from a warm start** (the type's header, [`SolvedChart`]):
/// the warm block's exact certificate against the carried Gram, then the rounded refinements to
/// `δ ≤ δ_ℓ`, restarting once from the scaled identity `2^(−a)I` when the warm start does not
/// contract or a refinement does not lower its certificate; refused when the refinement does not
/// reach `δ_ℓ` within the rule's count. The chart is at lattice `exponent` and prior scale `scale`.
fn settled(
    warm: Vec<BigInt>,
    carried: &GramBlock,
    exponent: u32,
    scale: u32,
    n: usize,
    rule: &ChartRule,
    work: &mut chart_precision::SearchWork,
) -> Result<(SolvedChart, Refinement), HnnError> {
    let s = carried.support.len();
    let shift = exponent
        .checked_add(carried.exponent)
        .ok_or(ExactLinearError::ExtentOverflow)?;
    let target = rule.target();
    let gram_bits: u64 = carried.coordinates.iter().map(integer_payload_bits).sum();
    let mut residual = work.certify(&warm, &carried.coordinates, s, shift);
    let certificate = residual.as_ref().map(|(_, delta, _)| delta.clone());
    let metadata_bits = bits(&target) + certificate.as_ref().map_or(0, bits);
    let mut workspace = residual.as_ref().map_or(0, |(_, _, bits)| *bits) + metadata_bits;
    work.workspace = work.workspace.max(workspace);
    let mut block = warm;
    let limit = rule.refinements(n, carried.norm);
    let (mut refinements, mut phase, mut cold, mut stalled) = (0u32, 0u32, false, false);
    loop {
        if let Some((_, delta, _)) = &residual
            && *delta <= target
        {
            break;
        }
        let contracting = residual
            .as_ref()
            .is_some_and(|(_, delta, _)| *delta < Rat::one());
        if !cold && (!contracting || stalled || phase >= limit) {
            // The scaled identity 2^(−a)I: its residual 1 − 2^(−a)H' is contracting.
            cold = true;
            phase = 0;
            let previous_residual_bits = residual.as_ref().map_or(0, |(p, delta, _)| {
                p.iter().map(integer_payload_bits).sum::<u64>() + bits(delta)
            });
            block = vec![BigInt::zero(); s * s];
            for a in 0..s {
                block[a * s + a] = BigInt::one() << (exponent - carried.norm) as usize;
            }
            residual = work.certify(&block, &carried.coordinates, s, shift);
            workspace = workspace.max(
                residual.as_ref().map_or(0, |(_, _, bits)| *bits)
                    + previous_residual_bits + metadata_bits,
            );
            work.workspace = work.workspace.max(workspace);
            continue;
        }
        let failure = || HnnError::from(ExactLinearError::InverseCertificateFailure);
        if phase >= limit {
            return Err(failure());
        }
        let (p, delta, _) = residual.as_ref().ok_or_else(failure)?;
        let previous_arrays_bits = p.iter().map(integer_payload_bits).sum::<u64>()
            + block.iter().map(integer_payload_bits).sum::<u64>()
            + bits(delta);
        work.refinements = work.refinements.checked_add(1).ok_or(HnnError::CountOverflow)?;
        let Some((next, refinement_workspace)) = refined(&block, p, s, carried.exponent, exponent) else {
            // A warm refinement that leaves the carrier restarts; a cold one is refused.
            if cold {
                return Err(failure());
            }
            stalled = true;
            continue;
        };
        let next_residual = work.certify(&next, &carried.coordinates, s, shift);
        workspace = workspace.max(refinement_workspace + gram_bits + metadata_bits + bits(delta))
            .max(next_residual.as_ref().map_or(0, |(_, _, bits)| *bits)
                + previous_arrays_bits + metadata_bits);
        work.workspace = work.workspace.max(workspace);
        stalled = next_residual
            .as_ref()
            .is_none_or(|(_, next_delta, _)| next_delta >= delta);
        block = next;
        residual = next_residual;
        refinements += 1;
        phase += 1;
    }
    let (p, delta, _) = residual.expect("certified above");
    let chart = SolvedChart {
        exponent,
        scale,
        support: carried.support.clone(),
        block,
        certificate: delta,
    };
    let refinement = Refinement {
        warm: certificate,
        refinements,
        cold,
        residual_bits: residual_bits(&p, shift),
        residual_workspace_bits: workspace,
        precision: ChartPrecisionReading::default(),
    };
    Ok((chart, refinement))
}

/// **One rounded refinement of a dense chart** (a test fixture's reading of the certified residual
/// and the refinement): a symmetric chart on `2^(−exponent)ℤ` against a carried Gram, returning the
/// refined chart with the certificates before and after. `None` when the chart is off its lattice or
/// its matrix extent is incomplete.
#[cfg(test)]
pub(crate) fn refined_once(
    chart: &[Vec<Rat>],
    exponent: u32,
    gram: &[Vec<Rat>],
) -> Option<(Vec<Vec<Rat>>, Rat, Rat)> {
    let carried = GramBlock::of(gram, &Rat::one()).ok()?;
    let s = carried.support.len();
    let scale = Rat::from_integer(BigInt::one() << exponent as usize);
    let mut block = Vec::with_capacity(s * s);
    for &i in &carried.support {
        for &j in &carried.support {
            let coordinate = &chart[i][j] * &scale;
            if !coordinate.is_integer() {
                return None;
            }
            block.push(coordinate.to_integer());
        }
    }
    let shift = exponent + carried.exponent;
    let (residual, before, _) = certified(&block, &carried.coordinates, s, shift)?;
    let (next, _) = refined(&block, &residual, s, carried.exponent, exponent)?;
    let (_, after, _) = certified(&next, &carried.coordinates, s, shift)?;
    let chart = SolvedChart {
        exponent,
        scale: 0,
        support: carried.support,
        block: next,
        certificate: after.clone(),
    };
    Some((chart.dense(gram.len()), before, after))
}

/// [definition] **One normal law's solved chart at a deposit** (the lattice word; Lean
/// `HNN/LatticeWord.prox_chart_certificate`): the chart's lattice `L_s`, the declared target `δ_ℓ`,
/// the warm start's certificate (`None` on an invalid extent), the executed chart's
/// certificate `δ = ‖1 − X̂H'‖∞` (exact), the refinements taken and whether the chart restarted from
/// the scaled identity; the **released prox residual** `ρ = γ G (1 − X̂H')` by its certificate
/// `‖ρ‖∞ ≤ Σ_t |wγ| ‖g_t‖∞ ‖f_t‖₁ · δ` (exact; `prox_chart_certificate` per return, summed) and the most
/// it moves a read ([`ChartRule::read`]); and the bits of its factor `1 − X̂H'` (nonzero entries,
/// reduced), the part of `ρ` the deposit's own covectors do not already carry. The release is
/// reported, never silent.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChartReading {
    pub exponent: u32,
    pub target: Rat,
    pub warm: Option<Rat>,
    pub certificate: Rat,
    pub refinements: u32,
    pub cold: bool,
    pub released: Rat,
    pub read: Rat,
    pub residual_bits: u64,
    /// Conservative simultaneous signed integer-payload bound for host Gram certification and
    /// refinement (actual operand widths, products/sums/rounding included). Excludes allocation
    /// headers, the Sherman--Morrison warm start and unrelated owners; not heap/RSS.
    pub residual_workspace_bits: u64,
    pub precision: ChartPrecisionReading,
    /// A located receiving prior's read at this deposit ([`PriorMove`]); `None` on every other law.
    pub prior: Option<PriorMove>,
}

#[cfg(test)]
mod gram_frame_tests;

// -------------------------------------------------------------------------------------------
// the normal law

/// [definition] **One observed return at a linear locus**: its weight `w`, its feature `f_t` and
/// its descent covector `g_t` (Lean `HNN/Normal.Sample`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sample {
    pub weight: Rat,
    pub feature: Vec<Rat>,
    pub covector: Vec<Rat>,
    /// [definition; agent-inferred, October 8] **The face's own odometer masses `p̃`** on its classes
    /// (one entry per class, nonnegative, summing to one exactly): the very `p̃` the covector's
    /// magnitude entries `q − p̃` were formed from, `None` where the producer has none. A receiving
    /// covector is one equation in two distributions, `g_(2c) = q_c − p̃_c`, and
    /// [`face_masses`] can split it alone only for a one-hot `q` (it reads `q` as the class whose
    /// entry is positive). A soft observed face (`hnn::ratio::ReceivingFaceRatio`: the World's
    /// actual face) is not one-hot: with `p̃ = (½, ½)` against `q = (⅔, ⅓)` the covector `(⅙, −⅙)`
    /// would be read as `p̃ = (⅚, ⅙)`, a distribution too, and accepted. A producer whose target is not
    /// one-hot therefore carries `p̃` beside the covector, and every consumer of the face's masses
    /// reads them here ([`face_masses`]). Every one-hot comparison and every source and contrast
    /// sample leaves it `None`. The class metric's copy ([`receiving_metric_samples`]) carries it
    /// through although its scaled covector is no longer `q − p̃`.
    pub masses: Option<Vec<Rat>>,
}

/// [definition] **One locus's deposition owner** (design (c), `NormalLaw`): the map `W` (`m × n`)
/// and its Gram `H` (`n × n`, the locus's own width), each on the locus's lattice with its carried
/// remainders, and the solved chart `X̂ ≈ H⁻¹` of the carried Gram on its own lattice with its
/// certified residual ([`SolvedChart`], the lattice word). `B = W H` is not carried (module header). Its
/// law is the prox step at the carried Gram through the executed chart (Lean
/// `HNN/Normal.normal_prox_step`, `HNN/LatticeWord.prox_chart_residual`: `W' = W + γ G X̂`, the prox
/// identity holding up to the released residual `γG(1 − X̂H')`) with the carried Gram within one unit
/// of the exact statistic since the locus's founding
/// (`HNN/LatticeDeposit.within_one_unit_since_founding`): `W` is the prox iterate, not the minimizer
/// of the accumulated objective `tr(WHWᵀ) − 2tr(WBᵀ) + C`, which `normalStatistic_standing` states for
/// an exact `(H, B)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NormalLaw {
    map: ExactRatMatrix,
    /// An explicitly installed receiving-map codec, independent of the Gram/chart lattice.
    map_codec: Option<coarsening::MapCodec>,
    /// Explicit prospective bounded release; absent keeps the existing exact Map codec.
    receiving_release: Option<ReceivingReleaseState>,
    /// Receiving carrier identity, preserved by every normal-law successor. Source and
    /// contrast laws leave this at Anchor; observer binding is a fresh receiving declaration.
    carrier: crate::hnn::receiving::ReceivingCarrier,
    gram: Vec<Vec<Rat>>,
    chart: SolvedChart,
    map_carry: Carry,
    gram_carry: Carry,
    /// The receiving prior's carried pair on a receiving law ([`LocatedPrior`]); `None` on a source
    /// or contrast law.
    located: Option<LocatedPrior>,
    /// [definition; agent-inferred, October 8] The receiving law's exact phase-comparison statistics
    /// ([`PhaseStatistics`]): per class one fixed-size sum of the readings that reached the map, in
    /// the doubled lifted phase targets the map's imaginary rows are regressed on, absorbed in the
    /// deposit's own successor ([`absorb_phase`]); no reading is kept. `None` on a source or
    /// contrast law.
    phase: Option<PhaseStatistics>,
    /// [definition; agent-inferred, October 9] A paired source port's declared symmetry
    /// ([`PortSymmetry`]; `hnn::paired`, "The paired deposit"): the law keeps its map on the paired
    /// subspace, projecting each deposit onto it ([`NormalLaw::prepare`]). `None` on every other law.
    symmetry: Option<PortSymmetry>,
}

impl NormalLaw {
    /// **The unit prior at a map**: `H_0 = I` (so `B_0 = W_0`), no remainder, and the founding chart
    /// `X̂ = I` exact (`δ = 0`). [agent-inferred, October 2; the
    /// [receiving prior's record](../../../../research/records/2026-10-02_THE_RECEIVING_PRIOR_IS_THE_ANCHORS_UNIT_AND_THE_CAP_IS_THE_SAME_CONSTANT.md)]
    /// Its shape is the ring's storage form; its scale is the features' amplitude unit (a prior
    /// `c² I` on features `c f` reads as `I` on `f`, Lean `HNN/ReceivingPrior`), and on the receiving
    /// map it enters the certified move only as the floor of the unit-step cap. Every law but a
    /// receiving map founds here; a receiving map founds at its field's declared scale
    /// ([`NormalLaw::with_scaled_prior`]).
    pub fn with_prior(map: ExactRatMatrix) -> Self {
        let n = map.columns();
        let identity: Vec<Vec<Rat>> = (0..n).map(|i| unit(n, i)).collect();
        Self {
            gram: identity,
            chart: SolvedChart::identity(),
            map,
            map_codec: None,
            receiving_release: None,
            carrier: crate::hnn::receiving::ReceivingCarrier::Anchor,
            map_carry: Carry::default(),
            gram_carry: Carry::default(),
            located: None,
            phase: None,
            symmetry: None,
        }
    }

    /// **The scaled prior at a map**: `H_0 = 2^k I` (so `B_0 = 2^k W_0`), no remainder, and the
    /// founding chart `X̂ = 2^(−k) I` exact (`δ = 0`, [`SolvedChart::founded`]); `k = 0` is
    /// [`NormalLaw::with_prior`]. [agent-inferred, October 2; the
    /// [record that locates it](../../../../research/records/2026-10-02_THE_READINGS_LOCATE_THE_RECEIVING_PRIOR_BY_THE_PREQUENTIAL_CERTIFICATE.md)]
    /// The receiving map's prior is founded at a per-field declared member
    /// (`ReceiverDeclaration::receiving_prior`) and moved from there by the readings
    /// ([`NormalLaw::with_receiving_prior`]); the member was located by the readings' prequential
    /// certificate (Lean `HNN/ReceivingPrior.prequential_code_le`):
    /// on campaign 1's 3,400 readings its alignment changes sign between `I` and `2I`, and `2I` codes
    /// least of the replayed family. It is held to powers of two so the founding chart is exact on
    /// the lattice, and to `k ≥ 0` so the carried Gram's positivity margin is at least the unit
    /// prior's, which the lattice rule's certificate cites.
    pub fn with_scaled_prior(map: ExactRatMatrix, scale: u32) -> Self {
        let n = map.columns();
        let prior = Rat::from_integer(BigInt::one() << scale as usize);
        let gram: Vec<Vec<Rat>> = (0..n)
            .map(|i| {
                let mut row = vec![Rat::zero(); n];
                row[i] = prior.clone();
                row
            })
            .collect();
        Self {
            gram,
            chart: SolvedChart::founded(scale),
            map,
            map_codec: None,
            receiving_release: None,
            carrier: crate::hnn::receiving::ReceivingCarrier::Anchor,
            map_carry: Carry::default(),
            gram_carry: Carry::default(),
            located: None,
            phase: None,
            symmetry: None,
        }
    }

    /// **The receiving map's law as its field declares its prior**: founded at `2^k I`
    /// ([`NormalLaw::with_scaled_prior`]) with the prequential pair carried from zero
    /// ([`LocatedPrior`]), so the readings move `k` (`ReceiverDeclaration::receiving_prior`), and
    /// with the phase statistics founded empty ([`PhaseStatistics::founded`]): the receiving map's
    /// rows are realified `[Re, Im]` per class, so its `m` rows are `m/2` classes, each regressed
    /// on the map's `n` features.
    pub fn with_receiving_prior(map: ExactRatMatrix, from: u32) -> Self {
        let phase = PhaseStatistics::founded(map.rows() / 2, map.columns());
        Self {
            located: Some(LocatedPrior::founded(from)),
            phase: Some(phase),
            ..Self::with_scaled_prior(map, from)
        }
    }

    /// The member a receiving law's prior was founded at, `None` on a source or contrast law, which
    /// keeps the unit prior and carries no pair.
    pub fn receiving_prior(&self) -> Option<u32> {
        self.located.as_ref().map(|pair| pair.from)
    }

    /// The carrier on which this law's map, Gram, solved chart and prior were founded.
    pub fn carrier(&self) -> crate::hnn::receiving::ReceivingCarrier {
        self.carrier
    }

    /// The receiving prior's carried pair, `None` on a source or contrast law.
    pub fn located(&self) -> Option<&LocatedPrior> {
        self.located.as_ref()
    }

    /// [definition; agent-inferred, October 12; the ring columns record §5l] **The grain the carried pair reads
    /// at**: `2^(−(L_s + 64))`, one carrier word below the chart's lattice `L_s` (the 64-bit word every chart's
    /// coordinates are carried in, [`crate::hnn::chart::ChartWords`]), so a read's rounding stays a word below
    /// what the chart itself resolves while the pair's bits stay bounded by the chart's lattice and the sums'
    /// magnitude.
    pub fn pair_unit(&self) -> Rat {
        Lattice::new(self.chart.exponent() + 64).unit()
    }

    /// The exponent `k` of the prior ridge `2^k I` in force (moved by the located prior): the
    /// solved chart's scale ([`SolvedChart::scale`]), which the Gram's diagonal off the chart's
    /// support holds at `2^k` and [`NormalLaw::moved_prior`] moves together with the Gram, the map
    /// and the chart.
    pub fn prior_scale(&self) -> u32 {
        self.chart.scale
    }

    /// [definition; agent-inferred, October 8] The receiving law's exact phase-comparison
    /// statistics ([`PhaseStatistics`]): per class the sums of the readings that reached the map,
    /// the doubled lifted phase target regressed on the feature, with no reading kept. They are
    /// absorbed at the deposit that carried the reading, from the map in force before it
    /// ([`absorb_phase`]). `None` on a source or contrast law.
    pub fn phase_statistics(&self) -> Option<&PhaseStatistics> {
        self.phase.as_ref()
    }

    /// Whether the law is at its founding: the unit prior, no remainder, the identity chart, no
    /// located pair, statistics or symmetry; only its map is declared.
    fn is_founding(&self) -> bool {
        *self == Self::with_prior(self.map.clone())
    }

    /// The paired port's declared symmetry, `None` unless the law's port is paired.
    pub fn symmetry(&self) -> Option<&PortSymmetry> {
        self.symmetry.as_ref()
    }

    /// **The law with a paired port's symmetry** (`hnn::paired`, "The paired deposit"): refused
    /// unless the symmetry has the map's shape, the map lies on the subspace and the Gram commutes
    /// with `Σ`.
    pub(crate) fn with_symmetry(self, symmetry: PortSymmetry) -> Result<Self, HnnError> {
        let (m, n) = (self.map.rows(), self.map.columns());
        if symmetry.rows().len() != m || symmetry.columns().len() != n {
            return Err(HnnError::Shape {
                what: "a port symmetry against its law's map",
                expected: m * n,
                found: symmetry.rows().len() * symmetry.columns().len(),
            });
        }
        self.admits_symmetry(&symmetry)?;
        Ok(Self {
            symmetry: Some(symmetry),
            ..self
        })
    }

    /// **Whether the whole law state keeps a paired port's symmetry** (Epime's review, October 9):
    /// the map and its carried remainders on the subspace on the family (`B E = E Σ`,
    /// `B r_E = r_E Σ`), the Gram and its remainders commuting with `Σ` (`Σ H Σ = H`,
    /// `Σ r_H Σ = r_H`), and the solved chart commuting with `Σ` on a support closed under it. A law
    /// that does not is refused, never repaired.
    fn admits_symmetry(&self, symmetry: &PortSymmetry) -> Result<(), HnnError> {
        for map in [&self.map, &self.map_remainder()] {
            if let Some((column, partner, row)) = symmetry.first_failure(map)? {
                return Err(HnnError::PairedPort {
                    column,
                    partner,
                    row,
                });
            }
        }
        let n = self.gram.len();
        let commutes = |matrix: &[Vec<Rat>]| {
            (0..n).all(|i| {
                (0..n).all(|j| matrix[i][j] == matrix[symmetry.column(i)][symmetry.column(j)])
            })
        };
        let closed = self
            .chart
            .support
            .iter()
            .all(|&i| self.chart.support.contains(&symmetry.column(i)));
        if !commutes(&self.gram)
            || !commutes(&self.gram_remainder().to_rows())
            || !commutes(&self.chart.dense(n))
            || !closed
        {
            return Err(HnnError::Unadmitted {
                reason: "a paired port's Gram, its remainders and its chart commute with its pairing",
            });
        }
        Ok(())
    }

    /// The law with its carried pair replaced (a test's pair at a chosen Newton point).
    #[cfg(test)]
    pub(crate) fn with_located(self, located: Option<LocatedPrior>) -> Self {
        Self { located, ..self }
    }

    /// The law with its phase statistics replaced (a test's statistics at a chosen point).
    #[cfg(test)]
    pub(crate) fn with_phase(self, phase: Option<PhaseStatistics>) -> Self {
        Self { phase, ..self }
    }

    /// `W`.
    pub fn map(&self) -> &ExactRatMatrix {
        &self.map
    }

    /// `H`, the carried Gram.
    pub fn gram(&self) -> ExactRatMatrix {
        rows_matrix(&self.gram)
    }

    /// `X̂ ≈ H⁻¹`, the solved chart of the carried Gram, dense: within `δ` of the inverse in its
    /// left residual, `‖1 − X̂H‖∞ = δ` ([`NormalLaw::chart`]).
    pub fn solved(&self) -> ExactRatMatrix {
        rows_matrix(&self.chart.dense(self.gram.len()))
    }

    /// The solved chart, with its lattice and certificate.
    pub fn chart(&self) -> &SolvedChart {
        &self.chart
    }

    /// `W`'s carried remainders, dense.
    pub fn map_remainder(&self) -> ExactRatMatrix {
        let (m, n) = (self.map.rows(), self.map.columns());
        rows_matrix(
            &(0..m)
                .map(|i| (0..n).map(|j| self.map_carry.at(i * n + j)).collect())
                .collect::<Vec<Vec<Rat>>>(),
        )
    }

    /// `H`'s carried remainders, dense.
    pub fn gram_remainder(&self) -> ExactRatMatrix {
        let n = self.gram.len();
        rows_matrix(
            &(0..n)
                .map(|i| (0..n).map(|j| self.gram_carry.at(i * n + j)).collect())
                .collect::<Vec<Vec<Rat>>>(),
        )
    }

    /// The full precision uses the original signed Gram carry as well as the
    /// rounded entries. This is independent of the rounded chart's margin.
    fn carried_gram_positive(&self, gram: &[Vec<Rat>]) -> bool {
        let n = gram.len();
        let Some(extent) = n.checked_mul(n) else {
            return false;
        };
        if n != self.map.columns()
            || gram.iter().any(|row| row.len() != n)
            || self.gram_carry.0.keys().any(|&index| index >= extent)
        {
            return false;
        }
        let full = gram
            .iter()
            .enumerate()
            .map(|(i, row)| {
                row.iter()
                    .enumerate()
                    .map(|(j, value)| value + self.gram_carry.at(i * n + j))
                    .collect()
            })
            .collect();
        SymmetricForm::from_rows(full)
            .is_ok_and(|form| inertia(&form).is_positive_definite())
    }

    /// **The carried prox step through the solved chart, prepared at its unit step** (Lean
    /// `HNN/Normal.normal_prox_step`, `HNN/LatticeDeposit.carry`, `HNN/LatticeWord.prox_chart_residual`;
    /// module header, "The certified step"): `ΔH = Σ w f fᵀ` carried onto `H` gives `H'`; the chart of
    /// `H'` follows from the previous chart ([`SolvedChart`]: the warm start, its exact certificate
    /// and the rounded refinements to `δ ≤ δ_ℓ` of the locus's [`ChartRule`]); then the **unit step**
    /// `D = Σ w g (X̂f)ᵀ` is formed in the integral chart with the readings its certificate needs: the
    /// alignment `a = Σ_t w ⟨g_t, D f_t⟩` (checked, never assumed), the feature moves
    /// `b = Σ_t w |D f_t|²`, the lattice's covector scale `c = max_t |w g_t|_∞`, and the Schur norms of
    /// `W` and `D`. The step `η` is certified by the constitution (it reads every locus's gains) and
    /// applied by [`PreparedStep::stepped`]: `ΔW = η D`, so `(W + ΔW)H' = WH' + ηG − ηG(1 − X̂H')`
    /// exactly, with `G = Σ w g fᵀ`. The Gram's carry is at the budgeted carry `at` of the locus's
    /// deposit (its residuals staged there). `None` when nothing reached the locus (no nonzero
    /// weighted feature), which moves nothing.
    ///
    /// [definition; agent-inferred] **The sums are read in the integral chart**: each sample's
    /// feature and covector is charted once as integers over its least common denominator
    /// (`ratio::linear::vector::integral`), each reach `X̂f` is an integer product over the feature's
    /// denominator times `2^(L_s)`, each sum of rank-one terms is formed over integers and each entry
    /// normalized once (`D` by row blocks, the symmetric `ΔH` on its upper triangle and mirrored). A
    /// reduced ratio is canonical, so every value equals the termwise rational sum's.
    pub(crate) fn prepare(
        &self,
        samples: &[Sample],
        rule: &ChartRule,
        at: &mut BudgetedCarry,
    ) -> Result<Option<PreparedStep>, HnnError> {
        self.prepare_realized(samples, rule, at, &mut response::realization::HostLocalResponseArithmetic)
    }

    fn prepare_realized(&self, samples: &[Sample], rule: &ChartRule, at: &mut BudgetedCarry,
        arithmetic: &mut dyn response::realization::LocalResponseArithmetic)
        -> Result<Option<PreparedStep>, HnnError> {
        let _normal_cost = migration_profile::Span::begin("normal.prepare", None);
        migration_profile::Span::rats("normal.input", "g", samples.iter().flat_map(|s| &s.covector));
        migration_profile::Span::rats("normal.input", "f", samples.iter().flat_map(|s| &s.feature));
        migration_profile::Span::rats("normal.input", "G", self.gram.iter().flatten());
        migration_profile::Span::integers("normal.input", "Xhat", &self.chart.block, self.chart.exponent);
        let (m, n) = (self.map.rows(), self.map.columns());
        for sample in samples {
            if sample.feature.len() != n || sample.covector.len() != m {
                return Err(HnnError::Shape {
                    what: "a normal sample (feature, covector)",
                    expected: n + m,
                    found: sample.feature.len() + sample.covector.len(),
                });
            }
        }
        let active: Vec<(&Sample, Chart)> = samples
            .iter()
            .filter(|sample| !sample.weight.is_zero())
            .filter(|sample| sample.feature.iter().any(|x| !x.is_zero()))
            .map(|sample| (sample, integral(&sample.feature)))
            .collect();
        if active.is_empty() {
            return Ok(None);
        }
        // A paired port's deposit stays on its family (`hnn::paired`, "The paired deposit").
        if let Some(symmetry) = &self.symmetry {
            for (sample, _) in &active {
                let outside = (0..n)
                    .find(|&class| symmetry.columns()[class].is_none() && !sample.feature[class].is_zero());
                if let Some(class) = outside {
                    return Err(HnnError::PairedOutside { class });
                }
            }
        }
        let gram_cost = migration_profile::Span::begin("normal.gram_update", None);
        let mut law = self.clone();
        // ΔH = Σ w f fᵀ, carried onto H; on a paired port ½(ΔH + Σ ΔH Σ), so H keeps commuting with Σ.
        let gram_update = gram_sum(
            n,
            active
                .iter()
                .map(|(sample, feature)| (&sample.weight, feature)),
        );
        let gram_update = match &self.symmetry {
            Some(symmetry) => symmetrized_gram(n, &gram_update, symmetry),
            None => gram_update,
        };
        let mut gram: Vec<Rat> = self.gram.iter().flatten().cloned().collect();
        law.gram_carry
            .deposit_all(at, Carrier::Gram, &mut gram, &gram_update);
        law.gram = gram.chunks(n).map(<[Rat]>::to_vec).collect();
        if !law.carried_gram_positive(&law.gram) {
            return Err(HnnError::Unadmitted {
                reason: "a normal law's full carried Gram positive definite",
            });
        }
        migration_profile::Span::rats("normal.after_gram", "Gprime", law.gram.iter().flatten());
        drop(gram_cost);
        let chart_cost = migration_profile::Span::begin("normal.chart", None);
        // The chart of H', from the previous chart; on a paired port symmetrized and re-certified.
        let features: Vec<(&Rat, &Chart)> = active
            .iter()
            .map(|(sample, feature)| (&sample.weight, feature))
            .collect();
        let (chart, mut refinement) = self.chart.deposited_realized(&law.gram, &features, rule, arithmetic)?;
        let chart = match &self.symmetry {
            Some(symmetry) => {
                let (chart, bits, workspace) = chart.symmetrized(&law.gram, symmetry, rule)?;
                refinement.residual_bits = bits;
                refinement.residual_workspace_bits = refinement.residual_workspace_bits.max(workspace);
                chart
            }
            None => chart,
        };
        law.chart = chart;
        migration_profile::Span::integers("normal.after_chart", "Xhat", &law.chart.block, law.chart.exponent);
        drop(chart_cost);
        let direction_cost = migration_profile::Span::begin("normal.direction", None);
        // The unit step D = Σ w g (X̂f)ᵀ at the successor's chart. Each sample's term reads only its
        // own covector and reach: the samples run together. Each term's `|w| ‖g‖∞ ‖f‖₁` bounds its
        // share of the released prox residual at the unit step, and its `|w| ‖g‖∞` the lattice's
        // covector scale.
        let chart = &law.chart;
        let terms: Vec<(Rat, Chart, Chart, Rat, Rat)> = indexed(active.len(), |t| {
            let (sample, feature) = &active[t];
            let covector = integral(&sample.covector);
            let widest = covector
                .0
                .iter()
                .map(|x| x.magnitude())
                .max()
                .cloned()
                .unwrap_or_default();
            let mass: BigInt = feature
                .0
                .iter()
                .map(|x| BigInt::from(x.magnitude().clone()))
                .sum();
            let scale = sample.weight.abs() * Rat::new(BigInt::from(widest), covector.1.clone());
            let share = &scale * Rat::new(mass, feature.1.clone());
            Ok((
                sample.weight.clone(),
                covector,
                chart.reach(feature),
                share,
                scale,
            ))
        })?;
        let unit = outer_integral(
            m,
            n,
            &terms
                .iter()
                .map(|(weight, covector, reach, ..)| (weight, covector, reach))
                .collect::<Vec<_>>(),
        );
        // A paired port's step is projected onto its subspace: `D = Π_V(G X̂)`, which with `X̂ Σ = Σ X̂`
        // is `Π_V(G) X̂` (Lean `HNN/PairedDeposit.mul_commuting_stays`).
        let unit = match &self.symmetry {
            Some(symmetry) => unit.projected(symmetry.rows(), symmetry.columns()),
            None => unit,
        };
        drop(direction_cost);
        let face_cost = migration_profile::Span::begin("normal.alignment_moves", None);
        // a = Σ w ⟨g, D f⟩ and b = Σ w |D f|², each sample's D f read once in the integral chart.
        let reads: Vec<(Rat, Rat)> = indexed(active.len(), |t| {
            let (sample, feature) = &active[t];
            let (moved, denominator) = unit.apply(feature);
            let (covector, covector_denominator) = &terms[t].1;
            let alignment = crate::ratio::canonical_ratio(
                integer_dot(covector, &moved),
                covector_denominator * &denominator,
            );
            let squares: BigInt = moved.iter().map(|x| x * x).sum();
            let moves = crate::ratio::canonical_ratio(squares, &denominator * &denominator);
            Ok((&sample.weight * alignment, &sample.weight * moves))
        })?;
        let (mut alignment, mut moves) = (Rat::zero(), Rat::zero());
        for (a, b) in reads {
            alignment = crate::ratio::add_canonical(&alignment, &a);
            moves = crate::ratio::add_canonical(&moves, &b);
        }
        let covector = terms
            .iter()
            .map(|(.., scale)| scale.clone())
            .max()
            .unwrap_or_else(Rat::zero);
        let shares = terms.iter().map(|(_, _, _, share, _)| share).sum::<Rat>();
        drop(face_cost);
        Ok(Some(PreparedStep {
            original_alignment: alignment.clone(),
            odometer_defect: None,
            source_map: self.map.clone(),
            source_pair_unit: self.pair_unit(),
            unit_norms: unit.schur_norms(),
            law,
            unit,
            alignment,
            moves,
            covector,
            shares,
            refinement,
            target: rule.target(),
            rule: *rule,
        }))
    }

    /// **The carried prox step at a given step `η`** ([`NormalLaw::prepare`] then
    /// [`PreparedStep::stepped`]): the law's own step (Lean `HNN/Normal.normal_prox_step` at
    /// `γ = η`), which a deposit takes at its certified step and a test at any step. Returns the
    /// successor with its chart's reading, `None` when nothing reached the locus.
    ///
    /// [proved-derived; formal-checked] **The deposition's one balance** (Lean
    /// `HNN/LatticeWord.{deposition_chart_balance, carried_deposition_balance}`): with the covectors
    /// that reached the locus, `F = Σ w f fᵀ`,
    /// `G = Σ w g fᵀ` and the carry terms `c = r − r′ − e` of the Gram's and the map's deposits
    /// (remainder before, remainder after, released residual), the published successors satisfy
    /// `W′H′ − (WH + WF + ηG) = −ηG(1 − X̂H′) + W c_H + c_W H′`. The first term is the chart's residual at
    /// the deposited Gram, summed over the arrivals (`deposition_residual_sum`), reported by its certificate
    /// ([`ChartReading::released`]); each carry entry is below `2^(−L) + 2^(−L−k_m)/2`
    /// (`carryDefect_bounded`).
    ///
    /// [proved-derived; agent-inferred, October 9; Epime's review] **On a paired port**
    /// ([`NormalLaw::symmetry`]) the arrivals the law deposits are the symmetrized
    /// `F_s = ½(F + Σ F Σ)` and the projected `G_s = Π_V(G)` (`Π_V(G) e_a = ½(G e_a + B G e_(σa))` on the
    /// family), with the symmetrized chart `X̂_s`, and the balance above holds with them:
    /// `W′H′ − (WH + W F_s + η G_s) = −η G_s(1 − X̂_s H′) + W c_H + c_W H′`. Against the raw arrivals
    /// the difference is `W(F_s − F) + η(G_s − G)`, the constraint's normal reaction: it pairs to zero
    /// with every change the subspace admits (`⟨G, D⟩ = ⟨G_s, D⟩` and `tr(D F Dᵀ) = tr(D F_s Dᵀ)` for
    /// `B D = D Σ`), and it is neither rounding nor an observation. [`ChartReading::released`] is the
    /// projected law's chart residual, never a residual of the unrestricted balance.
    pub fn deposited(
        &self,
        samples: &[Sample],
        step: &Rat,
        rule: &ChartRule,
        at: &mut BudgetedCarry,
    ) -> Result<(Self, Option<ChartReading>), HnnError> {
        if self.map_codec.is_some() {
            return Err(HnnError::Unadmitted {
                reason: "an installed receiving Map codec is updated only by its actual endpoint certificate owner",
            });
        }
        match self.prepare(samples, rule, at)? {
            None => Ok((self.clone(), None)),
            Some(prepared) => {
                let (next, reading) = prepared.stepped(step, at)?;
                Ok((next, Some(reading)))
            }
        }
    }

    /// Its bits by carrier. A receiving law's retained phase statistics are its entries too
    /// (Epime's review, October 8: retained and checkpointed, they are charged to the census the
    /// budget admits against, never carried outside it).
    fn carrier_bits(&self) -> CarrierBits {
        CarrierBits {
            entries: self
                .map
                .entries()
                .iter()
                .chain(self.gram.iter().flatten())
                .map(bits)
                .sum::<u64>()
                + self.phase.as_ref().map_or(0, |phase| phase.bits())
                + self.symmetry.as_ref().map_or(0, PortSymmetry::bits)
                + self.located.as_ref().map_or(0, LocatedPrior::bits)
                + self.map_codec.map_or(0, coarsening::MapCodec::bits)
                + self.receiving_release.as_ref().map_or(0, ReceivingReleaseState::bits),
            remainders: self.map_carry.bits() + self.gram_carry.bits(),
            solved: self.chart.bits(self.gram.len()),
        }
    }

    /// [definition; agent-inferred, October 11; the
    /// [forgetting record](../../../../research/records/2026-10-11_A_BUDGET_NEVER_STOPS_DEPOSITION_IT_FORGETS_PRECISION_AND_CONFIDENCE_AT_RETAINED_ADDRESSES.md)
    /// §3] **The law with the confidence at some of its addresses forgotten**, a declared, adaptive
    /// action. The law's feature coordinates are the addresses of its port (a source class, a
    /// quadrature of the receiving ring's anchor, a coordinate of the element's state), and the
    /// evidence that reached an address is its row of the actual carried Gram. Forgetting it returns
    /// that row and column to the prior `2^k I` exactly and releases what they held, the carried
    /// entries' excess over the prior with their carried remainders, each exactly
    /// (`(Carrier::Gram, entry, part)`). Nothing else moves: `W`, its carry, the located pair, the
    /// phase statistics and the symmetry stay, so every present reading is equal, and the address
    /// keeps its place in the law's width and its column of `W`. A later return that reaches it builds
    /// its row again by the ordinary deposit (`ΔH = Σ w f fᵀ`), from that new evidence only: what was
    /// released is not reconstructed, since no decoder or residual of it is kept.
    ///
    /// [proved-derived] **Positivity is certified on the actual Gram.** `H′` is the principal block
    /// of the actual carried `H` on the kept addresses beside `2^k I` on the forgotten ones, so
    /// `H ≻ 0` gives `H′ ≻ 0` with no assumption on `H − H₀` and no entrywise rounding (an entrywise
    /// floor of a halved excess can be singular: `H₀ = I`, excess `ffᵀ`, `f = (1, −1)`, floors to
    /// `[[1, −1], [−1, 1]]`). It is consumed explicitly: `H′`'s exact inertia must be all positive, or
    /// the forgetting is refused. The chart is rebuilt and certified on `H′` ([`SolvedChart::reduced`]);
    /// on a paired port the set is closed under the pairing first, and the rebuilt chart is
    /// symmetrized and the law re-admitted ([`NormalLaw::admits_symmetry`]).
    ///
    /// [definition] **It changes future learning** (Codex's review, October 11): the next unit step
    /// reads `X̂′ ≈ H′⁻¹`, so it is never a future-sufficient quotient, never a modal
    /// re-representation, and carries no tolerance claim. The change reaches every address the
    /// forgotten rows coupled, not only the forgotten ones (the record's §4 counterexample), so its
    /// diagonal probe ([`NormalLaw::probe`]) is a reading, not a bound. Returns the successor, the
    /// address set actually forgotten (the requested one closed under a paired port's pairing) and
    /// the released parts; `None` when every forgotten entry was already at the prior with no
    /// remainder.
    pub(crate) fn confidence_forgotten(
        &self,
        coordinates: &BTreeSet<usize>,
        rule: &ChartRule,
    ) -> Result<Option<(Self, BTreeSet<usize>, Vec<(Carrier, usize, Rat)>)>, HnnError> {
        // Whole-coordinate confidence erasure is a separate Gram action. The
        // bounded receiving family has no such reference transport yet; leave
        // it available to ordinary deposition instead of silently dropping B.
        if self.receiving_release.is_some() { return Ok(None); }
        let n = self.gram.len();
        if let Some(&outside) = coordinates.iter().find(|&&i| i >= n) {
            return Err(HnnError::Shape {
                what: "a forgotten address against its law's feature width",
                expected: n,
                found: outside,
            });
        }
        let mut closed = coordinates.clone();
        if let Some(symmetry) = &self.symmetry {
            closed.extend(coordinates.iter().map(|&i| symmetry.column(i)));
        }
        let prior = self.chart.prior();
        let mut next = self.clone();
        let mut released = Vec::new();
        for i in 0..n {
            for j in 0..n {
                if !closed.contains(&i) && !closed.contains(&j) {
                    continue;
                }
                let index = i * n + j;
                let base = if i == j { prior.clone() } else { Rat::zero() };
                let part = &self.gram[i][j] - &base + self.gram_carry.at(index);
                next.gram[i][j] = base;
                next.gram_carry.0.remove(&index);
                if !part.is_zero() {
                    released.push((Carrier::Gram, index, part));
                }
            }
        }
        if released.is_empty() {
            return Ok(None);
        }
        let form = SymmetricForm::from_rows(next.gram.clone()).map_err(|_| HnnError::Unadmitted {
            reason: "a reduced Gram is a symmetric form",
        })?;
        if inertia(&form).positive != n {
            return Err(HnnError::Unadmitted {
                reason: "a reduced Gram whose exact inertia certifies it positive definite",
            });
        }
        let (chart, _) = self.chart.reduced(&next.gram, rule)?;
        next.chart = match &self.symmetry {
            Some(symmetry) => chart.symmetrized(&next.gram, symmetry, rule)?.0,
            None => chart,
        };
        if let Some(symmetry) = &next.symmetry {
            next.admits_symmetry(symmetry)?;
        }
        Ok(Some((next, closed, released)))
    }

    /// [definition; agent-inferred, October 11; the forgetting record §4] **The diagonal probe of
    /// the next update at an address**: the unit step's alignment `a = Σ w ⟨g, D f⟩` that
    /// [`NormalLaw::prepare`] reads for one arrival of unit weight, the unit feature `e_i` and the unit
    /// covector on the map's first row. It is `(X̂′)_ii`, the executed chart of `H + e_i e_iᵀ` at `i`
    /// (exact at the chart's lattice, within its certificate of the inverse): how far the next arrival
    /// at that address moves the map's read at that same address. It does not bound the move at any
    /// other address (the record's §4 counterexample). `None` on a law with no rows, or where a
    /// paired port's family does not hold the coordinate.
    pub(crate) fn probe(&self, coordinate: usize, rule: &ChartRule) -> Result<Option<Rat>, HnnError> {
        let (m, n) = (self.map.rows(), self.map.columns());
        if m == 0 || coordinate >= n {
            return Ok(None);
        }
        let sample = Sample {
            weight: Rat::one(),
            feature: unit(n, coordinate),
            covector: unit(m, 0),
            masses: None,
        };
        let mut at = BudgetedCarry::new(rule.lattice(), 1);
        match self.prepare(&[sample], rule, &mut at) {
            Ok(prepared) => Ok(prepared.map(|prepared| prepared.alignment)),
            Err(HnnError::PairedOutside { .. }) => Ok(None),
            Err(refusal) => Err(refusal),
        }
    }

    /// Whether every entry of `W` and `H` lies on the lattice.
    fn on_lattice(&self, lattice: &Lattice) -> bool {
        coarsening::map_on_lattice(self, *lattice)
            && self.gram.iter().flatten().all(|value| lattice.contains(value))
    }
}

/// [definition; agent-inferred, October 4; the
/// [prior carry's design](../../../../research/records/2026-10-04_THE_RECEIVING_PRIOR_IS_CARRIED_BESIDE_ITS_GRAM_AND_MOVES_TO_THE_CODES_CELL.md)
/// §2] **The receiving prior's carried pair**: the prequential code's alignment `a = A₀ + A₁ ln 2`
/// and curvature `V = S ln 2` at the map in force, and the `k` the declaration founded the prior at.
/// A window's readings add their terms ([`prequential_terms`]) to `A₀` and `S`; only a move of the
/// prior changes `A₁` ([`LocatedPrior::rebased`]). The pair after two windows is read from the pair
/// after the first, so no reading is kept (Lean `HNN/PriorCarry.{carried_append, carried_eq_sum}`).
///
/// [definition; agent-inferred, October 12; the ring columns record §5l] **Carried on its lattice.** The
/// exact sums grow without bound in their bits (the faces' masses are not dyadic; 17,243 bits of `S`
/// after 6,144 deposits on the joined bank), so each is carried as a dyadic value with a slack,
/// `|A − Â| ≤ e`: a read rounds onto the locus's carry lattice and adds the rounding to the slack
/// (`HNN/PriorCarry.carried_read_slack`), a rebase scales both. The member decides every sign
/// `r + t ln 2` on the enclosure (`enclosed_form_low`, `enclosed_form_high`) and holds where the
/// enclosure meets zero, so a decided member is the exact pair's.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LocatedPrior {
    from: u32,
    a0: Rat,
    a1: Rat,
    s: Rat,
    /// The slacks of `(A₀, A₁, S)`.
    slack: [Rat; 3],
}

impl LocatedPrior {
    /// The pair at its founding: no reading yet, at the declared `2^from I`.
    fn founded(from: u32) -> Self {
        Self {
            from,
            a0: Rat::zero(),
            a1: Rat::zero(),
            s: Rat::zero(),
            slack: std::array::from_fn(|_| Rat::zero()),
        }
    }

    /// The pair as text's parts and back: `(from, Â₀, Â₁, Ŝ, slacks)`.
    pub fn parts(&self) -> (u32, &Rat, &Rat, &Rat, &[Rat; 3]) {
        (self.from, &self.a0, &self.a1, &self.s, &self.slack)
    }

    /// The pair from its parts (a continuing state's reading).
    pub fn from_parts(from: u32, a0: Rat, a1: Rat, s: Rat, slack: [Rat; 3]) -> Self {
        Self { from, a0, a1, s, slack }
    }

    /// [definition; agent-inferred, October 12; Codex's review of `2af27353d`] **The pair's exact bits**: its
    /// three carried centres and their three slacks, each value by its numerator's and denominator's bits,
    /// charged to its law's carrier ([`NormalLaw::carrier_bits`]), so the receiving locus's budget and the
    /// resident's state bits count what its decisions read and its save holds.
    pub fn bits(&self) -> u64 {
        [&self.a0, &self.a1, &self.s]
            .into_iter()
            .chain(&self.slack)
            .map(|x| x.numer().bits() + x.denom().bits())
            .sum()
    }

    /// A window's terms `(Σα_t, Σσ_t)` read at the map in force, added and carried onto `unit`'s lattice
    /// (`unit` a positive power of two). Each slack grows by the outward-rounded dyadic bound of its
    /// rounding, `unit` where the sum left the lattice and `0` where it lands on it: the exact rounding
    /// carries the terms' own denominators, so summing it would grow the slack's bits as the sums' did.
    pub(crate) fn read(&mut self, (alignment, curvature): &(Rat, Rat), unit: &Rat) {
        let carried = |value: Rat| -> (Rat, Rat) {
            let on = (&value / unit).floor() * unit;
            let bound = if on == value { Rat::zero() } else { unit.clone() };
            (on, bound)
        };
        let (a0, r0) = carried(&self.a0 + alignment);
        let (s, rs) = carried(&self.s + curvature);
        self.a0 = a0;
        self.s = s;
        self.slack[0] += r0;
        self.slack[2] += rs;
    }

    /// **The pair rebased to the member `x`** (Lean `HNN/PriorCarry.rebaseAt`, `model_rebase`):
    /// `(a, V) ↦ (x (a − (x − 1) V), x² V)`, which in the exact representation is
    /// `(A₀, A₁, S) ↦ (x A₀, x (A₁ − (x − 1) S), x² S)`.
    pub(crate) fn rebased(&self, x: &Rat) -> Self {
        let one = Rat::one();
        let (ax, shift) = (x.abs(), (x - &one).abs());
        let [e0, e1, es] = &self.slack;
        Self {
            from: self.from,
            a0: x * &self.a0,
            a1: x * (&self.a1 - (x - &one) * &self.s),
            s: x * x * &self.s,
            slack: [&ax * e0, &ax * (e1 + &shift * es), x * x * es],
        }
    }

    /// **The member the pair locates** (the design §3), as the exponent `j` of `x = 2^j` with the
    /// prior at `k` (member `x` is the prior `2^(k − j)`), or the reason it holds. Every comparison
    /// is the sign of an `r + t ln 2`, read through `ln 2`'s enclosure: a sign inside it holds `k`.
    /// - `S = 0`: no curvature locates nothing.
    /// - `V + a ≤ 0`: the code falls toward the zero map at every member, so no member codes least;
    ///   one member, `j = −1`, the least move the evidence asks, held at the carrier's residual
    ///   shift (`PriorHeld::Carrier`).
    /// - Otherwise the `j` whose cell `3x/4 ≤ 1 + a/V ≤ 3x/2` holds the Newton point, the code-least
    ///   member (Lean `HNN/PriorCarry.grid_member_best_zpow`), with `k − j` floored at `0`: on the
    ///   members the code descends up to the cell, so `2^0` codes least among the admitted ones.
    pub(crate) fn member(&self, k: u32) -> Result<(i64, Option<PriorHeld>), HnnError> {
        // The read floors onto the grain and a rebase scales by `x² > 0`, so the carried `Ŝ ≤ S`: a zero `Ŝ`
        // with no slack is no curvature, and a zero `Ŝ` with a slack is curvature the grain did not resolve
        // (sub-grain readings, bounded by the slack), held rather than read as none.
        if self.s.is_zero() {
            let held = if self.slack[2].is_zero() {
                PriorHeld::NoCurvature
            } else {
                PriorHeld::Undecided
            };
            return Ok((0, Some(held)));
        }
        let ln2 = crate::hnn::executed::ln_two()?;
        // Whether `r + t ln 2 ≤ 0` for the exact pair, read on the carried pair's enclosure: `r` and `t`
        // within `E_r` and `E_t` of their carried values and `ln 2` within its enclosure
        // (`HNN/PriorCarry.{enclosed_form_low, enclosed_form_high}`); `None` where it meets zero.
        let at_most_zero = |(r, er): (Rat, Rat), (t, et): (Rat, Rat)| -> Option<bool> {
            let (at_lower, at_upper) = (&t * &ln2.lower, &t * &ln2.upper);
            let spread = &et * &ln2.upper;
            let low = &r - &er - &spread + at_lower.clone().min(at_upper.clone());
            let high = &r + &er + &spread + at_lower.max(at_upper);
            match (low.is_positive(), high.is_positive()) {
                (false, false) => Some(true),
                (true, true) => Some(false),
                _ => None,
            }
        };
        let [e0, e1, es] = &self.slack;
        let (a0, a1, s) = (&self.a0, &self.a1, &self.s);
        let two = Rat::from_integer(BigInt::from(2));
        let (three, four) = (
            Rat::from_integer(BigInt::from(3)),
            Rat::from_integer(BigInt::from(4)),
        );
        // V + a ≤ 0 is A₀ + (S + A₁) ln 2 ≤ 0.
        match at_most_zero((a0.clone(), e0.clone()), (s + a1, es + e1)) {
            None => return Ok((0, Some(PriorHeld::Undecided))),
            Some(true) => {
                // No member codes least here (Lean `HNN/PriorMove.exit_down_iterate`: half the map
                // still codes strictly less, and `rebaseAt_add` keeps `V + a ≤ 0` through every
                // halving), so the prior rises one member per deposit until the carrier holds it.
                if k >= RESIDUAL_SHIFT {
                    return Ok((0, Some(PriorHeld::Carrier)));
                }
                return Ok((-1, None));
            }
            Some(false) => {}
        }
        // 2(V + a) ≤ 3xV: the Newton point is at most 3x/2.
        let below_high = |x: &Rat| {
            at_most_zero(
                (&two * a0, &two * e0),
                (
                    &two * s + &two * a1 - &three * x * s,
                    &two * es + &two * e1 + (&three * x).abs() * es,
                ),
            )
        };
        // 3xV ≤ 4(V + a): the Newton point is at least 3x/4.
        let above_low = |x: &Rat| {
            at_most_zero(
                (-(&four * a0), &four * e0),
                (
                    &three * x * s - &four * s - &four * a1,
                    (&three * x - &four).abs() * es + &four * e1,
                ),
            )
        };
        let power = |j: i64| -> Rat {
            let p = BigInt::one() << j.unsigned_abs() as usize;
            if j >= 0 {
                Rat::from_integer(p)
            } else {
                Rat::new(BigInt::one(), p)
            }
        };
        match below_high(&Rat::one()) {
            None => return Ok((0, Some(PriorHeld::Undecided))),
            Some(false) => {
                // The Newton point lies above the unit's cell: the prior falls, at most to 2^0.
                let mut j = 1i64;
                loop {
                    if j > i64::from(k) {
                        return Ok((i64::from(k), Some(PriorHeld::Floor)));
                    }
                    match below_high(&power(j)) {
                        None => return Ok((0, Some(PriorHeld::Undecided))),
                        Some(true) => return Ok((j, None)),
                        Some(false) => j += 1,
                    }
                }
            }
            Some(true) => {}
        }
        match above_low(&Rat::one()) {
            None => Ok((0, Some(PriorHeld::Undecided))),
            Some(true) => Ok((0, None)),
            Some(false) => {
                // The Newton point lies below the unit's cell: the prior rises, as far as the chart's
                // lattice can carry its scale.
                let mut j = -1i64;
                loop {
                    if i64::from(k) - j > i64::from(RESIDUAL_SHIFT) {
                        return Ok((0, Some(PriorHeld::Carrier)));
                    }
                    match above_low(&power(j)) {
                        None => return Ok((0, Some(PriorHeld::Undecided))),
                        Some(true) => return Ok((j, None)),
                        Some(false) => j -= 1,
                    }
                }
            }
        }
    }
}

/// [definition; agent-inferred, October 4; the prior carry's design §3] **Why a located prior's
/// `k` did not move to its member**: a sign inside `ln 2`'s enclosure, a member below `2^0`
/// (moved to `0`), a moved chart that did not certify, a scale the chart's lattice cannot carry,
/// no curvature, a window whose readings are not a face's `q − p̃` (its terms are not read), or
/// (`Comparison`, October 10) a moved candidate the receiving comparison did not admit
/// ([`PriorCertificate`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PriorHeld {
    Undecided,
    Floor,
    Chart,
    /// The shifted Gram plus its retained signed carry is not positive definite.
    CarriedGram,
    Carrier,
    NoCurvature,
    Unread,
    Comparison,
}

/// [definition; agent-inferred, October 10; the
/// [prior certificate record](../../../../research/records/2026-10-10_THE_RECEIVING_PRIORS_MOVE_IS_A_CANDIDATE_CERTIFIED_BY_THE_RECEIVING_COMPARISON.md)
/// §2] **The receiving comparison's certificate of a prior move**: the arrived targets re-read at
/// the held successor (the certified descent, every prior unmoved) and at the moved candidate, each
/// as its population code `L` (ruling A) and its exact phase excess `X` against the arrived target
/// phases, and the admission's decision with the held successor as the producing side
/// ([`crate::hnn::word::continuation::decide`]). The move commits only when it is admitted.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PriorCertificate {
    pub held: (ExactInterval, Rat),
    pub moved: (ExactInterval, Rat),
    pub decision: Result<
        crate::hnn::word::continuation::Admitted,
        crate::hnn::word::continuation::AdmissionRefusal,
    >,
}

/// Whether a deposit moves its located receiving priors (the candidate former) or holds them
/// (the certified descent alone), [`PriorCertificate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PriorStep {
    Move,
    Hold,
}

/// [definition; agent-inferred, October 4; the prior carry's design §3] **One deposit's read of a
/// located prior**: `k` before and after, why it stopped short of its member (`None` when it
/// reached it), and the moved chart's certificate `‖1 − X̂′H′‖∞` where it moved.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PriorMove {
    pub from: u32,
    pub to: u32,
    pub held: Option<PriorHeld>,
    pub certificate: Option<Rat>,
}

impl NormalLaw {
    /// **The located prior read and moved** (the prior carry's design §3), after a deposit added its
    /// window's terms: the member the pair locates ([`LocatedPrior::member`]) and, when it differs
    /// from the prior in force, one atomic successor. With `x = 2^(k − k′)`:
    /// - the map the law located (`L(φ)` is the code along `φ W`). Exact mode retains its
    ///   existing carry convention. In bounded mode the live staged residual `s` is part of
    ///   this publication's value: the update `(x − 1)(W + r + s)` gives
    ///   `W′ + r′ + e_final = x(W + r + s)`. Its reference error is consequently
    ///   `E′ = xE + e_final`; only that final residual is emitted and charged;
    /// - the Gram `H′ = H + (2^(k′) − 2^k) I`, the readings' statistic unchanged;
    /// - the chart at scale `k′` ([`SolvedChart::moved`]);
    /// - the pair rebased by `x` ([`LocatedPrior::rebased`]), so its Newton point lands in the unit's
    ///   cell and the law does not move again until new readings move it (Lean
    ///   `HNN/PriorCarry.{newton_rebaseAt, rebase_into_cell}`).
    ///
    /// The shifted full Gram (raw entries plus their original signed carry) must be positive
    /// definite independently of the rounded Gram's chart margin and inverse certificate.
    /// When either admission fails, the unmoved law stands and the read says so. `None` on a
    /// source or contrast law, which carries no pair.
    pub(crate) fn moved_prior(
        &self,
        rule: &ChartRule,
        at: &mut BudgetedCarry,
    ) -> Result<Option<(Self, PriorMove)>, HnnError> {
        let Some(pair) = &self.located else {
            return Ok(None);
        };
        let k = self.chart.scale;
        let (j, held) = pair.member(k)?;
        let unmoved = |held| PriorMove {
            from: k,
            to: k,
            held,
            certificate: None,
        };
        if j == 0 {
            return Ok(Some((self.clone(), unmoved(held))));
        }
        let to = u32::try_from(i64::from(k) - j).map_err(|_| ExactLinearError::ExtentOverflow)?;
        let power = |e: u32| Rat::from_integer(BigInt::one() << e as usize);
        let mut gram = self.gram.clone();
        let n = gram.len();
        if gram.iter().any(|row| row.len() != n) {
            return Ok(Some((self.clone(), unmoved(Some(PriorHeld::CarriedGram)))));
        }
        let shift = power(to) - power(k);
        for (i, row) in gram.iter_mut().enumerate() {
            row[i] += &shift;
        }
        if !self.carried_gram_positive(&gram) {
            return Ok(Some((self.clone(), unmoved(Some(PriorHeld::CarriedGram)))));
        }
        let Ok((chart, _)) = self.chart.moved(&gram, to, rule) else {
            return Ok(Some((self.clone(), unmoved(Some(PriorHeld::Chart)))));
        };
        let x = if j > 0 {
            power(j as u32)
        } else {
            Rat::new(BigInt::one(), BigInt::one() << j.unsigned_abs() as usize)
        };
        let (m, n) = (self.map.rows(), self.map.columns());
        let mut map_carry = self.map_carry.clone();
        let mut map = self.map.entries().to_vec();
        // The map's value is its lattice entry with its carried remainder, so the move deposits
        // `(x − 1)(W + r)`. In Exact mode its existing emitted-stroke convention
        // is unchanged. Bounded mode transports the still-live staged residual
        // as well, so the new reference is x(W+r+e_stage)-e_next.
        let update: Vec<Rat> = map
            .iter()
            .enumerate()
            .map(|(i, w)| {
                let mut value=w+map_carry.at(i);
                // In bounded mode e is a live same-publication carry, not an
                // already emitted historical event. Transport it with V. Since
                // carried_entry reinjects e, this update gives x(V+e)-e_next.
                if self.receiving_release.is_some() {
                    value+=at.staged.get(&(Carrier::Map,i))
                        .map_or_else(Rat::zero,|(e,_)|e.clone());
                }
                (&x-Rat::one())*value
            })
            .collect();
        // Read the staged residual BEFORE the prior step reinjects it. The
        // resulting candidate owns the transported error family as well as W/r.
        let mut transported_release = self.receiving_release.clone();
        if let Some(state)=transported_release.as_mut() { state.transport(&x)?; }
        coarsening::deposit_map_releasing(&mut map_carry, at, self.map_codec, self.receiving_release.is_some(), &mut map, &update)?;
        let certificate = chart.certificate().clone();
        // The phase statistics are the readings' own sums: a move of the prior (the ridge, the map's
        // value, the chart and the pair) changes none of them.
        let moved = Self {
            map: flat_matrix(m, n, map)?,
            map_codec: self.map_codec,
            receiving_release: transported_release,
            carrier: self.carrier,
            gram,
            chart,
            map_carry,
            gram_carry: self.gram_carry.clone(),
            located: Some(pair.rebased(&x)),
            phase: self.phase.clone(),
            symmetry: self.symmetry.clone(),
        };
        Ok(Some((
            moved,
            PriorMove {
                from: k,
                to,
                held,
                certificate: Some(certificate),
            },
        )))
    }
}

/// [definition; agent-inferred, October 4; the prior carry's design §2] **A window's prequential
/// terms at the receiving map in force**: with `δ_t = W z_t` the read of reading `z_t` through the
/// map before the window's deposit (every read of one word's return is read through that map), its
/// covector `g_t = q − p̃` and masses `p̃` as [`face_masses`] reads them (the producer's own where it
/// carries them, [`Sample::masses`]; [`receiving_fisher_face`] and [`receiving_class_metric`] read the
/// same),
/// `(Σ_t w_t ⟨g_t,Re, δ_t,Re⟩, Σ_t |w_t| Var_p̃_t(δ_t,Re))`: the code's alignment and its curvature
/// in units of `ln 2`. The pair takes the class part only: its law is the code in bits, whose
/// Hessian in the class exponents is `ln 2 (diag p − p pᵀ)`; the phase pairing belongs to the
/// phase comparison. `None` where a covector is not a face's `q − p̃`.
pub fn prequential_terms(samples: &[Sample], map: &ExactRatMatrix) -> Option<(Rat, Rat)> {
    let (mut alignment, mut curvature) = (Rat::zero(), Rat::zero());
    for sample in samples.iter().filter(|s| !s.weight.is_zero()) {
        let masses = face_masses(sample)?;
        let read: Vec<Rat> = (0..map.rows())
            .step_by(2)
            .map(|i| {
                (0..map.columns())
                    .map(|j| map.get(i, j).expect("in range") * &sample.feature[j])
                    .sum()
            })
            .collect();
        let mean: Rat = masses.iter().zip(&read).map(|(p, d)| p * d).sum();
        let second: Rat = masses.iter().zip(&read).map(|(p, d)| p * d * d).sum();
        alignment += &sample.weight
            * sample
                .covector
                .iter()
                .step_by(2)
                .zip(&read)
                .map(|(g, d)| g * d)
                .sum::<Rat>();
        curvature += sample.weight.abs() * (second - &mean * &mean);
    }
    Some((alignment, curvature))
}

/// [definition; agent-inferred, October 8] **A receiving sample's face masses `p̃`**: the descent
/// covector is `q − p̃` on its class (even) entries, one equation in two distributions, so the masses
/// are the face's own where the producer carries them ([`Sample::masses`]), and otherwise
/// `p̃ = q − covector` with `q` the one-hot target at the class whose entry is positive.
/// - **Carried masses** are read as they stand when they are a distribution over the covector's
///   classes (one entry per class, none negative, summing to one exactly), and refused (`None`)
///   otherwise: a producer's own `p̃` that is not a distribution is a defect, and is not reread as a
///   one-hot face. This is the only reading of a soft observed target, whose `q` is no class.
/// - **Uncarried masses** are the one-hot reconstruction, unchanged. It is exact for a one-hot `q`
///   and wrong for a soft one (see [`Sample::masses`]: `p̃ = (½, ½)` against `q = (⅔, ⅓)` is read
///   as `(⅚, ⅙)`), which is why a soft producer carries its masses.
///
/// `None` where the sample is not a face's (a covector that is not `q − p̃`).
pub(crate) fn face_masses(sample: &Sample) -> Option<Vec<Rat>> {
    let covector = &sample.covector;
    if let Some(carried) = &sample.masses {
        let classes = covector.iter().step_by(2).count();
        return (carried.len() == classes
            && !carried.iter().any(Signed::is_negative)
            && carried.iter().sum::<Rat>() == Rat::one())
        .then(|| carried.clone());
    }
    let mut masses: Vec<Rat> = covector.iter().step_by(2).map(|c| -c).collect();
    // One class: its only face is the unit mass, and its magnitude entry `q − p̃ = 1 − 1` is zero,
    // so no entry marks the target (Epime's review, October 8: a single-class phase comparison).
    if masses.len() == 1 {
        return masses[0].is_zero().then(|| vec![Rat::one()]);
    }
    if let Some(target) = (0..masses.len()).find(|&c| masses[c].is_negative()) {
        masses[target] += Rat::one();
    }
    if masses.iter().any(Signed::is_negative) || masses.iter().sum::<Rat>() != Rat::one() {
        return None;
    }
    Some(masses)
}

/// [definition; agent-inferred, October 8] **A receiving window's phase comparisons absorbed into the
/// law's exact statistics** ([`PhaseStatistics::absorb`], one fixed-size sum per class, no reading
/// kept). The receiving map `W` has realified rows, `W_(2c)` the class's magnitude and `W_(2c+1)` its
/// doubled phase: the produced face's phase is `φ_p,c = Im(W f)_c / 2` turns (the tree face's grain
/// logits are real, `hnn::receiving::grain_logits`), so `pred_c = W_(2c+1) · f = 2 φ_p,c`. The
/// comparison's descent covector `g` is the negated `R⁻¹dR` of `hnn::ratio`
/// (`ReceivingFaceRatio::covector`, and `HolonRatio::covector` at the one-hot target, negated by
/// `reference::compose_return`):
///
/// ```text
/// g_(2c)   = q_c − p̃_c                              the magnitude part, p̃ the face's odometer masses
/// g_(2c+1) = + q_c Δ_c / 2 ,  Δ_c = φ_q,c − φ_p,c     the phase part, on the unwrapped branch
/// ```
///
/// so the observed mass is `q_c = p̃_c + g_(2c)` and the observed phase, lifted onto the produced
/// phase's branch and doubled, is
///
/// ```text
/// t_c = 2 φ_q,c = pred_c + 2 Δ_c = pred_c + 4 g_(2c+1) / q_c      where q_c > 0
/// t_c = pred_c                                                    where q_c = 0 (it carries zero weight)
/// ```
///
/// The reading `(w, f, q, t)` is absorbed with `map` the map **in force before the deposit**: the one
/// the faces were produced by and [`prequential_terms`] reads. Only a reading that reached the locus
/// is absorbed, as [`NormalLaw::prepare`] reads one (nonzero weight, a nonzero feature: the Gram
/// `H` and these sums are over the same readings), and only a face's (the masses [`face_masses`]
/// reads: a covector that is not `q − p̃` has no phase comparison and is not absorbed, as it
/// leaves the prior unread). A map without a phase row per class has no phase comparison, and a face
/// of no observed mass (a one-hot reconstruction with no positive entry) compares no class.
/// Refused, typed: a face of negative weight, of a negative observed mass (the regression's weights
/// `w q_c` are nonnegative) or of observed masses that are no distribution (a producer's carried
/// `p̃` that its covector contradicts), and any refusal of the statistics themselves (a shape off
/// the law's). The caller absorbs into the deposit's own successor, which a refusal discards whole,
/// so the published law never holds a partial window.
pub(crate) fn absorb_phase(
    phase: &mut PhaseStatistics,
    map: &ExactRatMatrix,
    samples: &[Sample],
) -> Result<(), HnnError> {
    let (rows, columns) = (map.rows(), map.columns());
    let four = Rat::from_integer(BigInt::from(4));
    for sample in samples {
        if sample.weight.is_zero() || sample.feature.iter().all(|x| x.is_zero()) {
            continue;
        }
        let Some(masses) = face_masses(sample) else {
            continue;
        };
        if 2 * masses.len() != rows {
            continue;
        }
        if sample.covector.len() != rows || sample.feature.len() != columns {
            return Err(HnnError::Shape {
                what: "a receiving sample (feature, covector) against the map in force",
                expected: columns + rows,
                found: sample.feature.len() + sample.covector.len(),
            });
        }
        if sample.weight.is_negative() {
            return Err(HnnError::Unadmitted {
                reason: "a receiving face of negative weight has no phase statistics",
            });
        }
        let observed: Vec<Rat> = masses
            .iter()
            .enumerate()
            .map(|(class, produced)| produced + &sample.covector[2 * class])
            .collect();
        if observed.iter().any(Signed::is_negative) {
            return Err(HnnError::Unadmitted {
                reason: "a receiving face whose observed mass is negative",
            });
        }
        if observed.iter().all(|mass| mass.is_zero()) {
            continue;
        }
        if observed.iter().sum::<Rat>() != Rat::one() {
            return Err(HnnError::Unadmitted {
                reason: "a receiving face whose observed masses are no distribution",
            });
        }
        let doubled: Vec<Rat> = observed
            .iter()
            .enumerate()
            .map(|(class, mass)| {
                let predicted: Rat = (0..columns)
                    .map(|j| map.get(2 * class + 1, j).expect("in range") * &sample.feature[j])
                    .sum();
                if mass.is_positive() {
                    &predicted + &four * &sample.covector[2 * class + 1] / mass
                } else {
                    predicted
                }
            })
            .collect();
        phase
            .absorb(&sample.weight, &sample.feature, &observed, &doubled)
            .map_err(|_| HnnError::Unadmitted {
                reason: "the receiving law's phase statistics refuse a reading",
            })?;
    }
    Ok(())
}

/// [definition; agent-inferred] **A normal law's step prepared at its unit step**
/// ([`NormalLaw::prepare`]): the law with its Gram and chart carried (its map not yet moved), the
/// unit step `D` in the integral chart, its alignment `a`, its feature moves `b`, the lattice's
/// covector scale `c`, the Schur norms of `D`, the released residual's factor at the unit step, and
/// the chart's refinement.
pub(crate) struct PreparedStep {
    /// The original comparison paired with this actual unit direction, before
    /// any certificate-only odometer correction. This is not measured code gain.
    original_alignment: Rat,
    /// The already-read direct receiving odometer bound; None is unavailable.
    odometer_defect: Option<Rat>,
    /// The map and pair grain before pass one carried the Gram/chart. Pass two's phase absorption
    /// and located-prior move read these source values while applying the prepared successor.
    source_map: ExactRatMatrix,
    source_pair_unit: Rat,
    law: NormalLaw,
    unit: IntegralMatrix,
    alignment: Rat,
    moves: Rat,
    covector: Rat,
    shares: Rat,
    unit_norms: (Rat, Rat),
    refinement: Refinement,
    target: Rat,
    rule: ChartRule,
}

impl PreparedStep {
    /// The native map component of pass two's successor. The complete receiving action is
    /// `native_successor`, which adds the phase and located-prior operations as well.
    fn map_successor(
        &self,
        step: &Rat,
        at: &mut BudgetedCarry,
    ) -> Result<NormalLaw, HnnError> {
        let _cost=migration_profile::Span::begin("normal.map_successor",None);
        let (m, n) = (self.law.map.rows(), self.law.map.columns());
        let mut next = self.law.clone();
        let scale_cost=migration_profile::Span::begin("normal.scaled_chart",None);
        let update = self.unit.scaled_parts(step);
        drop(scale_cost);
        let mut map = next.map.entries().to_vec();
        // Native unit tests compare the SAME producing operands with the original
        // canonical-Rat writer. Release builds execute only the direct writer below.
        #[cfg(test)]
        let reference = {
            let mut carry = next.map_carry.clone();
            let mut at = at.clone();
            let mut map = map.clone();
            let update:Vec<Rat> = self.unit.scaled_rows(step).into_iter().flatten().collect();
            coarsening::deposit_map_releasing(&mut carry,&mut at,next.map_codec,
                next.receiving_release.is_some(),&mut map,&update)?;
            (carry,at,map)
        };
        let split_cost=migration_profile::Span::begin("normal.map_split",None);
        coarsening::deposit_map_parts(&mut next.map_carry, at, next.map_codec, next.receiving_release.is_some(), &mut map, &update)?;
        drop(split_cost);
        #[cfg(test)]
        {
            assert_eq!((&next.map_carry,&*at,&map),(&reference.0,&reference.1,&reference.2));
            for (a,b) in map.iter().zip(&reference.2)
                .chain(next.map_carry.0.values().zip(reference.0.0.values()))
                .chain(at.staged.values().map(|(r,_)|r).zip(reference.1.staged.values().map(|(r,_)|r))) {
                assert_eq!((a.numer(),a.denom()),(b.numer(),b.denom()));
            }
        }
        next.map = flat_matrix(m, n, map)?;
        if let Some(symmetry) = &next.symmetry
            && let Some((column, partner, row)) = symmetry.first_failure(&next.map)?
        {
            return Err(HnnError::PairedPort {
                column,
                partner,
                row,
            });
        }
        Ok(next)
    }

    /// The complete native normal-law action shared by pass two and finite candidate preview:
    /// carried Gram/chart and map step, receiving phase absorption through the source map, then
    /// located-pair read and prior movement through the same staged locus carry.
    fn native_successor(
        &self,
        step: &Rat,
        at: &mut BudgetedCarry,
        kind: LinearLocus,
        samples: &[Sample],
        terms: &Option<Option<(Rat, Rat)>>,
        prior: PriorStep,
    ) -> Result<(NormalLaw, ChartReading), HnnError> {
        let (mut next, mut reading) = self.stepped(step, at)?;
        let phase_cost=migration_profile::Span::begin("normal.phase_absorption",None);
        if matches!(kind, LinearLocus::Receiving(_))
            && let Some(phase) = next.phase.as_mut()
        {
            absorb_phase(phase, &self.source_map, samples)?;
        }
        drop(phase_cost);
        let _prior_cost=migration_profile::Span::begin("normal.located_prior",None);
        match (&mut next.located, terms) {
            (Some(pair), Some(Some(window))) => {
                pair.read(window, &self.source_pair_unit);
                match prior {
                    PriorStep::Move => {
                        if let Some((moved, read)) = next.moved_prior(&self.rule, at)? {
                            next = moved;
                            reading.prior = Some(read);
                        }
                    }
                    PriorStep::Hold => {
                        let k = next.chart.scale;
                        let (j, held) = pair.member(k)?;
                        reading.prior = Some(PriorMove {
                            from: k,
                            to: k,
                            held: if j == 0 {
                                held
                            } else {
                                Some(PriorHeld::Comparison)
                            },
                            certificate: None,
                        });
                    }
                }
            }
            (Some(_), _) => {
                let k = next.chart.scale;
                reading.prior = Some(PriorMove {
                    from: k,
                    to: k,
                    held: Some(PriorHeld::Unread),
                    certificate: None,
                });
            }
            (None, _) => {}
        }
        Ok((next, reading))
    }

    /// **The step taken at `η`** (module header, "The certified step"): `ΔW = η D` carried onto `W`
    /// at the locus's budgeted carry, with the chart's reading: its certificate and the released prox
    /// residual `ρ = ηG(1 − X̂H')` by `‖ρ‖∞ ≤ η Σ_t |w| ‖g_t‖∞ ‖f_t‖₁ · δ`.
    pub(crate) fn stepped(
        &self,
        step: &Rat,
        at: &mut BudgetedCarry,
    ) -> Result<(NormalLaw, ChartReading), HnnError> {
        let next = self.map_successor(step, at)?;
        let released = next.chart.certificate() * step * &self.shares;
        let reading = ChartReading {
            exponent: next.chart.exponent(),
            target: self.target.clone(),
            warm: self.refinement.warm.clone(),
            certificate: next.chart.certificate().clone(),
            refinements: self.refinement.refinements,
            cold: self.refinement.cold,
            read: self.rule.read(&released),
            released,
            residual_bits: self.refinement.residual_bits,
            residual_workspace_bits: self.refinement.residual_workspace_bits,
            precision: self.refinement.precision.clone(),
            prior: None,
        };
        Ok((next, reading))
    }
}

/// [definition; agent-inferred, October 9] **A Gram update symmetrized by a paired port's pairing**:
/// `½(ΔH + Σ ΔH Σ)` on the flat `n × n` update, `Σ` acting by `σ` on the family and the identity
/// outside it (`hnn::paired`, "The paired deposit").
fn symmetrized_gram(n: usize, update: &[Rat], symmetry: &PortSymmetry) -> Vec<Rat> {
    let half = Rat::new(BigInt::one(), BigInt::from(2));
    (0..n * n)
        .map(|k| {
            let (i, j) = (k / n, k % n);
            let image = &update[symmetry.column(i) * n + symmetry.column(j)];
            (&update[k] + image) * &half
        })
        .collect()
}

/// **`Σ_t w_t f_t f_tᵀ` in the integral chart**: each feature charted once, the numerators summed
/// over integers on the terms' common denominator, and each entry of the upper triangle normalized
/// once; the form is symmetric, so the lower triangle is its mirror. Each row of the upper triangle
/// reads only the shared features and writes only its own entries: the rows run together
/// (`hnn::realization`).
fn gram_sum<'a>(n: usize, terms: impl IntoIterator<Item = (&'a Rat, &'a Chart)>) -> Vec<Rat> {
    let terms: Vec<(&Rat, &Chart, BigInt)> = terms
        .into_iter()
        .map(|(weight, feature)| (weight, feature, weight.denom() * &feature.1 * &feature.1))
        .collect();
    let denominator = terms
        .iter()
        .fold(BigInt::one(), |common, (.., scale)| lcm(&common, scale));
    let factors: Vec<BigInt> = terms
        .iter()
        .map(|(weight, _, scale)| weight.numer() * (&denominator / scale))
        .collect();
    let rows: Vec<Vec<Rat>> = (0..n)
        .into_par_iter()
        .map(|i| {
            let mut numerators = vec![BigInt::zero(); n - i];
            for ((_, (values, _), _), factor) in terms.iter().zip(&factors) {
                if values[i].is_zero() {
                    continue;
                }
                let left = &values[i] * factor;
                for j in i..n {
                    if !values[j].is_zero() {
                        numerators[j - i] += &left * &values[j];
                    }
                }
            }
            numerators
                .into_iter()
                .map(|numerator| {
                    if numerator.is_zero() {
                        Rat::zero()
                    } else {
                        Rat::new(numerator, denominator.clone())
                    }
                })
                .collect()
        })
        .collect();
    let mut entries = vec![Rat::zero(); n * n];
    for (i, row) in rows.into_iter().enumerate() {
        for (offset, value) in row.into_iter().enumerate() {
            let j = i + offset;
            if value.is_zero() {
                continue;
            }
            entries[j * n + i] = value.clone();
            entries[i * n + j] = value;
        }
    }
    entries
}

/// **The factor step's update `rate · g`**, the canonical product of two reduced ratios:
/// `(a/b)(c/d) = (a/g₁ · c/g₂) / (b/g₂ · d/g₁)` with `g₁ = gcd(a, d)`, `g₂ = gcd(c, b)`, the same
/// reduced value as `Ratio`'s product.
///
/// [definition; agent-inferred] The rate `η_x / h_x` is a small lattice ratio and the gradient
/// entry a large one (thousands of bits, from the pullback), so each cross `gcd` pairs a small
/// operand with a large one. It is read by Euclid's remainder first (`crate::ratio::gcd`), which
/// costs the large operand's size once; the binary `gcd` behind `Ratio`'s product halves the large
/// operand a bit at a time, paying its full size on every step. The value is `Ratio`'s (receipt:
/// the equality run of the notebook's `hnn_lattice_growth`, retired at `2d34b819`, which
/// recomputed every factor update as `Ratio`'s product, [`NormalLaw::deposited`]).
fn rate_times(rate: &Rat, value: &Rat) -> Rat {
    if rate.is_zero() || value.is_zero() {
        return Rat::zero();
    }
    let first = crate::ratio::gcd(rate.numer(), value.denom());
    let second = crate::ratio::gcd(value.numer(), rate.denom());
    Rat::new_raw(
        (rate.numer() / &first) * (value.numer() / &second),
        (rate.denom() / &second) * (value.denom() / &first),
    )
}

/// `rate · G` entry by entry ([`rate_times`]).
fn rate_matrix(rate: &Rat, matrix: &ExactRatMatrix) -> Result<ExactRatMatrix, HnnError> {
    let entries: Vec<Rat> = matrix
        .entries()
        .iter()
        .map(|x| rate_times(rate, x))
        .collect();
    flat_matrix(matrix.rows(), matrix.columns(), entries)
}

fn rows_matrix(rows: &[Vec<Rat>]) -> ExactRatMatrix {
    let columns = rows.first().map_or(0, Vec::len);
    ExactRatMatrix::shaped(rows.len(), columns, rows.to_vec()).expect("rows of one width")
}

fn bits(value: &Rat) -> u64 {
    value.numer().bits() + value.denom().bits()
}

// -------------------------------------------------------------------------------------------
// the material

#[derive(Clone, Debug, PartialEq, Eq)]
struct RingMaterial {
    standing: Vec<Rat>,
    standing_scale: Rat,
    passive: ExactRatMatrix,
    passive_scale: Rat,
    contrast: NormalLaw,
    slices: Vec<(Vec<Rat>, Vec<Rat>)>,
    slice_scale: Rat,
    source: Option<NormalLaw>,
    pairs: Vec<(usize, PairPort)>,
    pair_scale: Rat,
    receiving: Option<NormalLaw>,
    /// The receiving parametron's landmark tree (`compression::landmark::context`), on a receiving ring.
    tree: Option<Landmarks>,
    /// The receiver's population over the tree's face and the combined face (ruling A; THE_REBUILD
    /// U1, `hnn::receiving::receiving_population`), on a receiving ring: their likelihoods.
    population: Option<PortPopulation>,
    /// The ring's loaded resonator: immutable base forms with learned scalar amplitudes.
    resonator: Option<ResonatorMaterial>,
    /// The four factor-family statistics for its squared gain coordinates.
    resonator_scales: Vec<Rat>,
    /// The hop at which every candidate resonator material is certified.
    resonator_step: Option<Rat>,
    /// [definition; agent-inferred, September 30] **The source navigator's transport modulus**
    /// `ρ_g ∈ (0, 1]` a tick (`hnn::moment`, "One passage, its transported weights"): a crossing
    /// `a` ticks old is carried to the reading frame at `ρ^a`. One (a rotation, nothing lost) at the
    /// founding; part of the source port's locus, on its lattice.
    transport: Rat,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct ContactMaterial {
    storage: ExactRatMatrix,
    stiffness: ExactRatMatrix,
    dissipation: ExactRatMatrix,
    scales: [Rat; 3],
    /// A declared boost (campaign 2, `hnn::contact`): the stiffness factor's column signs and the
    /// certification context its every solve is checked in.
    boost: Option<Boost>,
    /// The declared surface-storage density `γ` of the contact's break law (#31).
    surface: Option<Rat>,
}

fn factor_matrix(material: &ContactMaterial, family: usize) -> Result<&ExactRatMatrix, HnnError> {
    match family {
        0 => Ok(&material.storage),
        1 => Ok(&material.stiffness),
        2 => Ok(&material.dissipation),
        _ => Err(HnnError::Realization {
            what: "a channel factor family is storage, stiffness or dissipation",
        }),
    }
}

fn same_joint_raw_material(
    a: &Constitution,
    b: &Constitution,
    deposit: &Deposit,
) -> Result<bool, HnnError> {
    let contacts: BTreeSet<usize> = deposit
        .factors()
        .iter()
        .filter_map(|step| match step.gradient.locus() {
            Locus::Channel(contact) => Some(contact),
            _ => None,
        })
        .collect();
    for contact in contacts {
        let (Some(a_contact), Some(b_contact)) = (a.contacts.get(contact), b.contacts.get(contact)) else {
            return Err(HnnError::Unadmitted {
                reason: "a joint raw-material comparison names an existing contact",
            });
        };
        for family in 0..3 {
            if factor_matrix(a_contact, family)? != factor_matrix(b_contact, family)? {
                return Ok(false);
            }
        }
    }
    if let Some(reach) = deposit.reach() {
        let map_a = a
            .rings
            .get(reach.receiver)
            .and_then(|ring| ring.receiving.as_ref())
            .map(NormalLaw::map);
        let map_b = b
            .rings
            .get(reach.receiver)
            .and_then(|ring| ring.receiving.as_ref())
            .map(NormalLaw::map);
        if map_a != map_b {
            return Ok(false);
        }
    }
    Ok(true)
}

/// [definition] **A declared boost**: the signature `σ` of the stiffness factor's columns
/// (`K = b diag(σ) bᵀ`), the conductances the contact can take (`None` when a screw's pitch makes the
/// family infinite; then the signed form must certify every conductance at once) and the hop.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Boost {
    signature: Vec<bool>,
    conductances: Option<Vec<Rat>>,
    step: Rat,
}

impl Boost {
    /// **Certify a boost's material** (Lean `HNN/Contact.contact_boost_solve_or_singular_direction`):
    /// the signed form certifies every conductance at once, or else each admitted conductance's
    /// operator is nonsingular; a refusal carries the singular direction.
    fn certify(&self, contact: usize, material: &ContactMaterial) -> Result<(), HnnError> {
        let storage = gram(&material.storage)?;
        let stiffness = signed_stiffness(&material.stiffness, Some(&self.signature))?;
        let dissipation = gram(&material.dissipation)?;
        if signed_form_certifies(&storage, &stiffness, &dissipation, &self.step)? {
            return Ok(());
        }
        let Some(conductances) = &self.conductances else {
            return Err(HnnError::UncertifiedBoost { contact });
        };
        for conductance in conductances {
            certify_boost(
                contact,
                [&storage, &stiffness, &dissipation],
                conductance,
                &self.step,
            )?;
        }
        Ok(())
    }
}

/// A gradient on a signed factor: `∂⟨K̄, b diag(σ) bᵀ⟩/∂b = (K̄ + K̄ᵀ) b diag(σ)`, the Gram factor's
/// gradient with each column multiplied by its sign.
pub(crate) fn signed_columns(
    gradient: &ExactRatMatrix,
    signature: &[bool],
) -> Result<ExactRatMatrix, HnnError> {
    if signature.len() != gradient.columns() {
        return Err(HnnError::Shape {
            what: "a stiffness signature (one sign per factor column)",
            expected: gradient.columns(),
            found: signature.len(),
        });
    }
    Ok(ExactRatMatrix::shaped(
        gradient.rows(),
        gradient.columns(),
        (0..gradient.rows())
            .map(|i| {
                (0..gradient.columns())
                    .map(|j| {
                        let entry = gradient.get(i, j).expect("in range").clone();
                        if signature[j] { entry } else { -entry }
                    })
                    .collect()
            })
            .collect(),
    )?)
}

/// [definition] **A carried array of a locus**: an array whose entries live on the locus's
/// lattice with their carried remainders. `Map` and `Gram` are a normal law's `W` and `H` (the
/// contrast port's on an element, `E`'s on a source port, `R`'s on a receiving map); the others are
/// the factor families' entries and statistics `h_x`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Carrier {
    Map,
    Gram,
    Passive,
    PassiveScale,
    Slices,
    SliceScale,
    Standing,
    StandingScale,
    Resonator(usize),
    ResonatorScale(usize),
    /// Family 0, 1, 2: the outputs `e`, the current reads `a`, the earlier reads `b`.
    Pair {
        offset: usize,
        family: usize,
    },
    PairScale,
    /// 0, 1, 2: the storage `c`, the stiffness `b`, the dissipation `F`.
    Factor(usize),
    FactorScale(usize),
}

type Carries = BTreeMap<(Locus, Carrier), Carry>;

/// `h_x' = h_x + Σ w|f|²`, carried on the family's lattice: the family's metric, whose unit step is
/// `G_x / h_x'`. Refused when the carried statistic is not positive.
fn advance(
    carries: &mut Carries,
    at: &mut BudgetedCarry,
    key: (Locus, Carrier),
    scale: &mut Rat,
    energy: &Rat,
) -> Result<Rat, HnnError> {
    carries
        .entry(key)
        .or_default()
        .deposit(at, key.1, 0, scale, energy);
    if !scale.is_positive() {
        return Err(HnnError::FactorStatistic {
            locus: key.0,
            statistic: scale.clone(),
        });
    }
    Ok(scale.clone())
}

/// Carry `rate · delta` onto a family of vectors, flat in row order.
fn carried_rows(
    carry: &mut Carry,
    at: &mut BudgetedCarry,
    carrier: Carrier,
    base: &[Vec<Rat>],
    delta: &[Vec<Rat>],
    rate: &Rat,
) -> Vec<Vec<Rat>> {
    let mut index = 0;
    base.iter()
        .zip(delta)
        .map(|(row, drow)| {
            let width = row.len();
            let mut row = row.clone();
            for (i, (x, dx)) in row.iter_mut().zip(drow).enumerate() {
                carry.deposit(at, carrier, index + i, x, &rate_times(rate, dx));
            }
            index += width;
            row
        })
        .collect()
}

/// [definition] **A linear locus** that a deposit's normal law updates.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum LinearLocus {
    /// `E_g`: feature the phase-binned counts `M_g[c]`, covector `P^(c−τ)` of the open's covector.
    SourcePort(usize),
    /// `W_c,g`: feature the contrast `c_t`, covector the element adjoint's `u_t`.
    Contrast(usize),
    /// `R` on ring `g`: feature the rotated anchor, covector the logit covector.
    Receiving(usize),
}

impl LinearLocus {
    pub fn locus(&self) -> Locus {
        match *self {
            LinearLocus::SourcePort(g) => Locus::SourcePort(g),
            LinearLocus::Contrast(g) => Locus::Element(g),
            LinearLocus::Receiving(g) => Locus::ReceivingMap(g),
        }
    }
}

/// [definition] **What reaches one linear locus**: its samples inside its causal diamond.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinearStep {
    pub locus: LinearLocus,
    pub samples: Vec<Sample>,
}

/// [definition] **One reached comparison's deposit into the receiving parametron's landmark tree**
/// (the landmark tree): its receiving ring, the causal address its phase read the tree at
/// (`hnn::receiving::ActiveAddress::phase`) and its target class. The deposit applies the steps of
/// what reached the locus in cell order, each on the paths its address opens (Lean
/// `Compression/Landmark/Context/Tree.landmark_step`), at the receiving locus.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LandmarkStep {
    pub ring: usize,
    pub address: Vec<Letter>,
    pub class: usize,
}

/// [definition] **A factor family's descent direction `G_x`** (the negative gradient of the ratio's
/// log), shaped as the family's factors.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FactorGradient {
    /// The passive factor `f_g` (`W_s = −f fᵀ`).
    Passive {
        ring: usize,
        gradient: ExactRatMatrix,
    },
    /// The slices' `(u_ρ, v_ρ)`.
    Slices {
        ring: usize,
        gradient: Vec<(Vec<Rat>, Vec<Rat>)>,
    },
    /// The standing `q_g`, through the declared lock chart (the class covector carried by the
    /// transpose of the contrast map `q ↦ Δ`), with its chart's **reach**: every ring whose
    /// contrast a move of `q_g` moves (`g` and the other ends of its contacts), each with the
    /// energy `Σ_t |x̄_t|²` of what reached its element, which the certified step's curvature reads
    /// (module header, "The factor families' certified step").
    Standing {
        ring: usize,
        gradient: Vec<Rat>,
        reach: Vec<(usize, Rat)>,
    },
    /// One squared scalar amplitude of a declared resonator base form: `C`, `K`, `D`, or pump.
    Resonator {
        ring: usize,
        family: usize,
        gradient: Rat,
    },
    /// The pair port's outputs `e_ρ`, current reads `a_ρ` and earlier reads `b_ρ`.
    PairPort {
        ring: usize,
        offset: usize,
        outputs: Vec<Vec<Rat>>,
        current: Vec<Vec<Rat>>,
        earlier: Vec<Vec<Rat>>,
    },
    /// `c_a` (`C_a = c cᵀ`).
    Storage {
        contact: usize,
        gradient: ExactRatMatrix,
    },
    /// `b_a` (`K_a = b bᵀ`).
    Stiffness {
        contact: usize,
        gradient: ExactRatMatrix,
    },
    /// `F_a` (`D_a = F Fᵀ`).
    Dissipation {
        contact: usize,
        gradient: ExactRatMatrix,
    },
}

impl FactorGradient {
    /// Every entry of the descent direction, in the family's carry order.
    pub fn entries(&self) -> Box<dyn Iterator<Item = &Rat> + '_> {
        match self {
            FactorGradient::Passive { gradient, .. }
            | FactorGradient::Storage { gradient, .. }
            | FactorGradient::Stiffness { gradient, .. }
            | FactorGradient::Dissipation { gradient, .. } => Box::new(gradient.entries().iter()),
            FactorGradient::Slices { gradient, .. } => {
                Box::new(gradient.iter().flat_map(|(u, v)| u.iter().chain(v)))
            }
            FactorGradient::Standing { gradient, .. } => Box::new(gradient.iter()),
            FactorGradient::Resonator { gradient, .. } => Box::new(std::iter::once(gradient)),
            FactorGradient::PairPort {
                outputs,
                current,
                earlier,
                ..
            } => Box::new(outputs.iter().chain(current).chain(earlier).flatten()),
        }
    }

    pub fn locus(&self) -> Locus {
        match *self {
            FactorGradient::Passive { ring, .. } | FactorGradient::Slices { ring, .. } => {
                Locus::Element(ring)
            }
            FactorGradient::Standing { ring, .. } => Locus::Standing(ring),
            FactorGradient::Resonator { ring, .. } => Locus::Resonator(ring),
            FactorGradient::PairPort { ring, .. } => Locus::SourcePort(ring),
            FactorGradient::Storage { contact, .. }
            | FactorGradient::Stiffness { contact, .. }
            | FactorGradient::Dissipation { contact, .. } => Locus::Channel(contact),
        }
    }

    /// The family the step moves at its locus.
    pub fn family(&self) -> Family {
        match *self {
            FactorGradient::Passive { .. } => Family::Passive,
            FactorGradient::Slices { .. } => Family::Slices,
            FactorGradient::Standing { .. } => Family::Standing,
            FactorGradient::Resonator { family, .. } => Family::Resonator(family),
            FactorGradient::PairPort { offset, .. } => Family::Pair(offset),
            FactorGradient::Storage { .. } => Family::Factor(0),
            FactorGradient::Stiffness { .. } => Family::Factor(1),
            FactorGradient::Dissipation { .. } => Family::Factor(2),
        }
    }
}

/// [definition] **The family a certified step moves at its locus**: a normal law's map (`E_g`, `R`,
/// `W_c`), or one factor family (module header, "The factor families' certified step").
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Family {
    /// A normal law's map `W`.
    Map,
    /// The element's passive factor `f` (`W_s = −f fᵀ`).
    Passive,
    /// The element's skew slices `(u_ρ, v_ρ)`.
    Slices,
    /// The standing `q`, through its lock chart.
    Standing,
    /// A loaded resonator's gain: `C`, `K`, `D` or pump.
    Resonator(usize),
    /// The pair port at its declared offset.
    Pair(usize),
    /// A channel's storage `c`, stiffness `b` or dissipation `F` (0, 1, 2).
    Factor(usize),
}

/// [definition; agent-inferred] A comparison covector's exact componentwise radius on one
/// channel-factor family, in that factor's native row-major entry order. The value is bound to
/// the same `Deposit` as its centre; it is consumed by the joint step certificate against the
/// exact factor displacement that the carry actually applies.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JointDeltaUncertainty {
    locus: Locus,
    family: Family,
    raw_shape: [usize; 2],
    epsilon: Vec<Rat>,
}

/// One bounded test-only observation of the last finite C/K/D candidate before admission.
/// This is transient test instrumentation, not a deposition history or production reading.
#[cfg(test)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct RobustContactCandidateTerm {
    pub(crate) locus: Locus,
    pub(crate) family: Family,
    pub(crate) eta: Rat,
    pub(crate) actual_raw_delta: Vec<Rat>,
    pub(crate) center_pairing: Rat,
    pub(crate) error_defect: Rat,
    pub(crate) robust_lower_unit: Rat,
    pub(crate) receiver_prior: Option<PriorMove>,
}

#[cfg(test)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct RobustContactCandidateProbe {
    /// Last candidate, retained as a convenient direct read for one-family falsifiers.
    pub(crate) locus: Locus,
    pub(crate) family: Family,
    pub(crate) eta: Rat,
    pub(crate) actual_raw_delta: Vec<Rat>,
    pub(crate) center_pairing: Rat,
    pub(crate) error_defect: Rat,
    pub(crate) robust_lower_unit: Rat,
    /// All C/K/D and R candidates re-previewed together in this selector pass.
    pub(crate) candidates: Vec<RobustContactCandidateTerm>,
    /// Scoped CKD families for which the shared selector had no selected step and therefore
    /// verified the identity action, without inventing an eta or gradient.
    pub(crate) unselected_identities: Vec<(Locus, Family, Vec<Rat>)>,
    pub(crate) aggregate_nonzero_contact_delta: bool,
    pub(crate) aggregate_nonzero_receiver_delta: bool,
    pub(crate) joint_holds: Option<bool>,
    /// One final producer-relative receiving-map comparison captured immediately before a
    /// publication mismatch refusal. Test-only, one candidate, no production history.
    pub(crate) final_receiver_expected: Option<Vec<Rat>>,
    pub(crate) final_receiver_actual: Option<Vec<Rat>>,
    pub(crate) preview_receiver_prior: Option<PriorMove>,
    pub(crate) final_receiver_prior: Option<PriorMove>,
}

#[cfg(test)]
thread_local! {
    static LAST_ROBUST_CONTACT_CANDIDATE: std::cell::RefCell<Option<RobustContactCandidateProbe>> = const { std::cell::RefCell::new(None) };
}

/// Clear the one-slot observer before a focused test attempt.
#[cfg(test)]
pub(crate) fn reset_last_robust_contact_candidate() {
    LAST_ROBUST_CONTACT_CANDIDATE.with_borrow_mut(|slot| *slot = None);
}

/// Take the one-slot observer after an attempted deposit, including typed refusal.
#[cfg(test)]
pub(crate) fn take_last_robust_contact_candidate() -> Option<RobustContactCandidateProbe> {
    LAST_ROBUST_CONTACT_CANDIDATE.with_borrow_mut(Option::take)
}

#[cfg(test)]
fn record_robust_contact_candidate(term: RobustContactCandidateTerm) {
    LAST_ROBUST_CONTACT_CANDIDATE.with_borrow_mut(|slot| {
        let nonzero = term.actual_raw_delta.iter().any(|entry| !entry.is_zero());
        let is_contact = matches!(term.locus, Locus::Channel(_))
            && matches!(term.family, Family::Factor(0..=2));
        let is_receiver = matches!(term.locus, Locus::ReceivingMap(_))
            && term.family == Family::Map;
        if let Some(probe) = slot.as_mut() {
            if is_receiver {
                probe.preview_receiver_prior = term.receiver_prior.clone();
            }
            probe.locus = term.locus;
            probe.family = term.family;
            probe.eta = term.eta.clone();
            probe.actual_raw_delta = term.actual_raw_delta.clone();
            probe.center_pairing = term.center_pairing.clone();
            probe.error_defect = term.error_defect.clone();
            probe.robust_lower_unit = term.robust_lower_unit.clone();
            probe.aggregate_nonzero_contact_delta |= is_contact && nonzero;
            probe.aggregate_nonzero_receiver_delta |= is_receiver && nonzero;
            probe.candidates.push(term);
        } else {
            let receiver_prior = term.receiver_prior.clone();
            *slot = Some(RobustContactCandidateProbe {
                locus: term.locus,
                family: term.family,
                eta: term.eta.clone(),
                actual_raw_delta: term.actual_raw_delta.clone(),
                center_pairing: term.center_pairing.clone(),
                error_defect: term.error_defect.clone(),
                robust_lower_unit: term.robust_lower_unit.clone(),
                candidates: vec![term],
                unselected_identities: Vec::new(),
                aggregate_nonzero_contact_delta: is_contact && nonzero,
                aggregate_nonzero_receiver_delta: is_receiver && nonzero,
                joint_holds: None,
                final_receiver_expected: None,
                final_receiver_actual: None,
                preview_receiver_prior: receiver_prior,
                final_receiver_prior: None,
            });
        }
    });
}

#[cfg(test)]
fn record_robust_contact_final_receiver_delta(
    expected: &[Rat],
    actual: &[Rat],
    actual_prior: Option<PriorMove>,
) {
    LAST_ROBUST_CONTACT_CANDIDATE.with_borrow_mut(|slot| {
        if let Some(probe) = slot.as_mut() {
            probe.final_receiver_expected = Some(expected.to_vec());
            probe.final_receiver_actual = Some(actual.to_vec());
            probe.final_receiver_prior = actual_prior;
        }
    });
}

#[cfg(test)]
fn record_robust_contact_identity(locus: Locus, family: Family, delta: Vec<Rat>) {
    LAST_ROBUST_CONTACT_CANDIDATE.with_borrow_mut(|slot| {
        if let Some(probe) = slot.as_mut() {
            probe.unselected_identities.push((locus, family, delta));
        }
    });
}

/// The selector authority carried by a source-bound contact comparison. A recorded or
/// charted ContactCut may use the existing conditional native selector, but this grade does
/// not assert an executed finite-ray or historical-score decrease.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ContactCandidateScope {
    /// The actual ContactCut issued the conditional selector for its recorded/charted pass.
    RecordedConditional {
        source_identity: usize,
        cut: Option<crate::hnn::port::Occurrence>,
        producer_commit: u64,
        opened_at: usize,
        next_tick: usize,
        word_lattice_exponent: Option<u32>,
        recording_ring: Option<usize>,
        recording_kind: Option<crate::hnn::word::RecordingInputKind>,
        /// The existing executed-linear material return freezes the implicit
        /// constitutive defect at the actual rounded midpoint. It does not freeze
        /// solved-output error or differentiate the carried rounding recurrence.
        tangent: ContactTangentScope,
        continuing_solved_output: bool,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ContactTangentScope {
    FrozenImplicitConstitutiveDefect,
}

impl ContactCandidateScope {
    pub(crate) fn recorded_conditional(
        source_identity: usize,
        cut: Option<crate::hnn::port::Occurrence>,
        producer_commit: u64,
        opened_at: usize,
        next_tick: usize,
        word_lattice_exponent: Option<u32>,
        recording_ring: Option<usize>,
        recording_kind: Option<crate::hnn::word::RecordingInputKind>,
        continuing_solved_output: bool,
    ) -> Self {
        Self::RecordedConditional {
            source_identity,
            cut,
            producer_commit,
            opened_at,
            next_tick,
            word_lattice_exponent,
            recording_ring,
            recording_kind,
            tangent: ContactTangentScope::FrozenImplicitConstitutiveDefect,
            continuing_solved_output,
        }
    }
}

impl JointDeltaUncertainty {
    /// A checked componentwise covector radius for one native contact factor.
    pub fn new(
        locus: Locus,
        family: Family,
        raw_shape: [usize; 2],
        epsilon: Vec<Rat>,
    ) -> Result<Self, HnnError> {
        if !matches!(locus, Locus::Channel(_)) || !matches!(family, Family::Factor(0..=2)) {
            return Err(HnnError::Unadmitted {
                reason: "a joint contact uncertainty names one channel C/K/D factor",
            });
        }
        if raw_shape.contains(&0) {
            return Err(HnnError::Unadmitted {
                reason: "a joint contact uncertainty has a nonempty native factor shape",
            });
        }
        let expected = raw_shape[0]
            .checked_mul(raw_shape[1])
            .ok_or(HnnError::CountOverflow)?;
        if epsilon.len() != expected {
            return Err(HnnError::Shape {
                what: "a joint contact uncertainty's row-major native factor entries",
                expected,
                found: epsilon.len(),
            });
        }
        if epsilon.iter().any(|radius| radius.is_negative()) {
            return Err(HnnError::Unadmitted {
                reason: "a joint contact uncertainty has nonnegative exact radii",
            });
        }
        Ok(Self {
            locus,
            family,
            raw_shape,
            epsilon,
        })
    }

    /// The channel and factor family to which this radius is bound.
    pub fn key(&self) -> (Locus, Family) {
        (self.locus, self.family)
    }

    /// The factor's declared native `(rows, columns)` shape.
    pub fn raw_shape(&self) -> [usize; 2] {
        self.raw_shape
    }

    /// Exact nonnegative radius in row-major native factor entry order.
    pub fn epsilon(&self) -> &[Rat] {
        &self.epsilon
    }

    pub(crate) fn stored_bits_checked(&self) -> Option<u64> {
        let shape_bits = self.raw_shape.iter().try_fold(1u64, |total, dimension| {
            total.checked_add(u64::from(usize::BITS - dimension.leading_zeros()).max(1))
        })?;
        self.epsilon.iter().try_fold(shape_bits, |total, value| {
            total
                .checked_add(value.numer().bits())?
                .checked_add(value.denom().bits())
        })
    }
}

impl Family {
    /// Whether a carrier holds this family's moved entries (its values, not its scale or Gram).
    fn carries(self, carrier: &Carrier) -> bool {
        match (self, carrier) {
            (Family::Map, Carrier::Map)
            | (Family::Passive, Carrier::Passive)
            | (Family::Slices, Carrier::Slices)
            | (Family::Standing, Carrier::Standing) => true,
            (Family::Resonator(f), Carrier::Resonator(c))
            | (Family::Factor(f), Carrier::Factor(c)) => f == *c,
            (Family::Pair(o), Carrier::Pair { offset, .. }) => o == *offset,
            _ => false,
        }
    }
}

/// [definition] **One factor step**: the family's descent direction `G_x`, the feature energy
/// `e = Σ_t w|f_t|²` that what reached it adds to the family's statistic `h_x`, and the **covector
/// scale** `c = max_t |g_t|_∞`, the largest entry of the covector one return carries at the
/// family's output (the element's adjoint `u_t` for the element's families and the standing, the
/// transit's solved `r̄_t` for a channel's and a resonator's, the turned opening at a phase for a
/// pair port), which the certified step reads as the linear loci read theirs (module header, "The
/// factor families' certified step"). The continuing contact consumer supplies its explicit
/// `ReachedContactMetric`: current feature energy plus the retained opening columns' squared
/// wave-coordinate norm, and current RHS scale plus the full opening dual's bound in that same
/// chart. This is a declared positive normalization of the reached combined covector, never
/// reconstructed old-passage feature energy or a claimed historical Gauss--Newton Hessian. Its
/// native loaded-ray/joint proposal certificate remains physical proposal admission, with no
/// finite decrease assertion for the historical comparison or the learner's discrete policy.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FactorStep {
    pub gradient: FactorGradient,
    pub energy: Rat,
    pub covector: Rat,
}

/// [definition; agent-inferred] **A deposit's reach** (module header, "The certified step"): what
/// its covectors summed before they reached the loci. The receiving ring its stations read; each
/// station's read tick (the full ticks its change had run when the station read the ring's anchor);
/// each tick at which the source moment entered the change; and the most phases one source moment
/// occupied (the phase-binned counts one injection sums). A word read at its receiving epochs
/// declares one station at each epoch and one entry at `0` (the retired linear readout's refinement
/// of `K` words of `w` ticks read at `m` stations declared `m` stations at `K·w` and entries at
/// `0, w, …, (K−1)w`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reach {
    pub receiver: usize,
    pub stations: Vec<u64>,
    pub entries: Vec<u64>,
    pub phases: u64,
    /// [definition; agent-inferred, October 4; record B §8] **The loci the word's diamond holds**
    /// (`hnn::retention::Diamond::retained` of the word's opened diamond): its rings are those a
    /// walk from an entry to a station passes within the word, and its channels those whose transit
    /// the word reads. A difference stepped at a locus reaches the stations only along such walks, so
    /// every read a deposit makes past its own locus reads these loci alone: the certified step's
    /// medium growth (the contrast ports' `1 + ω`, the reach-read rings' span factor and their
    /// Floquet decisions, a declared boost) and the standing's lobes. Every admitted receiver's
    /// collapse retains them, so a collapse changes no step. The budget `B_Θ` reads the resident's
    /// retention instead ([`Constitution::deposited_within`]).
    pub loci: BTreeSet<Locus>,
}

impl Reach {
    /// Whether the word's diamond holds ring `ring`'s element.
    pub fn reads_ring(&self, ring: usize) -> bool {
        self.loci.contains(&Locus::Element(ring))
    }

    /// `Σ_j (Σ_(n: T_n ≤ T_j) g^(T_j − T_n))² · F(T_j − min_n T_n)`: the re-entries' amplitude gains
    /// summed at every station, for a per-tick amplitude growth `g`, each station's multiplied by
    /// the pumped medium's span factor at its longest span (module header, "The pumped medium's
    /// reach"; Lean `Holon/Deposition.entry_span_gain`). No factor reads the passive medium's.
    pub(crate) fn entry_gain(&self, growth: &Rat, factor: Option<&[Rat]>) -> Rat {
        let powers = Self::powers(growth, self.stations.iter().max().map_or(0, |t| t + 1));
        self.stations
            .iter()
            .map(|&station| {
                let sum: Rat = self
                    .entries
                    .iter()
                    .filter(|&&entry| entry <= station)
                    .map(|&entry| powers[(station - entry) as usize].clone())
                    .sum();
                let square = &sum * &sum;
                let first = self.entries.iter().filter(|&&entry| entry <= station).min();
                match (factor, first) {
                    (Some(factor), Some(&first)) => square * &factor[(station - first) as usize],
                    _ => square,
                }
            })
            .sum()
    }

    /// `Σ_j Σ_(τ < T_j) g^(2(T_j − τ − 1)) F(T_j − τ)`: every tick's energy gain to every station,
    /// each span's multiplied by the pumped medium's span factor (module header, "The pumped
    /// medium's reach"; Lean `Holon/Deposition.station_tick_gain`). No factor reads the passive
    /// medium's.
    pub(crate) fn tick_gain(&self, growth: &Rat, factor: Option<&[Rat]>) -> Rat {
        let top = self.stations.iter().max().copied().unwrap_or(0);
        let powers = Self::powers(&(growth * growth), top);
        // `sums[t] = Σ_(k < t) g^(2k) F(k + 1)`.
        let mut sums = Vec::with_capacity(top as usize + 1);
        sums.push(Rat::zero());
        for (k, power) in powers.iter().enumerate() {
            let next = match factor {
                Some(factor) => sums.last().expect("seeded") + power * &factor[k + 1],
                None => sums.last().expect("seeded") + power,
            };
            sums.push(next);
        }
        self.stations
            .iter()
            .map(|&station| sums[station as usize].clone())
            .sum()
    }

    /// `[1, x, x², …, x^(count − 1)]`, each from the one before.
    fn powers(x: &Rat, count: u64) -> Vec<Rat> {
        let mut powers = Vec::with_capacity(count as usize);
        let mut current = Rat::one();
        for _ in 0..count {
            powers.push(current.clone());
            current *= x;
        }
        powers
    }
}

/// [definition; agent-inferred] **One family's certified step at a deposit** (module header, "The
/// certified step", "The factor families' certified step", "The tightened certificate"): the family
/// it moves, the step with its alignment `a`, its own curvature `C = ½·κ²·b` and covector scale `c`;
/// the gain `κ²` read at the rays' ends, and its parts: the output's moves `b` along the whole ray,
/// the bound `m ≥ √(κ² b)` on its logit move that the joint certificate reads, the readout's
/// certified spectral bound `‖R‖₂²` and the per-tick amplitude growth `1 + ω`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StepReading {
    pub family: Family,
    pub step: CertifiedStep,
    pub gain: Rat,
    pub moves: Rat,
    pub bound: Rat,
    pub readout: Rat,
    pub amplitude: Rat,
    /// `Some(true)` when the bounded actual-candidate preview retained this step and its carry but
    /// changed no raw material coordinate; `Some(false)` when that preview moved it, `None` on a
    /// selector path that does not preview an actual raw displacement.
    pub actual_null: Option<bool>,
    /// The source-issued selector grade. RecordedConditional inherits the old conditional
    /// selector and carries no finite-ray or historical-score decrease authority.
    pub contact_candidate_scope: Option<ContactCandidateScope>,
}

/// [definition; agent-inferred, September 30] **A carried source step's reading**
/// ([`Constitution::stepped_source`]): the step `η`, the unit step's alignment `a` with its returns
/// and its largest absolute column sum, the entries whose lattice coordinate moved, the residuals
/// the carry released (exact), the chart's reading, the certified storage growth, the successor's
/// largest absolute entry of the source port, and its exact bits (over every unreleased locus; the
/// budget reads the resident's retention, record B §8).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourceStep {
    pub step: Rat,
    pub alignment: Rat,
    pub unit: Rat,
    pub stepped: u64,
    pub released: Vec<Rat>,
    pub chart: ChartReading,
    pub storage_growth: Rat,
    pub largest: Rat,
    pub bits: u64,
}

/// [definition; agent-inferred, October 11; the enforcement record §5] **A declared new founding's
/// reading** ([`Constitution::refounded_ports`]): the loci founded anew, and each one's exact bits
/// before and after, in the same order. The learned material it released is the difference.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refounding {
    pub loci: Vec<Locus>,
    pub before: Vec<u64>,
    pub after: Vec<u64>,
}

/// [definition] **What a deposit's publication reads** (module header, "The committed energy bound,
/// enforced at the commit"): the certified storage growth `ε_k` of the storage forms the deposit
/// changes (`Q_(k+1) ⪯ (1 + ε_k) Q_k`; a deposit with none certified is refused) and the product
/// `∏(1 + ε_k)` since the founding; each family's certified step, by locus ([`StepReading`], its
/// family named in it); the
/// successor's per-tick amplitude growth `1 + ω` (the contrast ports' certified bound; `None` when a
/// pumped resonator leaves it uncertified); the commit reached, the successor's exact bits and the
/// budget (which reads the bits of the resident's retention, [`Constitution::deposited_within`]),
/// the loci reached, and the budgeted carry's report: every residual the deposit released (exact
/// and sparse, with its locus, carrier and entry; Lean
/// `HNN/LatticeDeposit.release`), their bits, and the number of entries whose lattice coordinate
/// moved (`q ≠ 0`, review R5); and each normal law's solved chart with the prox residual its chart
/// released ([`ChartReading`], the lattice word); and the cells its reached comparisons deposited
/// into the receiving parametrons' landmark trees (the landmark tree). The release is reported,
/// never silent.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DepositReading {
    pub storage_growth: Rat,
    pub storage_product: Rat,
    pub steps: Vec<(Locus, StepReading)>,
    /// The joint certificate the steps hold together, `s (Σ η m)² ≤ Σ η a` (`None` when no family
    /// stepped).
    pub joint: Option<JointReading>,
    pub amplitude: Option<Rat>,
    pub commit: u64,
    pub bits: u64,
    pub budget: u64,
    pub loci: Vec<Locus>,
    pub released: Vec<(Locus, Carrier, usize, Rat)>,
    pub released_bits: u64,
    /// Exact unresolved C/K/D factor and normalization coordinates in the successor constitution.
    /// This is a transient reading of contemporary material, not an update history or a physical
    /// storage/work claim. The next admitted deposition and lossless rebase consume the same carry.
    pub unresolved_contact_material: Vec<(Locus, Carrier, usize, Rat)>,
    pub stepped: u64,
    /// [definition; agent-inferred, October 2; the
    /// [contact loop record](../../../../research/records/2026-10-02_THE_CONTACT_LOOP_THE_RETURN_REACHES_EVERY_CONTACT_AND_ITS_CHANGE_IS_RELEASED_BEFORE_THE_LATER_CUT.md)]
    /// **The rounding refusals**: every family certified at a step `η > 0` none of whose entries
    /// took a nonzero lattice coordinate, neither at the deposit's grain nor at its channel's refined
    /// grain ([`DepositReading::refined`]), so its constitution did not change at this deposit. Its
    /// physical factor move is retained as an exact remainder below the coarse lattice; other
    /// carriers may also release below their separately declared fine lattice
    /// ([`Constitution::carried_remainders`] says which); it is not necessarily lost. Only a
    /// positively certified family either moves material coordinates or is named here: a reached
    /// family with no admitted step is outside this list. The aggregate `stepped` count includes
    /// applied normal statistics and does not witness a physical factor or storage move.
    pub vanished: Vec<(Locus, Family)>,
    /// [definition; agent-inferred, October 11; the library endgame record §6, L1] **The grain the
    /// vanished moves refined** ([`GrainRefinement`]): every contact channel on which a certified
    /// family at a step `η > 0` took no coordinate at the deposit's grain, re-based within this commit
    /// by the least levels at which its largest carried move takes a coordinate, when every certified
    /// family on the channel vanished at the deposit's grain and the deposit carries the exact word's
    /// loaded witness (`Constitution::deposited_with_contact_spans`); a charted word keeps its grain. A family that landed there leaves `vanished`. A
    /// declared step reproduces the native deposit's refinement; a first-reach scan publishes nothing.
    pub refined: Vec<GrainRefinement>,
    /// [definition; agent-inferred, October 11; the library endgame record's F9] **The channels whose
    /// stiffness growth was certified on the displacement the commit holds** ([`certify_held_growth`]),
    /// because no uniform `ε` certified it: a silent stiffness mode reopened on a held state with energy
    /// in it. Empty when every changed form certified uniformly.
    pub held_certified: Vec<Locus>,
    pub charts: Vec<(Locus, ChartReading)>,
    pub landmarks: u64,
    /// Every loaded resonator gain step the deposit backtracked instead of carrying a gain to
    /// `g ≤ 0` ([`GainBacktrack`]); deposition never releases a family.
    pub backtracks: Vec<GainBacktrack>,
    /// The lobe law's reading: the crossings the standings' lock chart offered, and the families
    /// it held in their lobes (`None` when every standing step kept its lobes; module header,
    /// "Within a lobe").
    pub lobe: Option<LobeReading>,
    /// The lock's proposal, when the chart's steps turn a sheet the held successor keeps
    /// ([`Constitution::locked`]; module header, "At a node: the lock's half-turn").
    pub lock: Option<LockProposal>,
    /// The pumped medium's reach the certified steps read: each ring not certified passive with
    /// its Floquet decision and bound, the span factor at the longest span, and the families held
    /// (`None` when every resonator is certified passive; module header, "The pumped medium's
    /// reach").
    pub pumped: Option<PumpedReading>,
    /// The native contact return's finite whole-loaded-field witness. The gain uses
    /// this positive wave-coordinate metric, not signed physical storage or a local
    /// undriven Floquet state map. None for the older generic deposition route.
    pub loaded: Option<crate::hnn::word::finite_gain::LoadedSpanReading>,
    /// Candidate selector grade used by a source-bound finite-error contact deposit. A recorded
    /// conditional scope inherits the native selector only; it is not a finite-ray certificate.
    pub contact_candidate_scope: Option<ContactCandidateScope>,
    /// Exact raw C/K/D differences from the comparison's original producer to the candidate that
    /// passed the robust joint certificate. Empty on the legacy exact-radius path.
    pub joint_contact_deltas: Vec<(Locus, Family, Vec<Rat>)>,
    /// Exact receiving-map differences from the same original producer to that joint candidate.
    /// This keeps the applied ray visible alongside its selector grade and certificate.
    pub joint_receiver_deltas: Vec<(Locus, ExactRatMatrix)>,
    /// The receiving comparison's certificate where a located prior moved and the port read it
    /// ([`PriorCertificate`]); `None` from the constitution alone.
    pub prior_certificate: Option<PriorCertificate>,
    /// [definition; agent-inferred, October 11] **The forgetting the budget took** in this
    /// publication, in order ([`Forgetting`]; the module header, "The budget and its answer"):
    /// empty when the successor fit `B_Θ` as deposited.
    pub forgotten: Vec<Forgetting>,
    /// [definition; agent-inferred, October 11] **What the budget's answer changed in this deposit's
    /// own update**: per normal-law map entry, the published successor's value less the value the
    /// same deposit reached on the predecessor as it stood (the successor `B_Θ` refused), exactly,
    /// zeros omitted. The deposit's covectors are the same on both (forgetting moves no present
    /// reading); its steps, charts and carries are not, so this is `η′ G X̂′ − η G X̂` with the carry
    /// terms, entry by entry. Empty when nothing was forgotten. Its read through a declared receiver
    /// is not formed here (the forgetting record §7).
    pub answer_change: Vec<(Locus, usize, Rat)>,
}

/// [definition; agent-inferred, October 11; the library endgame record §6, L1] **One channel's grain,
/// refined by the moves that vanished below it** ([`Constitution::rebased`]'s move, within the
/// deposit's commit): the channel, the families that took no coordinate at the deposit's grain (they
/// set it; those that land at it leave [`DepositReading::vanished`]), the levels `j` and the finer
/// lattice `2^(−L−j)ℤ`, the largest carried move `|r|` of those families (the least `j` with
/// `u′/2 < |r|`, so that move takes a coordinate), and every carried remainder that landed, exactly:
/// `(carrier, entry, q′u′)`, the part of `r` the entry took. `entry + r` is unchanged at every entry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GrainRefinement {
    pub locus: Locus,
    pub families: Vec<Family>,
    pub levels: u32,
    pub lattice: Lattice,
    pub largest: Rat,
    pub landed: Vec<(Carrier, usize, Rat)>,
    /// Why the refined successor was not published (`None` when it was): the channel kept its grain,
    /// `lattice` is the finer one it was refused, and `landed` is empty.
    pub withheld: Option<RefinementWithheld>,
}

/// [definition; agent-inferred, October 11] **Why a channel's refinement was withheld**
/// ([`GrainRefinement`]): the refined storage forms are certified neither uniformly against the
/// predecessor nor on the state the commit holds ([`certify_held_growth`]), the refined channel's
/// boost solve is singular, or the refined successor's bits exceed `B_Θ`. The local
/// response instead consumes its actual current canonical fixed-u/fixed-p crossing:
/// a lost momentum preimage or positive undeclared material work also withholds rebase.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RefinementWithheld {
    UncertifiedStorage,
    /// The local fixed-u/fixed-p crossing would require undeclared positive supply.
    MaterialWork,
    /// The refined storage cannot retain the actual canonical momentum.
    HeldMomentum,
    SingularBoost,
    Budget,
}

/// [definition; agent-inferred, October 11; the
/// [forgetting record](../../../../research/records/2026-10-11_A_BUDGET_NEVER_STOPS_DEPOSITION_IT_FORGETS_PRECISION_AND_CONFIDENCE_AT_RETAINED_ADDRESSES.md)]
/// **One locus's forgetting**: a declared, adaptive change of the locus's state that moves no
/// present reading, taken where a successor exceeds `B_Θ` ([`Constitution::deposited_within`]) or by
/// a caller ([`Constitution::forgotten`]). Its kind, the deposit clock it advanced the locus to (it
/// crosses the locus's section, so its releases sit at their own clock value, as a deposit's do),
/// every part it released (exact, by carrier and entry), the locus's exact bits before and after,
/// and, per forgotten coordinate, the next unit step's alignment there before and after
/// ([`NormalLaw::probe`]). The probe is the diagonal of the next update only: it does not bound the
/// move of the map at another address (the record's §4 counterexample), which
/// [`DepositReading::answer_change`] reads for the deposit that took it. It is never retention, and
/// never a modal re-representation or a tolerance claim: the next update changes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Forgetting {
    pub locus: Locus,
    pub kind: Forgotten,
    pub clock: u64,
    pub released: Vec<(Carrier, usize, Rat)>,
    pub bits: (u64, u64),
    pub probes: Vec<(usize, Rat, Rat)>,
}

/// [definition; agent-inferred, October 11] **What a forgetting released.**
/// - `Precision`: the carried remainders' precision below the fine lattice of the clock it advances
///   to ([`Carry`]'s release), at the locus's normal-law map and Gram carries and its factor
///   families' carries alike. No entry moves, so no present reading moves. The one bound claimed is
///   at a normal-law map carry under the same update `Δ`: the next applied coordinate of that entry
///   differs by at most one lattice unit (the carry's floor form, Lean `step_coordinate_eq_floor`).
///   A released Gram carry changes the next `H′`, `X̂`, unit step and certified `η`, and a released
///   factor carry its family's next step, so the next update is not bounded by that lemma: the full
///   change is read on the deposit that took it ([`DepositReading::answer_change`]), its receiving
///   propagation is uncertified, and the changed-update trajectory bound is open (the
///   `HNN/LatticeDeposit` header's counterfactual chain, #62).
/// - `Confidence`: the addresses of the locus's normal law whose confidence is released, as actually
///   forgotten (the requested set closed under a paired port's pairing;
///   [`NormalLaw::confidence_forgotten`]), each keeping its place and its column of `W`; a later
///   return that reaches it builds its row again from that new evidence only.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Forgotten {
    Precision,
    Confidence { coordinates: Vec<usize> },
}

impl DepositReading {
    /// Whether any located receiving prior moved at this deposit.
    pub fn prior_moved(&self) -> bool {
        self.charts
            .iter()
            .any(|(_, chart)| chart.prior.as_ref().is_some_and(|prior| prior.to != prior.from))
    }

    /// **A normal law's certified step** at its locus (zero where its alignment certified none).
    pub fn linear_step(&self, locus: Locus) -> Rat {
        self.family_step(locus, Family::Map)
    }

    /// **A family's certified step** at its locus (zero where its alignment certified none).
    pub fn family_step(&self, locus: Locus, family: Family) -> Rat {
        self.steps
            .iter()
            .find(|(at, reading)| *at == locus && reading.family == family)
            .map_or_else(Rat::zero, |(_, reading)| reading.step.step.clone())
    }
}

/// [definition; agent-inferred, September 29] **One ring's reach** (module header, "The pumped
/// medium's reach"): a ring whose resonator is not certified passive, its Floquet monodromy decided
/// exactly at its lattice's grain (passive, the edge or growing; `hnn::ring::Floquet::decide`); the
/// bounds its certified growths give (`hnn::ring::FloquetBound`: `ρ` a period, the largest tick
/// factor `σ²`, `γ_lo`, `γ_hi`), the decided growth's first and each on the ladder above it; and
/// its reach over the spans `0..=S`, each span's the least of the bounds' (each certified, so their
/// least is), at its ceiling on the certificate's face.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RingReach {
    pub ring: usize,
    pub reading: FloquetReading,
    pub bounds: Vec<FloquetBound>,
    pub reach: Vec<Rat>,
}

/// [definition; agent-inferred, September 29] **The medium's reach** ([`Constitution::medium_reach`];
/// module header, "The pumped medium's reach"): the contrast ports' per-tick amplitude growth
/// `1 + ω`, each ring not certified passive with its reach, and the span factors
/// `F(s) = ∏_r max_(s′ ≤ s) reach_r(s′)` over the spans `0..=S` (every factor one when every
/// resonator is passive). A span of `s` ticks moves the energy by at most `(1 + ω)^(2s) F(s)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MediumReach {
    pub amplitude: Rat,
    pub rings: Vec<RingReach>,
    pub factors: Vec<Rat>,
}

impl MediumReach {
    /// `F(s)` for a span within the declared ones (`None` past them: no factor is certified there).
    pub fn factor(&self, span: u64) -> Option<&Rat> {
        self.factors.get(span as usize)
    }
}

/// [definition; agent-inferred, September 29] **What a deposit through a pumped medium read**
/// ([`DepositReading::pumped`]; module header, "The pumped medium's reach"): each ring's reach, the
/// longest span its stations read and the span factor there, and the families held: a ring's own
/// gain families whose rays move its monodromy, so no certified reach covers them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PumpedReading {
    pub rings: Vec<RingReach>,
    pub span: u64,
    pub factor: Rat,
    pub held: Vec<(Locus, Family)>,
}

// -------------------------------------------------------------------------------------------
// the constitution

/// [definition] **The constitution `Θ`**, the one owner. See the module header.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Constitution {
    rings: Vec<RingMaterial>,
    contacts: Vec<ContactMaterial>,
    budget: u64,
    commit: u64,
    released: BTreeSet<Locus>,
    /// `∏(1 + ε_k)` since the founding: the committed energy bound's product of certified storage
    /// growths (module header, "The committed energy bound, enforced at the commit").
    storage_product: Rat,
    /// Each ring's declared storage admittance `Y_g` (the field's), which the certified step's gains
    /// read.
    admittances: Vec<Rat>,
    /// Each contact's conductance bound at every lift (the field's): `Y_a` when `β_a ≥ 0`, since
    /// `G_a = 2^(−β_a Q_a / 2) Y_a` with `Q_a ≥ 0`; `None` when `β_a < 0`, where no bound holds and a
    /// channel family's certified step is refused (module header, "The factor families' certified
    /// step").
    conductances: Vec<Option<Rat>>,
    /// The field's hop `h`, which the channels' and resonators' outputs and powers read.
    hop: Rat,
    /// The declared lattice of every learned locus (the field's).
    lattices: BTreeMap<Locus, Lattice>,
    /// The factor families' carried remainders (the normal laws carry their own).
    carries: Carries,
    /// Each locus's deposit clock: the deposits that reached it with a nonzero update since its
    /// founding.
    clocks: BTreeMap<Locus, u64>,
    /// `L_R`, the finest admitted receiver grain (the field's), which the chart rule reads.
    grain: u128,
    /// The standing's lock chart `Δ = M q` (the field's contrast map), which the lobes read
    /// (module header, "The standing's fold").
    lock: LockChart,
    /// The field's fixed nodes: the slices of the chart's singular components, founded on their
    /// node (module header, "The founding").
    fixed: Vec<(usize, usize)>,
}

/// SplitMix64's finalizer after one golden-gamma step.
fn splitmix(state: u64) -> u64 {
    let mut z = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// **The declared sign sequence** (design (d), campaign 1's declared values): entry `(i, j)` of
/// locus `ℓ` is `+1` when the low bit of `SplitMix64` over `(0, ℓ, i, j)` is set, `−1` otherwise,
/// the tuple folded as `z ← splitmix(z ⊕ x)` from `z = splitmix(0)`.
pub fn declared_sign(locus: u64, i: u64, j: u64) -> Rat {
    let mut z = splitmix(0);
    for x in [locus, i, j] {
        z = splitmix(z ^ x);
    }
    if z & 1 == 1 { Rat::one() } else { -Rat::one() }
}

/// The locus codes of the sign sequence: `kind · 2^40 + index · 2^20 + part`.
fn locus_code(kind: u64, index: usize, part: usize) -> u64 {
    (kind << 40) + ((index as u64) << 20) + part as u64
}

/// [definition] **The declared source port `E_0`** of a source ring (`None` on any other ring): the
/// declared sign sequence times ½ (locus kind 0), `2d_g × |A|`. It is the opening's port and the
/// prior `B_0 = E_0` its normal law keeps ([`Constitution::initial`]), declared by the field alone:
/// every opening of one field holds it, so a learned part `E − E_0` is read against it
/// (`hnn::executed::pair_deposit`; the release's pair contacts, `hnn::prediction`).
pub fn declared_source_port(field: &Field, ring: usize) -> Result<Option<ExactRatMatrix>, HnnError> {
    if !field.is_source(ring) {
        return Ok(None);
    }
    let n = field.ring(ring).width();
    let a = field.alphabet();
    Ok(Some(ExactRatMatrix::shaped(
        n,
        a,
        (0..n)
            .map(|i| {
                (0..a)
                    .map(|j| declared_sign(locus_code(0, ring, 0), i as u64, j as u64) * rat(1, 2))
                    .collect()
            })
            .collect(),
    )?))
}

/// [definition; agent-inferred, October 9; Epime's review of the paired source law] **The source
/// port's founding prior** `E₀`, the one decoder every slip reader uses (`hnn::executed::pair_slip`
/// through its callers, `hnn::prediction::closed_pairs`): the field's declared port
/// ([`declared_source_port`]) completed on the material's paired subspace where its source law is
/// paired ([`PortSymmetry::completed`]), never the current learned port. It needs no further dense
/// map: the field and the law's symmetry, which a save keeps, determine it, so it reads the same
/// before and after a restore.
pub fn founding_prior(
    field: &Field,
    material: &(impl crate::hnn::field::FieldMaterial + ?Sized),
    ring: usize,
) -> Result<Option<ExactRatMatrix>, HnnError> {
    let Some(declared) = declared_source_port(field, ring)? else {
        return Ok(None);
    };
    match material.source_symmetry(ring) {
        Some(symmetry) => Ok(Some(symmetry.completed(&declared)?)),
        None => Ok(Some(declared)),
    }
}

fn scaled_identity(n: usize, value: Rat) -> ExactRatMatrix {
    ExactRatMatrix::identity(n)
        .expect("a positive extent")
        .scaled(&value)
}

fn unit(n: usize, i: usize) -> Vec<Rat> {
    (0..n)
        .map(|j| if i == j { Rat::one() } else { Rat::zero() })
        .collect()
}

// -------------------------------------------------------------------------------------------
// the standing's fold: its nodes, lobes, amplitudes and the lock's half-turn

/// [definition; agent-inferred, September 29] **The standing's lock chart** `Δ = M q` (module
/// header, "The standing's fold"): the contrast map of [`Field::contrast`], read once from the
/// field's connection incidence at the founding, so that the constitution reads its standings'
/// nodes and lobes without the field. Row `(r, ρ)` holds the terms `(g, j, w)` of
/// `Δ_r[ρ] = Σ w q_g[j]`: `−1` at `(r, ρ)`, each contact block `T_a` read forward at its `from` end
/// and transposed at its `to` end, exactly as [`Field::contrast`] reads them.
#[derive(Clone, Debug, PartialEq, Eq)]
struct LockChart {
    rows: Vec<Vec<Vec<(usize, usize, Rat)>>>,
}

impl LockChart {
    /// The chart read from the field's connection incidence.
    fn of(field: &Field) -> Result<Self, HnnError> {
        let mut rows = Vec::with_capacity(field.rings().len());
        for (r, ring) in field.rings().iter().enumerate() {
            let width = ring.width();
            let mut terms: Vec<BTreeMap<(usize, usize), Rat>> = (0..width)
                .map(|rho| BTreeMap::from([((r, rho), -Rat::one())]))
                .collect();
            for &a in field.incident(r) {
                // A declared null interface has no physical connection edge or off-diagonal
                // contrast term. Preserve the ring's own -I/reflected apparatus response.
                if field.contact(a).width() == 0 {
                    continue;
                }
                let block = field.contact_transport(a).ok_or(HnnError::Shape {
                    what: "a contact's block of the connection incidence",
                    expected: field.contacts().len(),
                    found: a,
                })?;
                // `Δ_r += T_a q_(t a)` at the `from` end, `Δ_r += T_aᵀ q_(s a)` at the `to` end.
                let (source, target) = field.contact(a).ends();
                let (forward, other) = if source == r {
                    (true, target)
                } else {
                    (false, source)
                };
                let (extent, reach) = if forward {
                    (block.rows(), block.columns())
                } else {
                    (block.columns(), block.rows())
                };
                if extent != width {
                    return Err(HnnError::Shape {
                        what: "a contact block's side at its ring (the ring's realified width)",
                        expected: width,
                        found: extent,
                    });
                }
                for (rho, row) in terms.iter_mut().enumerate() {
                    for j in 0..reach {
                        let w = if forward {
                            block.get(rho, j)?
                        } else {
                            block.get(j, rho)?
                        };
                        if !w.is_zero() {
                            *row.entry((other, j)).or_insert_with(Rat::zero) += w;
                        }
                    }
                }
            }
            rows.push(
                terms
                    .into_iter()
                    .map(|row| {
                        row.into_iter()
                            .filter(|(_, w)| !w.is_zero())
                            .map(|((g, j), w)| (g, j, w))
                            .collect()
                    })
                    .collect(),
            );
        }
        Ok(Self { rows })
    }

    /// `Δ_r` of every ring at the standings `q`.
    fn contrast(&self, standings: &[&[Rat]]) -> Vec<Vec<Rat>> {
        self.rows
            .iter()
            .map(|ring| {
                ring.iter()
                    .map(|terms| terms.iter().map(|(g, j, w)| w * &standings[*g][*j]).sum())
                    .collect()
            })
            .collect()
    }

    /// Whether row `(r, ρ)` reads ring `g`'s standing at a coordinate in `moved`.
    fn reads(&self, r: usize, rho: usize, g: usize, moved: &BTreeSet<usize>) -> bool {
        self.rows[r][rho]
            .iter()
            .any(|(ring, j, _)| *ring == g && moved.contains(j))
    }

    /// [definition; agent-inferred, September 29] **The standing founded as a standing wave with
    /// declared lobes** (module header, "The founding"). The chart is block diagonal over the
    /// connected components of its coordinates; on each component `C` the founding solves
    /// `M_C q_C = k u_C 𝟙` exactly: every slice's amplitude at the component's first lattice unit
    /// `k u_C` in the `+1` lobe, `u_C` the coarsest standing unit among the component's rings and `k`
    /// the least positive integer with `k M_C⁻¹ 𝟙` integral (so `q_C` lies on every ring's lattice).
    /// A component whose chart is singular cannot place its declared lobes off the node (its kernel
    /// fixes a combination of its contrasts: a single channel's two ends read `Δ` and `−Δ`); it stays
    /// founded on its node, and its slices are returned as the field's **fixed nodes**.
    fn founding(&self, units: &[Rat]) -> Result<Founding, HnnError> {
        let widths: Vec<usize> = self.rows.iter().map(Vec::len).collect();
        let mut base = Vec::with_capacity(widths.len());
        let mut total = 0usize;
        for width in &widths {
            base.push(total);
            total += width;
        }
        let mut parent: Vec<usize> = (0..total).collect();
        fn root(parent: &mut [usize], mut v: usize) -> usize {
            while parent[v] != v {
                parent[v] = parent[parent[v]];
                v = parent[v];
            }
            v
        }
        for (r, ring) in self.rows.iter().enumerate() {
            for (rho, terms) in ring.iter().enumerate() {
                for (g, j, _) in terms {
                    let (x, y) = (
                        root(&mut parent, base[r] + rho),
                        root(&mut parent, base[*g] + j),
                    );
                    if x != y {
                        parent[x.max(y)] = x.min(y);
                    }
                }
            }
        }
        let mut components: BTreeMap<usize, Vec<(usize, usize)>> = BTreeMap::new();
        for (r, width) in widths.iter().enumerate() {
            for rho in 0..*width {
                let top = root(&mut parent, base[r] + rho);
                components.entry(top).or_default().push((r, rho));
            }
        }
        let mut standings: Vec<Vec<Rat>> = widths.iter().map(|w| vec![Rat::zero(); *w]).collect();
        let mut fixed = Vec::new();
        for members in components.values() {
            let local: BTreeMap<(usize, usize), usize> = members
                .iter()
                .enumerate()
                .map(|(index, member)| (*member, index))
                .collect();
            let chart: Vec<Vec<Rat>> = members
                .iter()
                .map(|&(r, rho)| {
                    let mut row = vec![Rat::zero(); members.len()];
                    for (g, j, w) in &self.rows[r][rho] {
                        row[local[&(*g, *j)]] += w;
                    }
                    row
                })
                .collect();
            let inverse = match ExactRatMatrix::new(chart)?.inverse() {
                Ok(inverse) => inverse,
                Err(ExactLinearError::SingularMatrix) => {
                    fixed.extend(members.iter().copied());
                    continue;
                }
                Err(refusal) => return Err(refusal.into()),
            };
            let wave = inverse.apply(&vec![Rat::one(); members.len()])?;
            let k = wave
                .iter()
                .fold(BigInt::one(), |common, y| lcm(&common, y.denom()));
            let unit = members
                .iter()
                .map(|&(r, _)| units[r].clone())
                .max()
                .unwrap_or_else(Rat::zero);
            let amplitude = &unit * Rat::from_integer(k);
            for (&(r, rho), y) in members.iter().zip(&wave) {
                standings[r][rho] = &amplitude * y;
            }
        }
        Ok(Founding { standings, fixed })
    }
}

/// The founding's standings and the field's fixed nodes ([`LockChart::founding`]).
struct Founding {
    standings: Vec<Vec<Rat>>,
    fixed: Vec<(usize, usize)>,
}

/// [definition; agent-inferred, September 29] **The slices a standing move takes out of their
/// lobes** (module header, "Within a lobe"): every `(r, ρ)` whose sheet class changes (the
/// half-open lobes `Δ ≥ 0` and `Δ < 0`), or whose contrast the move carries onto its node from off
/// it. A move with none keeps every class, so the element reads it not at all (Lean
/// `HNN/Normal.{lobe_step_keeps_element, lobe_move_is_null}`).
fn crossings(before: &[Vec<Rat>], after: &[Vec<Rat>]) -> Vec<(usize, usize)> {
    let mut crossed = Vec::new();
    for (r, (ring_before, ring_after)) in before.iter().zip(after).enumerate() {
        for (rho, (x, y)) in ring_before.iter().zip(ring_after).enumerate() {
            if x.is_negative() != y.is_negative() || (!x.is_zero() && y.is_zero()) {
                crossed.push((r, rho));
            }
        }
    }
    crossed
}

/// [definition; agent-inferred, September 29] **The lobe's reading at a deposit** (module header,
/// "Within a lobe"): the slices the lock chart's certified step would have carried across their
/// nodes (the crossings it offered the lock), and each standing family the lobe held, with the step
/// it took (`Some(k)`, the step `2^k`, halved from its chart's) or none (dropped: its move could not
/// stay in its lobes above its fine lattice's resolution).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LobeReading {
    pub offered: Vec<(usize, usize)>,
    pub held: Vec<(usize, Option<i64>)>,
}

/// One standing the lock's proposal moves: its entries, carried remainders, clock and released
/// residuals at the lock chart's certified step.
#[derive(Clone, Debug, PartialEq, Eq)]
struct ProposedStanding {
    ring: usize,
    standing: Vec<Rat>,
    carry: Carry,
    clock: u64,
    released: Vec<(Carrier, usize, Rat)>,
}

/// [definition; agent-inferred, September 29] **The lock's proposal at a deposit** (module header,
/// "At a node: the lock's half-turn"): the standings the lock chart's certified step reaches when
/// it carries some slices across their nodes, and those crossings. It is taken only by
/// [`Constitution::locked`] on the successor it was proposed at, when the lock's exact comparison
/// of the comparison's code at both sheets ([`crate::holon::deposition::strictly_better`]) says the
/// crossed sheets are strictly better.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LockProposal {
    commit: u64,
    standings: Vec<ProposedStanding>,
    crossings: Vec<(usize, usize)>,
    /// The resident's retention at the deposit, the loci its budget reads
    /// ([`Constitution::deposited_within`]).
    retained: BTreeSet<Locus>,
}

impl LockProposal {
    /// The successor's commit the proposal was made at.
    pub fn commit(&self) -> u64 {
        self.commit
    }

    /// The slices `(r, ρ)` whose sheet the proposal turns by a half-turn (or carries onto its node).
    pub fn crossings(&self) -> &[(usize, usize)] {
        &self.crossings
    }
}

/// [definition] **The lock's reading** ([`Constitution::locked`]): the crossings taken, the commit
/// reached, the successor's exact bits, and the residuals the proposal's carry released.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LockReading {
    pub crossings: Vec<(usize, usize)>,
    pub commit: u64,
    pub bits: u64,
    pub released: Vec<(Locus, Carrier, usize, Rat)>,
}

impl Constitution {
    /// **Campaign 1's initial constitution and its priors** (design (d), R3 D2):
    ///
    /// | Locus | Initial value | Update |
    /// |---|---|---|
    /// | `E_g` on a source ring | the sign sequence times ½ | normal law, `H_0 = I`, `B_0 = E_0` |
    /// | `E_g^(δ)`, rank `2d_g` | `e_ρ = 0`; `a_ρ`, `b_ρ` from the sign sequence | factor steps |
    /// | `R` on a receiving ring | 0 | normal law, `H_0 = 2^k I` at the receiver's declared `k`, `B_0 = 0` |
    /// | the landmark tree on a receiving ring, declared from its first receiver | empty: every node unfounded, every face uniform (`α = ½` at first arrival) | the landmark deposit (the landmark tree) |
    /// | `W_c,g` | 0 | normal law, `H_0 = I`, `B_0 = 0` |
    /// | `W_s,g = −f fᵀ` | `f = ½I` | factor step |
    /// | slices | `u_ρ = e_ρ`, `v_ρ = e_(ρ+1)`: the skew cyclic shift | factor steps |
    /// | `q_g` | the standing wave `M_C q_C = k u_C 𝟙`, every slice at its component's first unit in the `+1` lobe; a singular component on its node (module header, "The founding") | the lock chart's preconditioned step, held in its lobes; the lock's half-turn |
    /// | `c_a`, `b_a`, `F_a` | `I`, `½I`, `½I` | factor steps |
    ///
    /// The sign sequence's locus codes: `E` of ring `g` is kind 0; the pair port's current and
    /// earlier reads of ring `g` at the `o`-th declared offset are kind 2 and 3 with part `o` (kind
    /// 1 was `R`'s while it opened at the sign sequence, the region table).
    ///
    /// [definition; agent-inferred] **`R_0 = 0`, `E_0` the sign sequence times ½.** The receiving
    /// map opens at zero, so the combined face opens exactly at the tree's and the wave earns every
    /// bit it moves: the located failure read the old prior's reading `R_0 z` alone at `10 + 9/16 +
    /// ε` bits a cell, a share in `[51/56, 3713/4077]` of the held-out logits' energy. With `E_0 = 0`
    /// and `e_ρ = 0` as well, the source moment `m̃`, the open, every wave and every feature
    /// `f = P_R^(τ_R) v_R` would be zero, so `R`'s step `G = Σ γ g fᵀ` and every upstream covector
    /// `Rᵀ g` would vanish at every commit: the chain of maps needs one nonzero member to carry a
    /// covector. `E_0` takes the sign sequence's pattern at the value `R_0` had. Its normal law keeps
    /// the prior's reading (`B_0 = E_0`), a fixed feature map that `R` reads, not a term of the
    /// face: at `R = 0` it moves no logit. `R` moves at the first deposit, and the upstream loci
    /// receive a covector from the second compare on (the tests
    /// `the_wave_is_inert_when_every_map_opens_at_zero` and
    /// `r_opens_at_zero_and_learns_from_the_first_deposit`).
    ///
    /// Every initial value (0, ±½, 1, the unit vectors) lies on every lattice `L ≥ 1`, and each
    /// locus takes the field's declared lattice ([`Field::lattice`]). No step is declared: every
    /// locus's step is certified at its deposit (module header).
    pub fn initial(field: &Field, budget: u64) -> Result<Self, HnnError> {
        let lattices = field.lattices().clone();
        // L_R = ⌈1/ε_bits⌉, the finest admitted receiver's (`FieldDeclaration::lattice_by_rule`).
        let grain = field
            .receivers()
            .iter()
            .filter(|receiver| receiver.tolerance.is_positive())
            .filter_map(|receiver| {
                (Rat::one() / &receiver.tolerance)
                    .ceil()
                    .to_integer()
                    .to_u128()
            })
            .max()
            .unwrap_or(1);
        let a = field.alphabet();
        // Each receiving ring's prior, from its first declared receiver (as its tree).
        let receivers: BTreeMap<usize, u32> = field
            .receivers()
            .iter()
            .rev()
            .map(|r| (r.ring, r.receiving_prior))
            .collect();
        // Each receiving ring's tree, declared from its first declared receiver.
        let tree = |g: usize| -> Result<Option<Landmarks>, HnnError> {
            field
                .receivers()
                .iter()
                .find(|receiver| receiver.ring == g)
                .map(|receiver| Ok(Landmarks::new(landmark_declaration(field, receiver)?)?))
                .transpose()
        };
        // The standing founded as a standing wave with declared lobes (module header, "The
        // founding"): every slice at its component's first lattice unit in the `+1` lobe.
        let lock = LockChart::of(field)?;
        let units: Vec<Rat> = (0..field.rings().len())
            .map(|g| {
                lattices
                    .get(&Locus::Standing(g))
                    .map(Lattice::unit)
                    .ok_or(HnnError::Lattice {
                        locus: Locus::Standing(g),
                    })
            })
            .collect::<Result<_, HnnError>>()?;
        let Founding {
            standings: mut founded,
            fixed,
        } = lock.founding(&units)?;
        let rings = field
            .rings()
            .iter()
            .enumerate()
            .map(|(g, ring)| {
                let n = ring.width();
                // `E_0`: the declared sign sequence times ½ on every field. [historical] The founded
                // injection of a passage-founded port chart (each cell's column at one node's real
                // quadrature) was retired on September 29 with the founded charts: many codes shared
                // one node, aliasing cells, and on the prediction field it alone made the
                // refinement's exact cost grow past its bound (the lessons record, §4; `96d8940b`).
                let source = declared_source_port(field, g)?.map(NormalLaw::with_prior);
                let pairs = if field.is_source(g) {
                    field
                        .offsets()
                        .iter()
                        .enumerate()
                        .map(|(o, &offset)| {
                            let reads = |kind: u64| -> Vec<Vec<Rat>> {
                                (0..n)
                                    .map(|rho| {
                                        (0..a)
                                            .map(|x| {
                                                declared_sign(
                                                    locus_code(kind, g, o),
                                                    rho as u64,
                                                    x as u64,
                                                )
                                            })
                                            .collect()
                                    })
                                    .collect()
                            };
                            Ok((
                                offset,
                                PairPort::new(vec![vec![Rat::zero(); n]; n], reads(2), reads(3))?,
                            ))
                        })
                        .collect::<Result<Vec<_>, HnnError>>()?
                } else {
                    Vec::new()
                };
                let receiving = receivers
                    .get(&g)
                    .map(|&prior| {
                        ExactRatMatrix::zero(2 * a, n)
                            .map(|map| NormalLaw::with_receiving_prior(map, prior))
                    })
                    .transpose()?;
                Ok(RingMaterial {
                    standing: std::mem::take(&mut founded[g]),
                    standing_scale: Rat::one(),
                    passive: scaled_identity(n, rat(1, 2)),
                    passive_scale: Rat::one(),
                    contrast: NormalLaw::with_prior(ExactRatMatrix::zero(n, n)?),
                    slices: (0..n)
                        .map(|rho| (unit(n, rho), unit(n, (rho + 1) % n)))
                        .collect(),
                    slice_scale: Rat::one(),
                    source,
                    pairs,
                    pair_scale: Rat::one(),
                    receiving,
                    population: receivers.contains_key(&g).then(receiving_population),
                    tree: tree(g)?,
                    resonator: None,
                    resonator_scales: Vec::new(),
                    resonator_step: None,
                    transport: Rat::one(),
                })
            })
            .collect::<Result<Vec<_>, HnnError>>()?;
        let contacts = field
            .contacts()
            .iter()
            .map(|contact| {
                let k = contact.width();
                ContactMaterial {
                    storage: scaled_identity(k, Rat::one()),
                    stiffness: scaled_identity(k, rat(1, 2)),
                    dissipation: scaled_identity(k, rat(1, 2)),
                    scales: [Rat::one(), Rat::one(), Rat::one()],
                    boost: None,
                    surface: None,
                }
            })
            .collect();
        Ok(Self {
            rings,
            contacts,
            budget,
            commit: 0,
            released: BTreeSet::new(),
            storage_product: Rat::one(),
            admittances: field
                .rings()
                .iter()
                .map(|ring| ring.admittance().clone())
                .collect(),
            conductances: field
                .contacts()
                .iter()
                .map(|contact| {
                    (!contact.exponent().is_negative()).then(|| contact.admittance().clone())
                })
                .collect(),
            hop: field.step().clone(),
            lattices,
            carries: Carries::new(),
            clocks: BTreeMap::new(),
            grain,
            lock,
            fixed,
        })
    }

    /// The commit counter.
    pub fn commit(&self) -> u64 {
        self.commit
    }

    /// `B_Θ`.
    pub fn budget(&self) -> u64 {
        self.budget
    }

    /// The loci the collapse has released.
    pub fn released(&self) -> &BTreeSet<Locus> {
        &self.released
    }

    /// **A locus's deposit clock** `m` (Lean `Carried.clock`): the count of epochs at the locus's
    /// section, the deposits that reached it with a nonzero update since its founding; not reset at
    /// an aeon boundary, and ended when the collapse releases the locus whole. It is the flux of the
    /// constitution's aeon since the founding through the locus's section
    /// ([`crate::aeon::Epochs::flux`]; Lean `Aeon/Clock/Epoch.reading_eq_crossings`), a count
    /// because deposits only advance (module header); the ticks are not retained.
    pub fn clock(&self, locus: Locus) -> u64 {
        self.clocks.get(&locus).copied().unwrap_or(0)
    }

    /// Ring `g`'s source-port normal law `E_g`.
    pub fn source_law(&self, ring: usize) -> Option<&NormalLaw> {
        self.rings[ring].source.as_ref()
    }

    /// Ring `g`'s contrast-port normal law `W_c,g`.
    pub fn contrast_law(&self, ring: usize) -> &NormalLaw {
        &self.rings[ring].contrast
    }

    /// Ring `g`'s receiving-map normal law `R`.
    pub fn receiving_law(&self, ring: usize) -> Option<&NormalLaw> {
        self.rings[ring].receiving.as_ref()
    }

    /// Bind the observer's own pristine law. The caller verifies freshness and the complete
    /// observation identity first; no existing statistics are migrated or reset here.
    pub(crate) fn bind_source_observer_receiving(&mut self, ring: usize) -> Result<(), HnnError> {
        let commit = self.commit.checked_add(1).ok_or(HnnError::CountOverflow)?;
        let law = self.rings.get_mut(ring).and_then(|r| r.receiving.as_mut())
            .ok_or(HnnError::MissingReceivingMap { ring })?;
        if law.carrier != crate::hnn::receiving::ReceivingCarrier::Anchor {
            return Err(HnnError::Unadmitted { reason: "a receiving law already bound to another carrier" });
        }
        law.carrier = crate::hnn::receiving::ReceivingCarrier::SourceObserver;
        self.commit = commit;
        Ok(())
    }

    /// The constitution with every receiving law's prior pair dropped, so a deposit on it steps
    /// each receiving law and does not read or move its prior: a deposit's stepped successor before
    /// its move, which the carry's ledger reads (the step's own updates, then the move's).
    #[cfg(test)]
    pub(crate) fn without_prior_pairs(&self) -> Self {
        let mut theta = self.clone();
        for material in &mut theta.rings {
            if let Some(law) = material.receiving.take() {
                material.receiving = Some(law.with_located(None));
            }
        }
        theta
    }

    /// The factor families' statistics `h_x` of ring `g`: standing, passive, slices, pair port.
    #[cfg(test)]
    pub(crate) fn ring_scales(&self, ring: usize) -> [&Rat; 4] {
        let material = &self.rings[ring];
        [
            &material.standing_scale,
            &material.passive_scale,
            &material.slice_scale,
            &material.pair_scale,
        ]
    }

    /// Contact `a`'s factor statistics `h_x`: storage, stiffness, dissipation.
    pub fn contact_scales(&self, contact: usize) -> &[Rat; 3] {
        &self.contacts[contact].scales
    }

    /// **Replace one ring's element material** (a test and control chart, never a law): the
    /// arbitrary-value witness of the collapse and the declared material of a control field. A
    /// chart may place any exact value, on or off the lattice (a directional-derivative probe
    /// needs off-lattice perturbations); a deposit then moves it by lattice steps. The replaced
    /// arrays' carried remainders are dropped with them.
    ///
    /// **A complex-bilinear block is refused at declaration** (design (d), "Reaction"): a reaction
    /// slice is declared only through its factor pair `(u_ρ, v_ρ)`, so `A_ρ = u_ρ v_ρᵀ − v_ρ u_ρᵀ` is
    /// skew and workless, the real-bilinear reaction (`Holon/Reaction.skewReaction_workless`). A full block `c ⊗ s` has no declaration, since no
    /// such block is power-neutral for both `c` and `i c` unless it is zero
    /// (`Holon/Reaction.bilinear_reaction_workless_iff_zero`). The guarantee is structural, the
    /// parameter's type; the doctest fails with a type mismatch (`E0308`):
    ///
    /// ```compile_fail,E0308
    /// use holonics::hnn::Constitution;
    /// use holonics::ratio::linear::ExactRatMatrix;
    /// // A full block is not a declarable slice: slices are factor pairs (u, v).
    /// fn block(theta: Constitution, n: ExactRatMatrix) -> Constitution {
    ///     theta.with_element(0, n.clone(), n.clone(), vec![n]).unwrap()
    /// }
    /// ```
    pub fn with_element(
        mut self,
        ring: usize,
        passive: ExactRatMatrix,
        contrast: ExactRatMatrix,
        slices: Vec<(Vec<Rat>, Vec<Rat>)>,
    ) -> Result<Self, HnnError> {
        let material = &mut self.rings[ring];
        let n = material.standing.len();
        if passive.rows() != n
            || contrast.rows() != n
            || contrast.columns() != n
            || slices.len() != n
            || slices.iter().any(|(u, v)| u.len() != n || v.len() != n)
        {
            return Err(HnnError::Shape {
                what: "ring element material",
                expected: n,
                found: passive.rows(),
            });
        }
        material.passive = passive;
        material.contrast = NormalLaw::with_prior(contrast);
        material.slices = slices;
        for part in [Carrier::Passive, Carrier::Slices] {
            self.carries.remove(&(Locus::Element(ring), part));
        }
        Ok(self)
    }

    /// **Replace one contact's channel factors** (a test and control chart, never a law).
    pub fn with_channel(
        mut self,
        contact: usize,
        storage: ExactRatMatrix,
        stiffness: ExactRatMatrix,
        dissipation: ExactRatMatrix,
    ) -> Result<Self, HnnError> {
        let material = &mut self.contacts[contact];
        let k = material.storage.rows();
        for factor in [&storage, &stiffness, &dissipation] {
            if factor.rows() != k {
                return Err(HnnError::Shape {
                    what: "contact factor rows (the channel width)",
                    expected: k,
                    found: factor.rows(),
                });
            }
        }
        material.storage = storage;
        material.stiffness = stiffness;
        material.dissipation = dissipation;
        for family in 0..3 {
            self.carries
                .remove(&(Locus::Channel(contact), Carrier::Factor(family)));
        }
        Ok(self)
    }

    /// **Declare a contact's boost** (campaign 2, `hnn::contact`): the signs of its stiffness
    /// factor's columns, `K_a = b_a diag(σ) b_aᵀ`, certified before it is admitted (the signed form
    /// `2C + hD + (h²/2)K ⪰ 0`, or a nonsingular operator at every conductance the contact can take
    /// on the field), and refused with the singular direction otherwise. Every later deposit is
    /// certified again, and a deposit that would make a solve singular is refused.
    pub fn with_contact_signature(
        mut self,
        field: &Field,
        contact: usize,
        signature: Vec<bool>,
    ) -> Result<Self, HnnError> {
        let columns = self.contacts[contact].stiffness.columns();
        if signature.len() != columns {
            return Err(HnnError::Shape {
                what: "a stiffness signature (one sign per factor column)",
                expected: columns,
                found: signature.len(),
            });
        }
        let boost = Boost {
            signature,
            conductances: contact_conductances(field, contact)?,
            step: field.step().clone(),
        };
        boost.certify(contact, &self.contacts[contact])?;
        self.contacts[contact].boost = Some(boost);
        Ok(self)
    }

    /// **Declare a contact's break law** (#31, `hnn::contact::BreakReceipt`): its surface-storage
    /// density `γ ≥ 0`, the gluing work of each parted node.
    pub fn with_surface_storage(mut self, contact: usize, density: Rat) -> Result<Self, HnnError> {
        if density.is_negative() {
            return Err(HnnError::NonpositiveDeclaration);
        }
        self.contacts[contact].surface = Some(density);
        Ok(self)
    }

    /// **Declare a ring's resonator** (campaign 2, `hnn::ring`), certified at every pump phase at the
    /// field's hop on the ring's realified width.
    ///
    /// [definition; agent-inferred] **Its gains' lattice is the lattice rule's**
    /// ([`crate::hnn::field::lattice_exponent`], the lattice deposit): `L = ⌈log₂(2 L_R X)⌉` with the
    /// fan-in `X = n`, the resonator's realified width. Each gain scales a base form whose rows
    /// read `n` unit-scale coordinates of the ring's state (`C₀w`, `K₀u`, `D₀ω`, the pumped `K`'s
    /// rows), and the rule bounds a factor entry by the fan-in of the read it enters, as for the
    /// element's factors (`W_s = −ffᵀ`, the slices), whose fan-in is the same ring width. The gain
    /// enters its forms squared, so its read's bound through `g²` and the base form's coefficients
    /// is the factor loci's word-level certificate owed in #62. For a field whose element lattice
    /// is the rule's, the two lattices agree (campaign 1's ring 0: `n = 10`,
    /// `L = ⌈log₂ 320⌉ = 9`).
    pub fn with_ring_resonator(
        mut self,
        field: &Field,
        ring: usize,
        material: ResonatorMaterial,
    ) -> Result<Self, HnnError> {
        if self.released.contains(&Locus::Resonator(ring)) {
            return Err(HnnError::ReleasedLocus {
                locus: Locus::Resonator(ring),
            });
        }
        if material.width() != field.ring(ring).width() {
            return Err(HnnError::Shape {
                what: "a resonator (the ring's realified width)",
                expected: field.ring(ring).width(),
                found: material.width(),
            });
        }
        material.certify(ring, field.step())?;
        let lattice = Lattice::new(lattice_exponent(self.grain, material.width() as u128));
        self.rings[ring].resonator_scales = vec![Rat::one(); material.gain_count()];
        self.rings[ring].resonator = Some(material);
        self.rings[ring].resonator_step = Some(field.step().clone());
        self.lattices.insert(Locus::Resonator(ring), lattice);
        Ok(self)
    }

    /// **The campaign-2 material declaration code** in the field's exact self-delimiting chart:
    /// ring indices, immutable resonator base forms, the base pump, its initial gain coordinates,
    /// and contact boosts/surface densities. This code is charged with `Field::describe` and
    /// includes the immutable operands omitted from the learned-lattice carrier census.
    pub fn describe_physics(&self) -> Vec<bool> {
        use crate::hnn::field::{natural, rational};

        fn matrix(code: &mut Vec<bool>, matrix: &ExactRatMatrix) {
            natural(code, matrix.rows() as u64);
            natural(code, matrix.columns() as u64);
            for value in matrix.entries() {
                rational(code, value);
            }
        }

        let mut code = Vec::new();
        let resonators: Vec<_> = self
            .rings
            .iter()
            .enumerate()
            .filter_map(|(ring, material)| material.resonator.as_ref().map(|m| (ring, m)))
            .collect();
        natural(&mut code, resonators.len() as u64);
        for (ring, material) in resonators {
            natural(&mut code, ring as u64);
            let (capacity, stiffness, dissipation, _) = material.gain_bases();
            for form in [capacity, stiffness, dissipation] {
                matrix(&mut code, form);
            }
            match material.base_pump() {
                None => natural(&mut code, 0),
                Some(pump) => {
                    natural(&mut code, 1);
                    rational(&mut code, pump.strength());
                    rational(&mut code, pump.axis().cos());
                    rational(&mut code, pump.axis().sin());
                    natural(
                        &mut code,
                        match pump.step() {
                            crate::hnn::ring::PumpStep::Stand => 0,
                            crate::hnn::ring::PumpStep::Quarter => 1,
                            crate::hnn::ring::PumpStep::Half => 2,
                            crate::hnn::ring::PumpStep::ThreeQuarters => 3,
                        },
                    );
                }
            }
            // The family and its immutable coefficient are part of the declaration, not a
            // learned readout. The asymmetric cubic family is not declared here.
            match material.base_saturation() {
                None => natural(&mut code, 0),
                Some(law) => {
                    natural(&mut code, 1); // alpha=0, radial quartic per complex node
                    rational(&mut code, law.coefficient());
                }
            }
            natural(&mut code, material.gain_count() as u64);
            for gain in material.gains() {
                rational(&mut code, gain);
            }
        }

        let contacts: Vec<_> = self
            .contacts
            .iter()
            .enumerate()
            .filter(|(_, material)| material.boost.is_some() || material.surface.is_some())
            .collect();
        natural(&mut code, contacts.len() as u64);
        for (contact, material) in contacts {
            natural(&mut code, contact as u64);
            match &material.boost {
                None => natural(&mut code, 0),
                Some(boost) => {
                    natural(&mut code, 1);
                    natural(&mut code, boost.signature.len() as u64);
                    code.extend(boost.signature.iter().copied());
                    match &boost.conductances {
                        None => natural(&mut code, 0),
                        Some(values) => {
                            natural(&mut code, 1);
                            natural(&mut code, values.len() as u64);
                            for value in values {
                                rational(&mut code, value);
                            }
                        }
                    }
                    rational(&mut code, &boost.step);
                }
            }
            match &material.surface {
                None => natural(&mut code, 0),
                Some(density) => {
                    natural(&mut code, 1);
                    rational(&mut code, density);
                }
            }
        }
        code
    }

    /// The current scalar gain amplitudes for every declared resonator, in ring order. Their
    /// material forms scale by these amplitudes squared. This is a compact constitutive reading,
    /// not an event log.
    pub fn resonator_gains(&self) -> Vec<(usize, Vec<Rat>)> {
        self.rings
            .iter()
            .enumerate()
            .filter_map(|(ring, material)| {
                material
                    .resonator
                    .as_ref()
                    .map(|resonator| (ring, resonator.gains().clone()))
            })
            .collect()
    }

    /// The carried remainders of every declared resonator's gain amplitudes, in ring order:
    /// what reached a family below its lattice's unit and has not moved its amplitude (zero where
    /// nothing is carried).
    pub fn resonator_gain_remainders(&self) -> Vec<(usize, Vec<Rat>)> {
        self.rings
            .iter()
            .enumerate()
            .filter(|(_, material)| material.resonator.is_some())
            .map(|(ring, material)| {
                let remainders = (0..material
                    .resonator
                    .as_ref()
                    .expect("filtered resonator")
                    .gain_count())
                    .map(|family| {
                        self.carries
                            .get(&(Locus::Resonator(ring), Carrier::Resonator(family)))
                            .map_or_else(Rat::zero, |carry| carry.at(0))
                    })
                    .collect();
                (ring, remainders)
            })
            .collect()
    }

    /// The carried feature-energy scales for a ring's declared scalar gain families, if it declares a
    /// loaded resonator.
    pub fn resonator_scales(&self, ring: usize) -> Option<&Vec<Rat>> {
        self.rings.get(ring).and_then(|material| {
            material
                .resonator
                .as_ref()
                .map(|_| &material.resonator_scales)
        })
    }

    /// The operator-entry count in the declared material. Resonator family counts survive
    /// release as the shape of their zero scales; the field alone cannot distinguish four and five.
    pub fn locus_entries(&self, field: &Field, locus: Locus) -> usize {
        match locus {
            Locus::Resonator(ring) => self.rings[ring].resonator_scales.len(),
            _ => locus.entries(field),
        }
    }

    /// The loaded resonator on ring `g`, if that ring declares one.
    pub fn resonator(&self, ring: usize) -> Option<&ResonatorMaterial> {
        self.rings[ring].resonator.as_ref()
    }

    /// [definition; agent-inferred, September 30] **The source port carried by a declared
    /// comparison's returns at a step `η`** (`hnn::executed`, "The committed move"): the source
    /// port's normal law prepared on the returns ([`NormalLaw::prepare`]: `ΔH = Σ w f fᵀ` carried,
    /// the chart of `H′` refined, the unit step `D = Σ w g (X̂f)ᵀ`, its alignment `a = Σ w⟨g, Df⟩`)
    /// and stepped by `ηD` through the locus's budgeted carry ([`PreparedStep::stepped`]), the
    /// locus's clock advanced when an entry moved, the commit counted, and the successor refused
    /// past the budget or when its committed storage growth is uncertified (the refusals of
    /// [`Constitution::deposited`]). `None` when the returns reach nothing. It publishes nothing:
    /// the executed comparison's move adopts the successor only when every condition of adoption
    /// holds on it (`hnn::executed::executed_move`), so it is visible to the crate alone. The budget
    /// reads the resident's retention `retained` and the source port, as at a deposit
    /// ([`Constitution::deposited_within`], record B §8).
    pub(crate) fn stepped_source(
        &self,
        ring: usize,
        samples: &[Sample],
        step: &Rat,
        retained: &BTreeSet<Locus>,
    ) -> Result<Option<(Self, SourceStep)>, HnnError> {
        let locus = Locus::SourcePort(ring);
        if self.released.contains(&locus) {
            return Err(HnnError::ReleasedLocus { locus });
        }
        let law = self.rings[ring]
            .source
            .as_ref()
            .ok_or(HnnError::MissingSourcePort { ring })?;
        let rule = self.chart_rule(locus)?;
        let mut at = BudgetedCarry::new(self.lattice(locus)?, self.clock(locus) + 1);
        let Some(prepared) = law.prepare(samples, &rule, &mut at)? else {
            return Ok(None);
        };
        let alignment = prepared.alignment.clone();
        let (unit, _) = prepared.unit_norms.clone();
        let (stepped, chart) = prepared.stepped(step, &mut at)?;
        let mut next = self.clone();
        next.rings[ring].source = Some(stepped);
        next.commit += 1;
        if at.moved() {
            next.clocks.insert(locus, at.clock());
        }
        let storage_growth =
            certify_storage_growth(&self.storage_forms()?, &next.storage_forms()?)?
                .ok_or(HnnError::UncertifiedStorage)?;
        next.storage_product = &self.storage_product * (Rat::one() + &storage_growth);
        // The budget reads the resident's retention (record B §8).
        let mut counted = retained.clone();
        counted.insert(locus);
        let bits = next.bits_within(&counted);
        if bits > self.budget {
            return Err(HnnError::ConstitutionBudget {
                bits,
                budget: self.budget,
                commit: self.commit,
                loci: vec![locus],
            });
        }
        let largest = next.rings[ring]
            .source
            .as_ref()
            .map(|law| {
                law.map()
                    .entries()
                    .iter()
                    .map(|x| x.abs())
                    .max()
                    .unwrap_or_else(Rat::zero)
            })
            .unwrap_or_else(Rat::zero);
        let reading = SourceStep {
            step: step.clone(),
            alignment,
            unit,
            stepped: at.stepped(),
            released: at.released().into_iter().map(|(.., e)| e).collect(),
            chart,
            storage_growth,
            largest,
            bits: next.exact_bits(),
        };
        Ok(Some((next, reading)))
    }

    /// [definition; agent-inferred, October 11; the enforcement record §5] **Whether a locus is at
    /// its founding**: no deposit has reached it (its clock is zero), it carries no remainder, and
    /// its laws are their founding members (a source port's unit prior; a receiving map's declared
    /// prior on its carrier, with its landmark tree empty). A declaration ([`Constitution::with_ports`],
    /// [`Constitution::with_pair`], [`Constitution::with_transport`], [`Constitution::with_tree`]) is
    /// admitted only there. Learned material changes only through a publication (a deposit, a
    /// forgetting, a re-base), a continuation owner, or a declared new founding
    /// ([`Constitution::refounded_ports`]).
    pub fn at_founding(&self, locus: Locus) -> bool {
        if self.clock(locus) != 0 || self.carries.keys().any(|(at, _)| *at == locus) {
            return false;
        }
        match locus {
            Locus::SourcePort(ring) => self
                .rings
                .get(ring)
                .and_then(|material| material.source.as_ref())
                .is_none_or(NormalLaw::is_founding),
            Locus::ReceivingMap(ring) => self.rings.get(ring).is_some_and(|material| {
                let law = material.receiving.as_ref().is_none_or(|law| {
                    let mut founding = NormalLaw::with_receiving_prior(
                        law.map.clone(),
                        law.receiving_prior().unwrap_or(0),
                    );
                    founding.carrier = law.carrier;
                    *law == founding
                });
                let tree = material
                    .tree
                    .as_ref()
                    .is_none_or(|tree| *tree == tree.founding());
                let population = material
                    .population
                    .as_ref()
                    .is_none_or(|population| *population == population.founding());
                law && tree && population
            }),
            _ => true,
        }
    }

    /// Refused with [`HnnError::LearnedMaterial`] unless `locus` is at its founding.
    fn declared_at_founding(&self, locus: Locus) -> Result<(), HnnError> {
        if self.at_founding(locus) {
            Ok(())
        } else {
            Err(HnnError::LearnedMaterial { locus })
        }
    }

    /// **Declare one ring's standing, source port or receiving map** (a founding and control
    /// declaration). [definition; agent-inferred, October 11; the enforcement record §5] Refused
    /// with [`HnnError::LearnedMaterial`] at a locus that is not at its founding
    /// ([`Constitution::at_founding`]): replacing learned material here would reset its Gram,
    /// chart, prior and carries with no commit, no material work and no held crossing. A live
    /// replacement goes through the publication or continuation owners; a partial remount on new
    /// ports is a declared new founding ([`Constitution::refounded_ports`]).
    pub fn with_ports(
        self,
        ring: usize,
        standing: Option<Vec<Rat>>,
        source: Option<ExactRatMatrix>,
        receiving: Option<ExactRatMatrix>,
    ) -> Result<Self, HnnError> {
        if ring >= self.rings.len() {
            return Err(HnnError::Shape {
                what: "a declared ring of the constitution",
                expected: self.rings.len(),
                found: ring,
            });
        }
        if standing.is_some() {
            self.declared_at_founding(Locus::Standing(ring))?;
        }
        if source.is_some() {
            self.declared_at_founding(Locus::SourcePort(ring))?;
        }
        if receiving.is_some() {
            self.declared_at_founding(Locus::ReceivingMap(ring))?;
        }
        self.replaced_ports(ring, standing, source, receiving)
    }

    /// [definition; agent-inferred, October 11; the enforcement record §5] **A declared new founding
    /// on new ports** (a partial remount with its narrower scope, named as such): the ports
    /// [`Constitution::with_ports`] declares, on material at any stage, each named locus founded
    /// anew whole and the commit advanced, so a deposit staged on the predecessor is refused
    /// ([`HnnError::StaleDeposit`]). Founded anew means every learned part of the locus at its
    /// canonical founding, its deposit clock and carried remainders retired with it:
    /// - a standing: the declared standing, its statistic zero;
    /// - a source port: the declared map at the unit prior, the unit transport, its pair ports and
    ///   their statistic blank (a declared pair port is declared again by
    ///   [`Constitution::with_pair`], admitted on the founded locus);
    /// - a receiving map: the declared map at its founding member, the landmark tree and the
    ///   receiver's population at their founding.
    ///
    /// The consumer equation is checked before the founding is returned: each named locus is
    /// [`Constitution::at_founding`]. The reading names the loci and their exact bits before and
    /// after. It is a new founding, never a continuation: the predecessor's learned material at
    /// those loci is released whole, and a resident built on it is a new occurrence (the endgame
    /// record §3h).
    pub fn refounded_ports(
        self,
        ring: usize,
        standing: Option<Vec<Rat>>,
        source: Option<ExactRatMatrix>,
        receiving: Option<ExactRatMatrix>,
    ) -> Result<(Self, Refounding), HnnError> {
        let loci: Vec<Locus> = [
            standing.is_some().then_some(Locus::Standing(ring)),
            source.is_some().then_some(Locus::SourcePort(ring)),
            receiving.is_some().then_some(Locus::ReceivingMap(ring)),
        ]
        .into_iter()
        .flatten()
        .collect();
        let bits = |theta: &Self| -> Vec<u64> {
            let by_locus = theta.bits_by_locus();
            loci.iter()
                .map(|locus| {
                    by_locus
                        .iter()
                        .find(|(at, _)| at == locus)
                        .map_or(0, |(_, bits)| *bits)
                })
                .collect()
        };
        if ring >= self.rings.len() {
            return Err(HnnError::Shape {
                what: "a declared ring of the constitution",
                expected: self.rings.len(),
                found: ring,
            });
        }
        let before = bits(&self);
        let commit = self.commit;
        let mut next = self.replaced_ports(ring, standing, source, receiving)?;
        for locus in &loci {
            next.clocks.remove(locus);
            next.carries.retain(|(at, _), _| at != locus);
            let material = &mut next.rings[ring];
            match locus {
                Locus::Standing(_) => material.standing_scale = Rat::zero(),
                Locus::SourcePort(_) => {
                    material.transport = Rat::one();
                    for (_, pair) in &mut material.pairs {
                        *pair = PairPort::new(
                            zero_family(pair.outputs()),
                            zero_family(pair.current_reads()),
                            zero_family(pair.earlier_reads()),
                        )?;
                    }
                    material.pair_scale = Rat::zero();
                }
                Locus::ReceivingMap(_) => {
                    material.tree = material.tree.as_ref().map(Landmarks::founding);
                    material.population =
                        material.population.as_ref().map(PortPopulation::founding);
                }
                _ => {}
            }
        }
        if let Some(locus) = loci.iter().find(|locus| !next.at_founding(**locus)) {
            return Err(HnnError::LearnedMaterial { locus: *locus });
        }
        next.commit = commit
            .checked_add(1)
            .ok_or(HnnError::HandleCounterExhausted)?;
        let after = bits(&next);
        Ok((
            next,
            Refounding {
                loci,
                before,
                after,
            },
        ))
    }

    /// [definition; agent-inferred, October 11; the enforcement record §5] **An exterior attribution
    /// diagnostic's replacement** on a cloned material (`PhysicalReceiver::plan_action_with_receiving`,
    /// Codex's note that it stays legitimate): [`Constitution::with_ports`]'s replacement on learned
    /// material with no commit. Its result is read by the diagnostic and never published or deposited
    /// on; the crate alone calls it.
    pub(crate) fn attributed_ports(
        self,
        ring: usize,
        standing: Option<Vec<Rat>>,
        source: Option<ExactRatMatrix>,
        receiving: Option<ExactRatMatrix>,
    ) -> Result<Self, HnnError> {
        if ring >= self.rings.len() {
            return Err(HnnError::Shape {
                what: "a declared ring of the constitution",
                expected: self.rings.len(),
                found: ring,
            });
        }
        self.replaced_ports(ring, standing, source, receiving)
    }

    /// **A counterfactual replacement for refusal tests**: [`Constitution::with_ports`]'s replacement
    /// on learned material with no commit, exactly the forged material the declarations refuse to
    /// mint (G14). Built only so the tests show that its consumers refuse it.
    #[cfg(test)]
    pub(crate) fn counterfactual_ports(
        self,
        ring: usize,
        standing: Option<Vec<Rat>>,
        source: Option<ExactRatMatrix>,
        receiving: Option<ExactRatMatrix>,
    ) -> Result<Self, HnnError> {
        self.replaced_ports(ring, standing, source, receiving)
    }

    /// **A counterfactual transport for refusal tests**, as [`Constitution::counterfactual_ports`].
    #[cfg(test)]
    pub(crate) fn counterfactual_transport(self, ring: usize, modulus: Rat) -> Result<Self, HnnError> {
        self.transported(ring, modulus)
    }

    /// The ports' replacement both declarations share.
    fn replaced_ports(
        mut self,
        ring: usize,
        standing: Option<Vec<Rat>>,
        source: Option<ExactRatMatrix>,
        receiving: Option<ExactRatMatrix>,
    ) -> Result<Self, HnnError> {
        let material = &mut self.rings[ring];
        if let Some(standing) = standing {
            if standing.len() != material.standing.len() {
                return Err(HnnError::Shape {
                    what: "standing q_g",
                    expected: material.standing.len(),
                    found: standing.len(),
                });
            }
            material.standing = standing;
            self.carries
                .remove(&(Locus::Standing(ring), Carrier::Standing));
        }
        if let Some(source) = source {
            material.source = Some(NormalLaw::with_prior(source));
        }
        if let Some(receiving) = receiving {
            // The replaced map keeps the receiving law's founding member (the unit prior where the
            // ring had no receiving law).
            let prior = material
                .receiving
                .as_ref()
                .and_then(NormalLaw::receiving_prior)
                .unwrap_or(0);
            material.receiving = Some(NormalLaw::with_receiving_prior(receiving, prior));
        }
        Ok(self)
    }

    /// **Place a paired source port** (`hnn::paired::PairedCarrier::found`): ring `ring`'s source
    /// law founded at `source` with the carrier's symmetry, so every later deposit of the port is
    /// projected onto its paired subspace (`hnn::paired`, "The paired deposit"). Refused where the
    /// ring has no source law, or the port is off the subspace.
    pub fn with_symmetric_source(
        mut self,
        ring: usize,
        source: ExactRatMatrix,
        symmetry: PortSymmetry,
    ) -> Result<Self, HnnError> {
        let founding = self.clock(Locus::SourcePort(ring)) == 0
            && self
                .rings
                .get(ring)
                .and_then(|material| material.source.as_ref())
                .ok_or(HnnError::MissingSourcePort { ring })?
                .is_founding();
        if !founding {
            return Err(HnnError::Unadmitted {
                reason: "a paired source port is placed only on a founding law; a learned law is never reset",
            });
        }
        self.rings[ring].source = Some(NormalLaw::with_prior(source).with_symmetry(symmetry)?);
        Ok(self)
    }

    /// [definition; agent-inferred, September 30; the
    /// [modulus's record](../../../../research/records/2026-09-30_THE_MODULUS_FOUNDED_OFF_ONE_PINNED_BEFORE_ITS_RUNS.md)]
    /// **The transport's founding off the lossless boundary** (`hnn::moment`, "The founding off
    /// the lossless boundary"; Lean `HNN/IndexedOpen.{founded_modulus_alias, founded_modulus_lt_one,
    /// founded_modulus_greatest}`): the largest modulus `ρ₀` on the source port's lattice
    /// `2^(−L_s)` whose one-turn transport carries a datum to one unit of the weights' chart,
    /// `ρ₀^d ≤ 2^(−L_ν)` (`d` the ring's period, `L_ν` the population chart's exponent,
    /// `PopulationChart::of`): `ρ₀ = ⌊2^((L_s d − L_ν)/d)⌋ 2^(−L_s)`, the integer `d`-th root read
    /// exactly. The phase record identifies a datum's age only within one turn, so its one-turn
    /// alias weighs `ρ^d` of it (`framed_weight_ratio`); `ρ₀` is the least dissipative transport
    /// whose alias is at most one chart unit, the record sufficient at the chart's grain. Refused
    /// off a source ring, or where the lattice cannot carry a modulus that small (`ρ₀ = 0`).
    pub fn founding_transport(&self, field: &Field, ring: usize) -> Result<Rat, HnnError> {
        if self
            .rings
            .get(ring)
            .is_none_or(|material| material.source.is_none())
        {
            return Err(HnnError::MissingSourcePort { ring });
        }
        let lattice = self.lattice(Locus::SourcePort(ring))?;
        let period = field.ring(ring).period();
        let chart = crate::hnn::moment::PopulationChart::of(field).exponent();
        founding_modulus(lattice.exponent(), period, chart).ok_or(HnnError::Transport {
            ring,
            modulus: Rat::zero(),
        })
    }

    /// **The constitution with its transport founded off the lossless boundary**
    /// ([`Constitution::founding_transport`]) on a source ring: the executed comparison's declared
    /// opening (`hnn::executed`, "The committed move"). The card, the bank's face path, the
    /// readout's one anchor and a passage over more than one turn on a moment without the leaky
    /// count (`hnn::moment`, "The leaky count") do not read a modulus below one (each refuses it,
    /// typed); they keep the lossless founding until their forms are built.
    pub fn founded_transport(self, field: &Field, ring: usize) -> Result<Self, HnnError> {
        let modulus = self.founding_transport(field, ring)?;
        self.with_transport(ring, modulus)
    }

    /// [definition; agent-inferred, September 30] **The source navigator's transport modulus set**
    /// (`hnn::moment`, "One passage, its transported weights"): `0 < ρ ≤ 1` (the transport is
    /// passive: its energy a tick `ρ² ≤ 1`, its dissipation `1 − ρ² ≥ 0`), on the source port's
    /// lattice. Refused off a source ring, outside `(0, 1]`, or off the lattice. The executed
    /// comparison's move adopts it only when every condition of adoption holds (`hnn::executed`).
    ///
    /// [agent-inferred, October 11; the enforcement record §5] A declaration: refused with
    /// [`HnnError::LearnedMaterial`] unless the source port is at its founding. A remount restores
    /// its saved modulus by its own law ([`Constitution::continued`]).
    pub fn with_transport(self, ring: usize, modulus: Rat) -> Result<Self, HnnError> {
        self.declared_at_founding(Locus::SourcePort(ring))?;
        self.transported(ring, modulus)
    }

    /// The transport modulus set, the declaration's and the remount's shared law.
    fn transported(mut self, ring: usize, modulus: Rat) -> Result<Self, HnnError> {
        let material = self
            .rings
            .get_mut(ring)
            .filter(|material| material.source.is_some())
            .ok_or(HnnError::MissingSourcePort { ring })?;
        if !modulus.is_positive() || modulus > Rat::one() {
            return Err(HnnError::Transport { ring, modulus });
        }
        let unit = self
            .lattices
            .get(&Locus::SourcePort(ring))
            .copied()
            .ok_or(HnnError::Lattice {
                locus: Locus::SourcePort(ring),
            })?
            .unit();
        if !(&modulus / &unit).is_integer() {
            return Err(HnnError::Transport { ring, modulus });
        }
        material.transport = modulus;
        Ok(self)
    }

    /// **Declare a receiving ring's landmark tree** (a founding and control declaration): refused off
    /// a receiving ring, for a tree of another declaration than the ring's, and (the enforcement
    /// record §5) with [`HnnError::LearnedMaterial`] unless the receiving map is at its founding.
    pub fn with_tree(mut self, ring: usize, tree: Landmarks) -> Result<Self, HnnError> {
        if self.rings.get(ring).is_some_and(|material| material.tree.is_some()) {
            self.declared_at_founding(Locus::ReceivingMap(ring))?;
        }
        let slot = self
            .rings
            .get_mut(ring)
            .and_then(|material| material.tree.as_mut())
            .ok_or(HnnError::MissingReceivingMap { ring })?;
        if slot.declaration() != tree.declaration() {
            return Err(HnnError::Shape {
                what: "a landmark tree against the receiving ring's declared tree (its depth)",
                expected: slot.declaration().depth,
                found: tree.declaration().depth,
            });
        }
        *slot = tree;
        Ok(self)
    }

    /// **Declare one source ring's pair port at a declared offset** (a founding and control
    /// declaration): refused (the enforcement record §5) with [`HnnError::LearnedMaterial`] unless the
    /// source port is at its founding, since the replacement retires the pair's carries with no
    /// commit.
    pub fn with_pair(
        mut self,
        ring: usize,
        offset: usize,
        pair: PairPort,
    ) -> Result<Self, HnnError> {
        if ring < self.rings.len() {
            self.declared_at_founding(Locus::SourcePort(ring))?;
        }
        let slot = self.rings[ring]
            .pairs
            .iter_mut()
            .find(|(declared, _)| *declared == offset)
            .ok_or(HnnError::Offset { offset })?;
        if pair.rank() != slot.1.rank()
            || pair.outputs().first().map(Vec::len) != slot.1.outputs().first().map(Vec::len)
            || pair.current_reads().first().map(Vec::len)
                != slot.1.current_reads().first().map(Vec::len)
        {
            return Err(HnnError::Shape {
                what: "pair port shape",
                expected: slot.1.rank(),
                found: pair.rank(),
            });
        }
        slot.1 = pair;
        for family in 0..3 {
            self.carries
                .remove(&(Locus::SourcePort(ring), Carrier::Pair { offset, family }));
        }
        Ok(self)
    }

    /// **The constitution's exact bits by carrier** per retained locus: every numerator and
    /// denominator of its lattice entries (values and statistics), of their carried remainders and
    /// of its solved charts at their lattices. Immutable material bases are charged by
    /// `describe_physics`; derived resonator forms are regenerated from those bases and gains.
    /// This is a logical carrier census, not an allocation or total resident-memory measurement.
    pub fn carrier_bits_by_locus(&self) -> Vec<(Locus, CarrierBits)> {
        let values = |values: &mut dyn Iterator<Item = &Rat>| -> u64 { values.map(bits).sum() };
        let mut loci: Vec<(Locus, CarrierBits)> = Vec::new();
        for (g, material) in self.rings.iter().enumerate() {
            let mut element = material.contrast.carrier_bits();
            element.entries += values(
                &mut material
                    .passive
                    .entries()
                    .iter()
                    .chain(material.slices.iter().flat_map(|(u, v)| u.iter().chain(v)))
                    .chain([&material.passive_scale, &material.slice_scale]),
            );
            loci.push((Locus::Element(g), element));
            loci.push((
                Locus::Standing(g),
                CarrierBits {
                    entries: values(
                        &mut material.standing.iter().chain([&material.standing_scale]),
                    ),
                    ..CarrierBits::default()
                },
            ));
            if material.source.is_some() || !material.pairs.is_empty() {
                let mut source = material
                    .source
                    .as_ref()
                    .map(NormalLaw::carrier_bits)
                    .unwrap_or_default();
                source.entries += values(
                    &mut material
                        .pairs
                        .iter()
                        .flat_map(|(_, pair)| {
                            pair.outputs()
                                .iter()
                                .chain(pair.current_reads())
                                .chain(pair.earlier_reads())
                                .flatten()
                        })
                        .chain([&material.pair_scale]),
                );
                loci.push((Locus::SourcePort(g), source));
            }
            if let Some(receiving) = &material.receiving {
                let mut parts = receiving.carrier_bits();
                parts.entries += material.tree.as_ref().map_or(0, Landmarks::bits);
                parts.entries += material.population.as_ref().map_or(0, PortPopulation::bits);
                loci.push((Locus::ReceivingMap(g), parts));
            }
            if let Some(resonator) = &material.resonator {
                loci.push((
                    Locus::Resonator(g),
                    CarrierBits {
                        entries: values(
                            &mut resonator.gains().iter().chain(&material.resonator_scales),
                        ),
                        ..CarrierBits::default()
                    },
                ));
            }
        }
        for (a, material) in self.contacts.iter().enumerate() {
            loci.push((
                Locus::Channel(a),
                CarrierBits {
                    entries: values(
                        &mut material
                            .storage
                            .entries()
                            .iter()
                            .chain(material.stiffness.entries())
                            .chain(material.dissipation.entries())
                            .chain(&material.scales),
                    ),
                    ..CarrierBits::default()
                },
            ));
        }
        for ((locus, _), carry) in &self.carries {
            if let Some((_, parts)) = loci.iter_mut().find(|(l, _)| l == locus) {
                parts.remainders += carry.bits();
            }
        }
        loci.retain(|(locus, _)| !self.released.contains(locus));
        loci
    }

    /// **The constitution's exact bits** per retained locus: the sum of its carriers.
    pub fn bits_by_locus(&self) -> Vec<(Locus, u64)> {
        self.carrier_bits_by_locus()
            .into_iter()
            .map(|(locus, parts)| (locus, parts.total()))
            .collect()
    }

    /// The constitution's bits by carrier, over its retained loci.
    pub fn carrier_bits(&self) -> CarrierBits {
        let mut total = CarrierBits::default();
        for (_, parts) in self.carrier_bits_by_locus() {
            total.add(parts);
        }
        total
    }

    /// The constitution's exact bits: the sum over its retained loci.
    pub fn exact_bits(&self) -> u64 {
        self.carrier_bits().total()
    }

    /// [definition; agent-inferred, October 4; record B §8] **The exact bits of a set of loci**: the
    /// sum over the unreleased loci among `loci`. Over the resident's retention it is what `B_Θ`
    /// bounds ([`Constitution::deposited_within`]).
    pub fn bits_within(&self, loci: &BTreeSet<Locus>) -> u64 {
        self.bits_by_locus()
            .into_iter()
            .filter(|(locus, _)| loci.contains(locus))
            .map(|(_, bits)| bits)
            .sum()
    }

    /// **Every carried remainder**, exact, with its locus, its array and its entry (a reading of
    /// the lattice law: each lies in `[−2^(−L_ℓ−1), 2^(−L_ℓ−1))`, Lean `carried_remainder_bounded`).
    pub fn carried_remainders(&self) -> Vec<(Locus, Carrier, usize, Rat)> {
        let mut carried: Vec<(Locus, Carrier, usize, Rat)> = self
            .carries
            .iter()
            .flat_map(|((locus, array), carry)| {
                carry
                    .0
                    .iter()
                    .map(|(entry, r)| (*locus, *array, *entry, r.clone()))
            })
            .collect();
        for (g, material) in self.rings.iter().enumerate() {
            for (locus, law) in [
                (Locus::Element(g), Some(&material.contrast)),
                (Locus::SourcePort(g), material.source.as_ref()),
                (Locus::ReceivingMap(g), material.receiving.as_ref()),
            ] {
                if let Some(law) = law {
                    for (array, carry) in [
                        (Carrier::Map, &law.map_carry),
                        (Carrier::Gram, &law.gram_carry),
                    ] {
                        carried.extend(
                            carry
                                .0
                                .iter()
                                .map(|(entry, r)| (locus, array, *entry, r.clone())),
                        );
                    }
                }
            }
        }
        carried
    }

    /// **The carried trajectory** `Θ + r`: every carried remainder added back onto its entry (a
    /// reading chart, never published: it is off the lattice, and carries no remainder). Reading it
    /// against `Θ` measures what the carried remainders move at a receiver; with the released
    /// residuals it is the exact accumulation of what reached each locus.
    #[cfg(test)]
    pub(crate) fn with_remainders(&self) -> Result<Self, HnnError> {
        let mut exact = self.clone();
        for (locus, array, entry, r) in self.carried_remainders() {
            let ring = match locus {
                Locus::Element(g)
                | Locus::Standing(g)
                | Locus::SourcePort(g)
                | Locus::ReceivingMap(g)
                | Locus::Resonator(g)
                | Locus::Junction(g) => g,
                Locus::Channel(a) | Locus::Conductance(a) => a,
            };
            let add = |values: &mut [Rat]| -> Result<(), HnnError> {
                let expected = values.len();
                let slot = values.get_mut(entry).ok_or(HnnError::Shape {
                    what: "a carried remainder's entry",
                    expected,
                    found: entry,
                })?;
                *slot += &r;
                Ok(())
            };
            let add_matrix = |matrix: &mut ExactRatMatrix| -> Result<(), HnnError> {
                let mut values = matrix.entries().to_vec();
                add(&mut values)?;
                *matrix = flat_matrix(matrix.rows(), matrix.columns(), values)?;
                Ok(())
            };
            match (locus, array) {
                (Locus::Channel(_), Carrier::Factor(index)) => {
                    let material = &mut exact.contacts[ring];
                    add_matrix(match index {
                        0 => &mut material.storage,
                        1 => &mut material.stiffness,
                        _ => &mut material.dissipation,
                    })?;
                }
                (Locus::Channel(_), Carrier::FactorScale(index)) => {
                    add(std::slice::from_mut(
                        &mut exact.contacts[ring].scales[index],
                    ))?;
                }
                (_, Carrier::Passive) => add_matrix(&mut exact.rings[ring].passive)?,
                (_, Carrier::PassiveScale) => {
                    add(std::slice::from_mut(&mut exact.rings[ring].passive_scale))?
                }
                (_, Carrier::SliceScale) => {
                    add(std::slice::from_mut(&mut exact.rings[ring].slice_scale))?
                }
                (_, Carrier::StandingScale) => {
                    add(std::slice::from_mut(&mut exact.rings[ring].standing_scale))?
                }
                (_, Carrier::PairScale) => {
                    add(std::slice::from_mut(&mut exact.rings[ring].pair_scale))?
                }
                (_, Carrier::Standing) => add(&mut exact.rings[ring].standing)?,
                (_, Carrier::Slices) => {
                    let material = &mut exact.rings[ring];
                    let n = material.standing.len();
                    let (rho, side, i) = (entry / (2 * n), (entry / n) % 2, entry % n);
                    let (u, v) = &mut material.slices[rho];
                    let slot = if side == 0 { &mut u[i] } else { &mut v[i] };
                    *slot += &r;
                }
                (_, Carrier::Pair { offset, family }) => {
                    let material = &mut exact.rings[ring];
                    let slot = material
                        .pairs
                        .iter_mut()
                        .find(|(declared, _)| *declared == offset)
                        .ok_or(HnnError::Offset { offset })?;
                    let mut families = [
                        slot.1.outputs().to_vec(),
                        slot.1.current_reads().to_vec(),
                        slot.1.earlier_reads().to_vec(),
                    ];
                    let width = families[family].first().map_or(1, Vec::len).max(1);
                    families[family][entry / width][entry % width] += &r;
                    let [outputs, current, earlier] = families;
                    slot.1 = PairPort::new(outputs, current, earlier)?;
                }
                (_, Carrier::Map | Carrier::Gram) => {
                    let material = &mut exact.rings[ring];
                    let law = match locus {
                        Locus::SourcePort(_) => material.source.as_mut(),
                        Locus::ReceivingMap(_) => material.receiving.as_mut(),
                        _ => Some(&mut material.contrast),
                    }
                    .ok_or(HnnError::MissingSourcePort { ring })?;
                    if array == Carrier::Map {
                        add_matrix(&mut law.map)?;
                    } else {
                        let n = law.gram.len();
                        law.gram[entry / n][entry % n] += &r;
                    }
                }
                (Locus::Resonator(_), Carrier::Resonator(family)) => {
                    let material = exact.rings[ring]
                        .resonator
                        .as_ref()
                        .ok_or(HnnError::Lattice { locus })?;
                    let mut gains = material.gains().clone();
                    let gain = gains.get_mut(family).ok_or(HnnError::Resonator {
                        ring,
                        what: "a gain family lies outside the declared resonator material",
                    })?;
                    *gain += &r;
                    let candidate = material.with_gains(gains)?;
                    exact.rings[ring].resonator = Some(candidate);
                }
                (Locus::Resonator(_), Carrier::ResonatorScale(family)) => {
                    let scale = exact.rings[ring].resonator_scales.get_mut(family).ok_or(
                        HnnError::Resonator {
                            ring,
                            what: "a gain family lies outside the declared resonator material",
                        },
                    )?;
                    *scale += &r;
                }
                (_, Carrier::Resonator(_) | Carrier::ResonatorScale(_)) => {
                    return Err(HnnError::Lattice { locus });
                }
                (_, Carrier::Factor(_) | Carrier::FactorScale(_)) => {}
            }
        }
        exact.carries.clear();
        for material in &mut exact.rings {
            for law in [
                Some(&mut material.contrast),
                material.source.as_mut(),
                material.receiving.as_mut(),
            ]
            .into_iter()
            .flatten()
            {
                law.map_carry = Carry::default();
                law.gram_carry = Carry::default();
            }
        }
        Ok(exact)
    }

    /// `L_R`, the finest admitted receiver grain the chart rule reads.
    pub fn grain(&self) -> u128 {
        self.grain
    }

    /// **The chart rule of a normal law's locus** ([`ChartRule`]): its lattice and `L_R`.
    pub fn chart_rule(&self, locus: Locus) -> Result<ChartRule, HnnError> {
        Ok(ChartRule::new(self.lattice(locus)?, self.grain))
    }

    /// The declared lattice of a learned locus.
    pub fn lattice(&self, locus: Locus) -> Result<Lattice, HnnError> {
        self.lattices
            .get(&locus)
            .copied()
            .ok_or(HnnError::Lattice { locus })
    }

    /// [definition; agent-inferred] **A contact's channel re-based onto the finer lattice**
    /// `2^(−L−j)ℤ` (Lean `HNN/LatticeDeposit/Rebase.Carried.rebase`; [`BudgetedCarry::rebase`] is
    /// the law): the storage, stiffness and dissipation factors and their three scales move with
    /// their carried remainders, the locus's lattice becomes the finer one and its clock is kept.
    /// Every entry plus its remainder is unchanged and nothing is released; the releases since the
    /// founding stay below half the founding unit over any history (`history_release_lt`). A
    /// refining grain re-bases by the levels its exponent grew,
    /// and a deposit that leaves a channel frozen at its grain re-bases that channel by
    /// the same move within its own commit ([`DepositReading::refined`]).
    ///
    /// A channel's lattice is read only by its deposits, so its re-base is this move alone. The ring
    /// loci also read their lattice outside the deposit (the solved charts' rule, the founding
    /// modulus, the standing's fine half unit, the resonator's Floquet grain), and their re-base is
    /// refused ([`HnnError::RebaseLocus`]); a released channel is refused
    /// ([`HnnError::ReleasedLocus`]).
    ///
    /// [definition; agent-inferred] A re-base by `j > 0` levels is published as a commit, since an
    /// entry that takes `q′u′` changes the applied factors and the lattice changes the next deposit's
    /// split: a boost's solve is certified again, the storage growth `C_a`, `K_a` is certified by
    /// inertia into [`Constitution::storage_product`] (module header, "The committed energy bound,
    /// enforced at the commit"), the exact bits stay within `B_Θ`, and the commit counter advances,
    /// so a deposit staged against the predecessor is refused ([`HnnError::StaleDeposit`]). A re-base
    /// by zero levels is the identity.
    ///
    /// [definition; agent-inferred, October 4; record B §8] **The budget reads the resident's
    /// retention and the re-based channel**: `retained` is the loci the admitted family's collapse
    /// keeps ([`crate::hnn::retention::retained`]), which are what the resident holds after it, as
    /// at a deposit ([`Constitution::deposited_within`]). The collapse releases only loci outside
    /// it, so it changes no re-base's refusal.
    pub fn rebased(
        &self,
        locus: Locus,
        levels: u32,
        retained: &BTreeSet<Locus>,
    ) -> Result<Self, HnnError> {
        let Locus::Channel(contact) = locus else {
            return Err(HnnError::RebaseLocus { locus });
        };
        if self.released.contains(&locus) {
            return Err(HnnError::ReleasedLocus { locus });
        }
        if levels == 0 {
            return Ok(self.clone());
        }
        let mut next = self.clone();
        next.rebase_channel(contact, levels)?;
        if let Some(boost) = &next.contacts[contact].boost {
            boost.certify(contact, &next.contacts[contact])?;
        }
        let storage_growth =
            certify_storage_growth(&self.storage_forms()?, &next.storage_forms()?)?
                .ok_or(HnnError::UncertifiedStorage)?;
        next.storage_product = &self.storage_product * (Rat::one() + &storage_growth);
        let mut counted = retained.clone();
        counted.insert(locus);
        let bits = next.bits_within(&counted);
        if bits > self.budget {
            return Err(HnnError::ConstitutionBudget {
                bits,
                budget: self.budget,
                commit: self.commit,
                loci: vec![locus],
            });
        }
        next.commit += 1;
        Ok(next)
    }

    /// [definition; agent-inferred, October 11; the library endgame record §6, L1] **A move below its
    /// grain refines the grain.** A certified family whose step is positive and moved no coordinate
    /// (`vanished`) still carries its exact move as remainders below the channel's unit `u`. A carried
    /// remainder is inert: the word reads the channel's values, never its carry, so until it lands the
    /// move changes no motion, and at a fixed grain it lands only after many like deposits (the 462
    /// fixture: of the order of `10^5`). A channel every certified family of which vanished is frozen
    /// at its grain (`vanished` here names only such channels' families; a channel on which any
    /// certified family moved learns at its grain and carries the rest). Each frozen channel is
    /// re-based by the
    /// least
    /// `j ≥ 1` with `u·2^(−j)/2 < |r|`, `|r|` the largest carried remainder of its vanished families:
    /// the division with remainder at `u′ = u·2^(−j)`, `r = q′u′ + r′` with `r′ ∈ [−u′/2, u′/2)`, gives
    /// that entry `q′ ≠ 0` (`|r| > u′/2` lies outside the interval), and the re-base is lossless (Lean
    /// `rebase_value_add_rem`). The grain follows the actual response, as `resolved` in
    /// `hnn/reference/continuation.rs` chose it by hand; no step, covector, target or certificate
    /// changes. A channel whose vanished families carry nothing is left. The caller certifies the boost,
    /// the storage growth and answers the budget within the same commit.
    ///
    /// [definition; agent-inferred, October 11] **A refinement the committed energy bound refuses is
    /// withheld, and named.** Each channel's refined successor is certified as the deposit's is: its
    /// storage forms against the predecessor's (`Q_(k+1) ⪯ (1 + ε) Q_k`, `predecessor`) and its
    /// boost's solve. A channel that fails keeps its grain, its moves stay carried and vanished, and
    /// the reading names it ([`RefinementWithheld`]). The certificate is the commit's own
    /// ([`certify_held_growth`]): uniform where it can be, and on the displacement the commit holds
    /// for a contact's stiffness that grows on its null direction. Measured on the 462 fixture:
    /// contact 1's stiffness Gram is rank one (`[[9/4, 3/4], [3/4, 1/4]] = c cᵀ`, `c = (3/2, 1/2)`) and
    /// its landed move turns its range, which no uniform `ε` certifies (the endgame record's F9); the
    /// held displacement stores energy there and the move does not raise it, so it certifies at
    /// `ε = 0` and lands.
    ///
    /// [definition; agent-inferred, October 11; the forgetting record §5] **A refinement adds
    /// precision, so it is admitted only within `B_Θ`.** The budget's answer forgets carried precision
    /// first, so a refined successor past `B_Θ` (its bits over `retained` and the refined channel) is
    /// withheld ([`RefinementWithheld::Budget`]) rather than refined and then forgotten.
    fn refined_below_grain(
        &mut self,
        vanished: &[(Locus, Family)],
        predecessor: &[ExactRatMatrix],
        held: Option<&[Vec<Rat>]>,
        retained: &BTreeSet<Locus>,
        budget: u64,
    ) -> Result<Vec<GrainRefinement>, HnnError> {
        self.refined_below_grain_admitted(vanished, retained, budget, |candidate, _| {
            Ok(certify_held_growth(
                predecessor,
                &candidate.storage_forms()?,
                candidate.contacts.len(),
                held,
            )?
            .is_none()
            .then_some(RefinementWithheld::UncertifiedStorage))
        })
    }

    /// The same lossless channel re-expression, admitted by its consuming material law.
    /// Certified deposition uses its existing energy bound above; local response uses the
    /// actual current canonical zero-supply C/K crossing. Both keep boost and budget checks.
    /// This changes neither a response rate nor its covector, and supplies no certificate.
    fn refined_below_grain_admitted(
        &mut self,
        vanished: &[(Locus, Family)],
        retained: &BTreeSet<Locus>,
        budget: u64,
        mut admit: impl FnMut(&Self, usize) -> Result<Option<RefinementWithheld>, HnnError>,
    ) -> Result<Vec<GrainRefinement>, HnnError> {
        let mut channels: BTreeMap<usize, Vec<Family>> = BTreeMap::new();
        for &(locus, family) in vanished {
            if let Locus::Channel(contact) = locus
                && !self.released.contains(&locus)
            {
                channels.entry(contact).or_default().push(family);
            }
        }
        let mut refined = Vec::new();
        for (contact, families) in channels {
            let locus = Locus::Channel(contact);
            let largest = self
                .carries
                .iter()
                .filter(|((at, carrier), _)| {
                    *at == locus && families.iter().any(|family| family.carries(carrier))
                })
                .flat_map(|(_, carry)| carry.remainders().map(|(_, r)| r.abs()))
                .fold(Rat::zero(), |a, b| if b > a { b } else { a });
            if largest.is_zero() {
                continue;
            }
            let levels = self
                .lattice(locus)?
                .levels_to_land(&largest)
                .ok_or(HnnError::Lattice { locus })?;
            let before: Vec<(Carrier, Carry)> = self
                .carries
                .iter()
                .filter(|((at, _), _)| *at == locus)
                .map(|((_, carrier), carry)| (*carrier, carry.clone()))
                .collect();
            let mut candidate = self.clone();
            candidate.rebase_channel(contact, levels)?;
            let mut counted = retained.clone();
            counted.insert(locus);
            let over_budget = candidate.bits_within(&counted) > budget;
            let withheld = if let Some(reason) = admit(&candidate, contact)? {
                Some(reason)
            } else if let Some(boost) = &candidate.contacts[contact].boost
                && boost.certify(contact, &candidate.contacts[contact]).is_err()
            {
                Some(RefinementWithheld::SingularBoost)
            } else if over_budget {
                Some(RefinementWithheld::Budget)
            } else {
                None
            };
            if let Some(withheld) = withheld {
                refined.push(GrainRefinement {
                    locus,
                    families,
                    levels,
                    lattice: candidate.lattice(locus)?,
                    largest,
                    landed: Vec::new(),
                    withheld: Some(withheld),
                });
                continue;
            }
            *self = candidate;
            let mut landed = Vec::new();
            for (carrier, carry) in &before {
                let after = self.carries.get(&(locus, *carrier));
                for (entry, r) in carry.remainders() {
                    let rest = after.map_or_else(Rat::zero, |carry| carry.remainder(entry));
                    let took = r - &rest;
                    if !took.is_zero() {
                        landed.push((*carrier, entry, took));
                    }
                }
            }
            refined.push(GrainRefinement {
                locus,
                families,
                levels,
                lattice: self.lattice(locus)?,
                largest,
                landed,
                withheld: None,
            });
        }
        Ok(refined)
    }

    /// **The re-base's move alone** ([`Constitution::rebased`]): contact `contact`'s six carried
    /// arrays divided at the finer unit `2^(−L−levels)` ([`BudgetedCarry::rebase`]), each entry
    /// taking `q′u′` and carrying `r′`, and the channel's lattice made the finer one, its clock kept.
    /// Its caller certifies the boost, the storage growth and the budget, and publishes.
    fn rebase_channel(&mut self, contact: usize, levels: u32) -> Result<(), HnnError> {
        let locus = Locus::Channel(contact);
        let next = self;
        let mut at = BudgetedCarry::new(next.lattice(locus)?, next.clock(locus) + 1);
        let material = next
            .contacts
            .get_mut(contact)
            .ok_or(HnnError::Lattice { locus })?;
        let mut carries: [Carry; 6] = std::array::from_fn(|k| {
            let carrier = if k < 3 {
                Carrier::Factor(k)
            } else {
                Carrier::FactorScale(k - 3)
            };
            next.carries.remove(&(locus, carrier)).unwrap_or_default()
        });
        let mut factors = [
            material.storage.entries().to_vec(),
            material.stiffness.entries().to_vec(),
            material.dissipation.entries().to_vec(),
        ];
        {
            let [c0, c1, c2, s0, s1, s2] = &mut carries;
            let [f0, f1, f2] = &mut factors;
            let [x0, x1, x2] = &mut material.scales;
            at.rebase(
                levels,
                &mut [
                    (c0, f0.as_mut_slice()),
                    (c1, f1.as_mut_slice()),
                    (c2, f2.as_mut_slice()),
                    (s0, std::slice::from_mut(x0)),
                    (s1, std::slice::from_mut(x1)),
                    (s2, std::slice::from_mut(x2)),
                ],
            )?;
        }
        let [f0, f1, f2] = factors;
        material.storage = flat_matrix(material.storage.rows(), material.storage.columns(), f0)?;
        material.stiffness =
            flat_matrix(material.stiffness.rows(), material.stiffness.columns(), f1)?;
        material.dissipation = flat_matrix(
            material.dissipation.rows(),
            material.dissipation.columns(),
            f2,
        )?;
        for (k, carry) in carries.into_iter().enumerate() {
            let carrier = if k < 3 {
                Carrier::Factor(k)
            } else {
                Carrier::FactorScale(k - 3)
            };
            if !carry.0.is_empty() {
                next.carries.insert((locus, carrier), carry);
            }
        }
        next.lattices.insert(locus, at.lattice());
        Ok(())
    }

    /// **Whether every retained entry lies on its locus's lattice** (Lean `run_onLattice`): the
    /// maps, factors and statistics; the solved charts live on their own lattices `2^(−L_s)ℤ` by
    /// construction (integer coordinates), and the remainders are the carried residuals.
    pub fn on_lattice(&self) -> bool {
        let retained = |locus: Locus| !self.released.contains(&locus);
        let all = |lattice: Option<&Lattice>, values: &mut dyn Iterator<Item = &Rat>| {
            let Some(lattice) = lattice else {
                return false;
            };
            for value in values {
                if !lattice.contains(value) {
                    return false;
                }
            }
            true
        };
        let rings = self.rings.iter().enumerate().all(|(g, material)| {
            let element = self.lattices.get(&Locus::Element(g));
            let standing = self.lattices.get(&Locus::Standing(g));
            let source = self.lattices.get(&Locus::SourcePort(g));
            let receiving = self.lattices.get(&Locus::ReceivingMap(g));
            let resonator = self.lattices.get(&Locus::Resonator(g));
            (!retained(Locus::Element(g))
                || (all(
                    element,
                    &mut material
                        .passive
                        .entries()
                        .iter()
                        .chain(material.slices.iter().flat_map(|(u, v)| u.iter().chain(v)))
                        .chain([&material.passive_scale, &material.slice_scale]),
                ) && element.is_some_and(|l| material.contrast.on_lattice(l))))
                && (!retained(Locus::Standing(g))
                    || all(
                        standing,
                        &mut material.standing.iter().chain([&material.standing_scale]),
                    ))
                && (!retained(Locus::SourcePort(g))
                    || material.source.is_none() && material.pairs.is_empty()
                    || (all(
                        source,
                        &mut material
                            .pairs
                            .iter()
                            .flat_map(|(_, pair)| {
                                pair.outputs()
                                    .iter()
                                    .chain(pair.current_reads())
                                    .chain(pair.earlier_reads())
                                    .flatten()
                            })
                            .chain([&material.pair_scale]),
                    ) && material
                        .source
                        .as_ref()
                        .is_none_or(|law| source.is_some_and(|l| law.on_lattice(l)))))
                && material
                    .receiving
                    .as_ref()
                    .is_none_or(|law| receiving.is_some_and(|l| law.on_lattice(l)))
                && material.resonator.as_ref().is_none_or(|law| {
                    resonator.is_some_and(|l| {
                        law.gains()
                            .iter()
                            .chain(&material.resonator_scales)
                            .all(|x| l.contains(x))
                    })
                })
        });
        let contacts = self.contacts.iter().enumerate().all(|(a, material)| {
            !retained(Locus::Channel(a))
                || all(
                    self.lattices.get(&Locus::Channel(a)),
                    &mut material
                        .storage
                        .entries()
                        .iter()
                        .chain(material.stiffness.entries())
                        .chain(material.dissipation.entries())
                        .chain(&material.scales),
                )
        });
        rings && contacts
    }

    /// **The storage forms a deposit can change** (module header, "The committed energy bound,
    /// enforced at the commit"): each contact's `C_a = c cᵀ` and `K_a = b bᵀ`, and each unpumped
    /// resonator's `C` and `K` (squared gains times their declared bases). A pumped resonator's
    /// stiffness may be indefinite; its growth is its Floquet reach, and its own gains are held
    /// (module header, "The pumped medium's reach"), so no deposit changes its storage.
    fn storage_forms(&self) -> Result<Vec<ExactRatMatrix>, HnnError> {
        let mut forms = Vec::new();
        for material in &self.contacts {
            forms.push(gram(&material.storage)?);
            forms.push(gram(&material.stiffness)?);
        }
        for material in &self.rings {
            if let Some(resonator) = &material.resonator
                && !pumped(resonator)
            {
                let (capacity, stiffness, _) = resonator.forms();
                forms.push(capacity.clone());
                forms.push(stiffness.clone());
                if let Some(law) = resonator.saturation() {
                    // Q_beta(u) is linear in beta. The scalar coefficient comparison
                    // certifies its storage growth for every displacement, of any amplitude.
                    forms.push(ExactRatMatrix::from_diagonal(vec![
                        law.coefficient().clone(),
                    ])?);
                }
            }
        }
        Ok(forms)
    }

    /// `∏(1 + ε_k)` since the founding: the committed energy bound's product of certified storage
    /// growths.
    pub fn storage_product(&self) -> &Rat {
        &self.storage_product
    }

    /// **The per-tick amplitude growth `1 + ω`** of the word at this constitution (module header,
    /// "The certified step"): `ω` the largest certified bound of a ring's contrast port
    /// (`holon::deposition::{schur_norms, sqrt_ceiling}` at the ring's element lattice), so a tick
    /// multiplies the power by at most `(1 + ω)²` (`holon::deposition::active_growth`). `None` when a
    /// resonator is not certified passive: its growth is the medium's reach, read with the span
    /// factor ([`Constitution::medium_reach`]; module header, "The pumped medium's reach").
    pub fn amplitude(&self) -> Result<Option<Rat>, HnnError> {
        for material in &self.rings {
            if let Some(resonator) = &material.resonator
                && !certified_passive(resonator)?
            {
                return Ok(None);
            }
        }
        Ok(Some(self.contrast_amplitude()?))
    }

    /// `1 + ω`, the contrast ports' certified per-tick amplitude growth, whatever the resonators.
    pub fn contrast_amplitude(&self) -> Result<Rat, HnnError> {
        let mut bound = Rat::zero();
        for (g, material) in self.rings.iter().enumerate() {
            let (column, row) = schur_norms(material.contrast.map());
            let omega = sqrt_ceiling(&(column * row), self.lattice(Locus::Element(g))?.exponent());
            if omega > bound {
                bound = omega;
            }
        }
        Ok(Rat::one() + bound)
    }

    /// [definition; agent-inferred, September 29] **Each ring's reach over the spans `0..=span`**
    /// (module header, "The pumped medium's reach"): every ring whose resonator is not certified
    /// passive, its Floquet monodromy over its pump's period on the exact law
    /// (`hnn::ring::Floquet::of` at the ring's admittance and hop), decided at its resonator
    /// lattice's grain `2^(−g)` (its growth `ρ₀`), and its growth's ladder `ρ₀(1 + 2^k)`,
    /// `|k| ≤ g`, each metric attained by the exact Stein solve and certified by inertia
    /// (`hnn::ring::{attain_metric, Floquet::certify, Floquet::bound}`). A metric near `ρ₀` is
    /// ill-conditioned (`γ_hi/γ_lo` large); a growth far above it grows every period: the ladder
    /// climbs from `k = 0` toward the rung whose reach at the longest span is least and stops where
    /// it no longer falls, and each span's reach is the least of the certified bounds' (each a bound,
    /// so their least is). When no rung certifies, the decided certificate's bound is read. A
    /// refused decision is the refusal [`HnnError::UncertifiedGain`], with its reason: no step is
    /// certified through that ring.
    fn ring_reaches(
        &self,
        span: u64,
        among: impl Fn(usize) -> bool,
    ) -> Result<Vec<RingReach>, HnnError> {
        let mut rings = Vec::new();
        for (ring, material) in self.rings.iter().enumerate() {
            let Some(resonator) = &material.resonator else {
                continue;
            };
            if !among(ring) {
                continue;
            }
            if certified_passive(resonator)? {
                continue;
            }
            let locus = Locus::Resonator(ring);
            let hop = material
                .resonator_step
                .as_ref()
                .ok_or(HnnError::Lattice { locus })?;
            let grain = self.lattice(locus)?.exponent();
            let refused = |error: HnnError| match error {
                HnnError::UncertifiedFloquet { ring, refusal } => {
                    HnnError::UncertifiedGain { ring, refusal }
                }
                other => other,
            };
            let operands =
                ResonatorOperands::at_cut(ring, resonator, &self.admittances[ring], hop, None)?;
            let floquet = Floquet::of(&operands)?;
            let reading = floquet.decide(grain).map_err(refused)?;
            let decided = reading.certificate().growth().clone();
            let longest = span as usize;
            // One rung: the growth `ρ₀(1 + 2^k)`, its metric attained by the exact Stein solve and
            // certified by inertia; a growth the solve cannot attain (`ρ² = μ_iμ_j`) or the
            // certificate refuses gives no bound.
            let rung = |k: i64| -> Result<Option<(FloquetBound, Vec<Rat>)>, HnnError> {
                let margin = if k < 0 {
                    Rat::new(BigInt::one(), BigInt::one() << (-k) as usize)
                } else {
                    Rat::from_integer(BigInt::one() << k as usize)
                };
                let growth = &decided * (Rat::one() + margin);
                let Ok(metric) = attain_metric(ring, floquet.monodromy(), &growth) else {
                    return Ok(None);
                };
                let Ok(certificate) = floquet.certify(&metric, &growth) else {
                    return Ok(None);
                };
                let bound = floquet.bound(&certificate, grain)?;
                let table = (0..=span).map(|s| ceiling(&bound.reach(s))).collect();
                Ok(Some((bound, table)))
            };
            // The ladder climbs from `k = 0` toward the rung whose reach at the longest span is
            // least, one dyadic rung at a time within `|k| ≤ g`, and stops where it no longer falls.
            let bound_k = i64::from(grain);
            let mut read: Vec<(i64, FloquetBound, Vec<Rat>)> = Vec::new();
            if let Some((bound, table)) = rung(0)? {
                read.push((0, bound, table));
            }
            if let Some((_, _, at_zero)) = read.first().cloned() {
                for direction in [-1i64, 1] {
                    let mut best = at_zero[longest].clone();
                    let mut k = direction;
                    while k.abs() <= bound_k {
                        let Some((bound, table)) = rung(k)? else {
                            break;
                        };
                        let falls = table[longest] < best;
                        if falls {
                            best = table[longest].clone();
                        }
                        read.push((k, bound, table));
                        if !falls {
                            break;
                        }
                        k += direction;
                    }
                }
            }
            // No rung certified: the decided certificate's own bound.
            if read.is_empty() {
                let bound = floquet
                    .bound(reading.certificate(), grain)
                    .map_err(refused)?;
                let table = (0..=span).map(|s| ceiling(&bound.reach(s))).collect();
                read.push((i64::MIN, bound, table));
            }
            read.sort_by_key(|(k, ..)| *k);
            let mut reach = read[0].2.clone();
            for (_, _, table) in &read[1..] {
                for (kept, value) in reach.iter_mut().zip(table) {
                    if value < kept {
                        *kept = value.clone();
                    }
                }
            }
            let bounds = read.into_iter().map(|(_, bound, _)| bound).collect();
            rings.push(RingReach {
                ring,
                reading,
                bounds,
                reach,
            });
        }
        Ok(rings)
    }

    /// The span factors `F(0..=span)` of the rings' reaches, each at its ceiling on the
    /// certificate's face (`holon::deposition::span_factors`).
    fn factors_of(rings: &[RingReach], span: u64) -> Vec<Rat> {
        let tables: Vec<Vec<Rat>> = rings.iter().map(|ring| ring.reach.clone()).collect();
        span_factors(&tables, span as usize)
            .iter()
            .map(ceiling)
            .collect()
    }

    /// [definition; agent-inferred, September 29] **The medium's reach over the spans `0..=span`**
    /// (module header, "The pumped medium's reach"): the contrast ports' `1 + ω`, each ring not
    /// certified passive with its reach, and the span factors. A consumer's energy bound over a
    /// refinement of `T` ticks reads `F(T)` beside `1 + ω` (Lean `Holon/Deposition.pumped_span_factor`:
    /// every span within `T` is carried by `F(T)` at most). Refused where a ring's certificate is.
    pub fn medium_reach(&self, span: u64) -> Result<MediumReach, HnnError> {
        let rings = self.ring_reaches(span, |_| true)?;
        let factors = Self::factors_of(&rings, span);
        Ok(MediumReach {
            amplitude: self.contrast_amplitude()?,
            rings,
            factors,
        })
    }

    /// **A linear locus's gain `κ²`** at a readout bound `‖R‖₂²` and an amplitude growth `1 + ω`
    /// (module header, "The certified step").
    fn gain(&self, locus: LinearLocus, reach: &Reach, readout: &Rat, sums: &(Rat, Rat)) -> Rat {
        match locus {
            LinearLocus::Receiving(_) => Rat::one(),
            LinearLocus::SourcePort(g) => self.source_gain(g, reach, readout, &sums.1),
            LinearLocus::Contrast(r) => self.element_gain(r, reach, readout, &sums.0),
        }
    }

    /// **The gain from an injection at source ring `g`**, `d ‖R‖² (Y_g/Y_R) Σ_j (Σ_n (1+ω)^(T_j−T_n))²`
    /// at the reach's entry gain (module header, "The certified step").
    fn source_gain(&self, g: usize, reach: &Reach, readout: &Rat, entry: &Rat) -> Rat {
        Rat::from_integer(BigInt::from(reach.phases))
            * readout
            * (&self.admittances[g] / &self.admittances[reach.receiver])
            * entry
    }

    /// **The gain from an element output at ring `r`**, `‖R‖² (Y_r/Y_R) Σ_j Σ_(τ<T_j) (1+ω)^(2(T_j−τ−1))`
    /// at the reach's tick gain (module header, "The certified step").
    fn element_gain(&self, r: usize, reach: &Reach, readout: &Rat, tick: &Rat) -> Rat {
        readout * (&self.admittances[r] / &self.admittances[reach.receiver]) * tick
    }

    /// **The gain from a solve's right-hand side whose difference carries at most `P|δζ|²`** (a
    /// channel's transit or a loaded resonator's solve), `‖R‖² (4/(h Y_R)) P Σ_j Σ_(τ<T_j) (1+ω)^(2(T_j−τ−1))`
    /// (module header, "The factor families' certified step"; Lean
    /// `Holon/Deposition.{contracting_resolvent, transit_difference_power}`).
    fn power_gain(&self, power: &Rat, reach: &Reach, readout: &Rat, tick: &Rat) -> Rat {
        readout * Rat::from_integer(BigInt::from(4)) * power
            / (&self.hop * &self.admittances[reach.receiver])
            * tick
    }

    /// **A solve's difference power coefficient** `P = G/(2h) + ½(G/h)²‖C‖ + ⅛G²‖K‖` at a conductance
    /// `G` and storage norms `‖C‖`, `‖K‖` (Lean `Holon/Deposition.transit_difference_power`; a loaded
    /// resonator is the case `G = 2Y`).
    /// [definition; agent-inferred, October 12] **The receiving map's certified spectral norm**
    /// `‖R‖₂` at the certificate's face: the readout every gain of the certified step reads (module
    /// header, "The tightened certificate"), and the held comparison's live covector ceilings read
    /// (`hnn::word::variation`; the held comparison's live-columns record §3).
    pub(crate) fn readout_base(&self, receiver: usize) -> Result<Rat, HnnError> {
        let receiving = self
            .rings
            .get(receiver)
            .and_then(|material| material.receiving.as_ref())
            .ok_or(HnnError::MissingReceivingMap { ring: receiver })?;
        let map = receiving.map();
        Ok(ceiling(&spectral_norm(map.rows(), map.columns(), map.entries())))
    }

    /// [definition; agent-inferred, October 12] **Every contact's storage and stiffness factor Schur
    /// pairs** `(‖X‖₁, ‖X‖_∞)` at the certificate's face: the bases a factor family's ray starts from
    /// in the certified step, whose products at the ray's start are the C/K form bounds the loaded
    /// finite gain reads (`word::finite_gain::FiniteContactSpans::read`).
    pub(crate) fn channel_bases(&self) -> Vec<((Rat, Rat), (Rat, Rat))> {
        self.contacts
            .iter()
            .map(|material| {
                (
                    ceilings(&schur_norms(&material.storage)),
                    ceilings(&schur_norms(&material.stiffness)),
                )
            })
            .collect()
    }

    fn difference_power(&self, conductance: &Rat, storage: &Rat, stiffness: &Rat) -> Rat {
        let ratio = conductance / &self.hop;
        &ratio / Rat::from_integer(BigInt::from(2))
            + &ratio * &ratio * storage / Rat::from_integer(BigInt::from(2))
            + conductance * conductance * stiffness / Rat::from_integer(BigInt::from(8))
    }

    /// **The certified steps of a deposit's families** (module header, "The certified step", "The
    /// factor families' certified step", "The tightened certificate"): each prepared unit step whose
    /// alignment is positive, a normal law's or a factor family's, is certified (a negative alignment
    /// is refused). Each family's own curvature `C = s κ² b` is read with the gains and the moves at
    /// the end of every family's ray, and the families' joint moves by the triangle on the joint ray,
    /// `s (Σ η m)² ≤ Σ η a` with `m = √(κ² b)` at its dyadic ceiling
    /// ([`crate::holon::deposition::JointReading`]). Each family starts at the largest dyadic its own
    /// certificate admits (`ηC ≤ a`, `ηc ≤ 1`); a step whose own certificate the readings at the rays'
    /// ends do not admit is halved, and while the joint certificate fails the family whose halving
    /// gains it most, `½ η (s m (2 Σ η m − ½ η m) − a)`, is halved, until both hold. Refused without a
    /// reach, through a declared boost, through a ring whose Floquet decision is refused, and for a
    /// channel family through a contact whose conductance has no bound. Every gain but the
    /// receiving map's reads the pumped medium's span factor, and a reach-read ring's own gain
    /// families are held (module header, "The pumped medium's reach").
    ///
    /// [definition; agent-inferred, October 9; the medium-of-joints record §7] **Only the exponent
    /// source differs** between the native certificate and one declared candidate
    /// ([`StepSource`]): every validation above the step selection (reach, boost, conductance,
    /// Floquet, the gains, moves and loaded span reads) and the readings below it are shared. A
    /// declared exponent replaces the own-curvature fixed point and the joint halving; it keeps the
    /// covector-scale bound `η c ≤ 1`, a lattice and representability check, and refuses a
    /// violation typed ([`DeclaredStepRefusal::CovectorScale`]), as it refuses a stepping family
    /// the declaration does not name or a declared family that does not step
    /// ([`DeclaredStepRefusal::Undeclared`]). A declared step's curvature, bound and joint
    /// readings are read at its own ray and recorded, never enforced: the a posteriori admission
    /// (`hnn::word::continuation::FiniteDecrease`) is its certificate.
    fn preview_contact_factor_delta(
        &self,
        producer: &Constitution,
        candidate: &FactorCandidateInput<'_>,
        eta: &Rat,
    ) -> Result<(Vec<Rat>, ExactRatMatrix, (Rat, Rat), (Rat, Rat)), HnnError> {
        let (locus, prepared, step, initial_carries, initial_stroke) = candidate;
        let (Locus::Channel(contact), Family::Factor(family)) = (*locus, prepared.family) else {
            return Err(HnnError::Unadmitted {
                reason: "an actual finite contact ray contains only channel C/K/D factors",
            });
        };
        if !eta.is_positive() {
            return Err(HnnError::Unadmitted {
                reason: "an actual finite contact ray has a positive candidate exponent",
            });
        }
        let source = producer.contacts.get(contact).ok_or(HnnError::Unadmitted {
            reason: "an actual contact factor ray names an existing producer contact",
        })?;
        let base = factor_matrix(source, family)?;
        let mut actual = self.contacts.get(contact).cloned().ok_or(HnnError::Unadmitted {
            reason: "an actual contact factor ray names an existing retry contact",
        })?;
        let mut carries = (*initial_carries).clone();
        let mut stroke = (*initial_stroke).clone();
        let at = self.stroke(*locus, &mut stroke)?;
        let mut material = LocusMaterial::Channel(&mut actual);
        factor_step(&mut material, &mut carries, step, &(eta / &prepared.scale), at)?;
        let after = factor_matrix(&actual, family)?;
        if (base.rows(), base.columns()) != (after.rows(), after.columns()) {
            return Err(HnnError::Shape {
                what: "an actual contact factor ray preserves its producer's raw shape",
                expected: base.rows().checked_mul(base.columns()).ok_or(HnnError::CountOverflow)?,
                found: after.rows().checked_mul(after.columns()).ok_or(HnnError::CountOverflow)?,
            });
        }
        let delta: Vec<Rat> = after
            .entries()
            .iter()
            .zip(base.entries())
            .map(|(new, old)| new - old)
            .collect();
        let unit = flat_matrix(
            base.rows(),
            base.columns(),
            delta.iter().map(|entry| entry / eta).collect(),
        )?;
        let actual_boost = self.contacts.get(contact).ok_or(HnnError::Unadmitted {
            reason: "an actual contact factor ray reads its current contact frame",
        })?;
        let gradient = match &step.gradient {
            FactorGradient::Storage { gradient, .. } if family == 0 => gradient.clone(),
            FactorGradient::Stiffness { gradient, .. } if family == 1 => match &actual_boost.boost {
                Some(boost) => signed_columns(gradient, &boost.signature)?,
                None => gradient.clone(),
            },
            FactorGradient::Dissipation { gradient, .. } if family == 2 => gradient.clone(),
            _ => return Err(HnnError::Unadmitted {
                reason: "an actual contact ray uses the matching center gradient family",
            }),
        };
        if (gradient.rows(), gradient.columns()) != (base.rows(), base.columns()) {
            return Err(HnnError::Shape {
                what: "a contact factor's center gradient matches its native raw matrix",
                expected: base.rows().checked_mul(base.columns()).ok_or(HnnError::CountOverflow)?,
                found: gradient.rows().checked_mul(gradient.columns()).ok_or(HnnError::CountOverflow)?,
            });
        }
        Ok((
            delta,
            gradient,
            ceilings(&schur_norms(&unit)),
            ceilings(&schur_norms(base)),
        ))
    }

    /// Preview the receiving normal law with the complete native successor pass two uses,
    /// including the staged pass-one carry, phase absorption and located-prior movement. The
    /// candidate is compared with the original producer map; the returned unit matrix is
    /// `Delta_R / eta` for that full successor.
    fn preview_receiving_map_delta(
        &self,
        producer: &Constitution,
        candidate: &LinearCandidateInput<'_>,
        eta: &Rat,
        prior: PriorStep,
    ) -> Result<(ExactRatMatrix, ExactRatMatrix, Rat, Rat, Rat, (Rat, Rat), Rat, Option<PriorMove>), HnnError> {
        self.preview_receiving_map_delta_with_precision(producer, candidate, eta, prior, None)
    }

    fn preview_receiving_map_delta_with_precision(
        &self,
        producer: &Constitution,
        candidate: &LinearCandidateInput<'_>,
        eta: &Rat,
        prior: PriorStep,
        precision: Option<&coarsening::FullPrecisionEndpoint>,
    ) -> Result<(ExactRatMatrix, ExactRatMatrix, Rat, Rat, Rat, (Rat, Rat), Rat, Option<PriorMove>), HnnError> {
        let (locus, kind, prepared, samples, staged, terms) = candidate;
        let LinearLocus::Receiving(ring) = kind else {
            return Err(HnnError::Unadmitted {
                reason: "the finite contact candidate's linear companion is its receiving map",
            });
        };
        if !eta.is_positive() {
            return Err(HnnError::Unadmitted {
                reason: "an actual receiving-map candidate has a positive dyadic step",
            });
        }
        let baseline = producer
            .rings
            .get(*ring)
            .and_then(|material| material.receiving.as_ref())
            .ok_or(HnnError::MissingReceivingMap { ring: *ring })?
            .map()
            .clone();
        if baseline != prepared.source_map || baseline != *prepared.law.map() {
            return Err(HnnError::Unadmitted {
                reason: "a finite contact candidate previews the producer's unchanged receiving map",
            });
        }
        let mut at = Option::clone(*staged).ok_or(HnnError::Unadmitted {
            reason: "a finite receiving candidate retains its pass-one staged budgeted carry",
        })?;
        if let Some(precision) = precision {
            precision.native_successor_work(prepared, *kind, samples.len(), terms, prior)?;
            precision.pulse("native prox/phase/prior successor:start")?;
        }
        let (mut candidate_law, chart_reading) = prepared.native_successor(
            eta,
            &mut at,
            *kind,
            samples,
            terms,
            prior,
        )?;
        if let Some(precision) = precision {
            precision.native_chart_reading(&chart_reading)?;
            precision.pulse("map reexpression:start")?;
            precision.reexpress(&mut candidate_law, *kind, eta, false)?;
        }
        let endpoint = candidate_law.map().clone();
        if (endpoint.rows(), endpoint.columns()) != (baseline.rows(), baseline.columns()) {
            return Err(HnnError::Shape {
                what: "a finite receiving-map candidate preserves its producer's matrix shape",
                expected: baseline.rows().checked_mul(baseline.columns()).ok_or(HnnError::CountOverflow)?,
                found: endpoint.rows().checked_mul(endpoint.columns()).ok_or(HnnError::CountOverflow)?,
            });
        }
        let delta_rows: Vec<Vec<Rat>> = endpoint
            .to_rows()
            .iter()
            .zip(baseline.to_rows())
            .map(|(new_row, old_row)| {
                new_row.iter().zip(old_row).map(|(new, old)| new - old).collect()
            })
            .collect();
        let delta = ExactRatMatrix::shaped(baseline.rows(), baseline.columns(), delta_rows)?;
        let unit = ExactRatMatrix::shaped(
            delta.rows(),
            delta.columns(),
            delta.to_rows().iter().map(|row| row.iter().map(|entry| entry / eta).collect()).collect(),
        )?;
        if let Some(precision) = precision { precision.value_progress("actual Delta/eta Fisher:start", unit.entries())?; }
        let (moves, oscillation, alignment) = receiving_fisher_face(samples, &unit.to_rows())
            .ok_or(HnnError::Unadmitted {
                reason: "a finite receiving-map candidate has its exact comparison face masses",
            })?;
        if let Some(precision) = precision { precision.value_progress("actual Fisher/odometer defect:start", [&moves, &oscillation, &alignment])?; }
        let defect = odometer_alignment_defect(samples, &unit.to_rows()).ok_or(HnnError::Unadmitted {
            reason: "a finite receiving-map candidate has a bounded odometer alignment defect",
        })?;
        let robust_alignment = if alignment > defect { alignment - defect } else { Rat::zero() };
        let covector = if precision.is_some() {
            let actual = samples.iter().flat_map(|sample| sample.covector.iter()
                .map(move |g| sample.weight.abs() * g.abs())).max().unwrap_or_else(Rat::zero);
            oscillation.max(Rat::one()).max(actual)
        } else { oscillation.max(Rat::one()) };
        if let Some(precision) = precision { precision.value_progress("actual Schur/spectral norms:start", unit.entries())?; }
        let (unit_one, unit_infinity) = ceilings(&schur_norms(&unit));
        let delta_unit_norm = ceiling(&spectral_norm(unit.rows(), unit.columns(), unit.entries()));
        // `readout_base + eta * endpoint_norm(Delta_R/eta)` is the triangle bound
        // `||R_0|| + ||Delta_R||` used by every mixed CKD/R gain.
        Ok((
            delta,
            unit,
            robust_alignment,
            covector,
            moves,
            (unit_one, unit_infinity),
            delta_unit_norm,
            chart_reading.prior,
        ))
    }

    fn certify_steps(
        &self,
        reach: Option<&Reach>,
        linear: &[LinearCandidateInput<'_>],
        factors: &[FactorCandidateInput<'_>],
        loaded: Option<&crate::hnn::word::finite_gain::FiniteContactSpans>,
        source: StepSource<'_>,
        deposit: &Deposit,
        prior: PriorStep,
        precision: Option<&coarsening::FullPrecisionEndpoint>,
    ) -> Result<Result<CertifiedSteps, DeclaredStepRefusal>, HnnError> {
        /// A normal law's readings at the certificate's faces: its alignment at its floor, its
        /// covector scale, feature moves and unit step's Schur norms at their ceilings, and (the
        /// receiving map's only) its unit step's certified spectral norm.
        #[derive(Clone)]
        struct LinearFace {
            kind: LinearLocus,
            alignment: Rat,
            covector: Rat,
            moves: Rat,
            unit: (Rat, Rat),
            norm: Rat,
        }
        /// A family stepping in the deposit.
        enum Part {
            Linear(LinearFace),
            Factor(FactorPrepared),
        }
        /// The prepared factor family at a key, when it steps.
        fn factor_at<'a>(
            parts: &'a [(Locus, Family, Part)],
            place: &BTreeMap<(Locus, Family), usize>,
            key: (Locus, Family),
        ) -> Option<&'a FactorPrepared> {
            place.get(&key).and_then(|&index| match &parts[index].2 {
                Part::Factor(prepared) => Some(prepared),
                Part::Linear(..) => None,
            })
        }
        let mut parts: Vec<(Locus, Family, Part)> = Vec::new();
        for (locus, kind, prepared, ..) in linear {
            let alignment = floor(&prepared.alignment);
            let covector = ceiling(&prepared.covector);
            if CertifiedStep::certify(&alignment, &Rat::zero(), &covector)?.is_none() {
                continue;
            }
            // The receiving map's unit step moves the readout every other family's gain reads: its
            // certified spectral norm (the other maps' rays read their Schur norms).
            let norm = match kind {
                LinearLocus::Receiving(_) => {
                    let rows = prepared.unit.to_rows();
                    let columns = rows.first().map_or(0, Vec::len);
                    let entries: Vec<Rat> = rows.into_iter().flatten().collect();
                    ceiling(&spectral_norm(
                        entries.len() / columns.max(1),
                        columns,
                        &entries,
                    ))
                }
                _ => Rat::zero(),
            };
            if alignment.is_zero() {
                continue;
            }
            let face = LinearFace {
                kind: *kind,
                alignment,
                covector,
                moves: ceiling(&prepared.moves),
                unit: ceilings(&prepared.unit_norms),
                norm,
            };
            parts.push((*locus, Family::Map, Part::Linear(face)));
        }
        let uncertainty = deposit.joint_uncertainties();
        let positive_uncertainty = uncertainty
            .values()
            .any(|bound| bound.epsilon.iter().any(|radius| !radius.is_zero()));
        for (locus, prepared, ..) in factors {
            let epsilon = uncertainty
                .get(&(*locus, prepared.family))
                .map(|bound| bound.epsilon.iter().max().cloned().unwrap_or_else(Rat::zero))
                .unwrap_or_else(Rat::zero);
            let covector = ceiling(&(&prepared.covector + &epsilon));
            let certified = CertifiedStep::certify(&prepared.alignment, &Rat::zero(), &covector)?;
            if certified.is_some() {
                let mut part = (*prepared).clone();
                part.covector = covector;
                parts.push((*locus, prepared.family, Part::Factor(part)));
            }
        }
        if parts.is_empty() && !positive_uncertainty {
            return Ok(source
                .unstepped()
                .map(|()| (BTreeMap::new(), None, None, None, BTreeMap::new(), BTreeMap::new())));
        }
        if positive_uncertainty {
            if loaded.is_none() {
                let valid_scope = matches!(
                    deposit.contact_candidate_scope(),
                    Some(ContactCandidateScope::RecordedConditional {
                        source_identity,
                        cut,
                        producer_commit,
                        opened_at,
                        next_tick,
                        word_lattice_exponent,
                        recording_ring,
                        recording_kind,
                        tangent: ContactTangentScope::FrozenImplicitConstitutiveDefect,
                        ..
                    }) if *source_identity != 0
                        && *cut == deposit.cut()
                        && *producer_commit == deposit.commit()
                        && *next_tick > *opened_at
                        && (word_lattice_exponent.is_some()
                            || recording_ring.is_some()
                            || recording_kind.is_some())
                );
                if !valid_scope {
                    return Err(HnnError::Unadmitted {
                        reason: "a finite contact uncertainty is consumed only under its actual recorded conditional ContactCut scope",
                    });
                }
            }
            if loaded.is_none() && deposit.contact_candidate_scope().is_none() {
                return Err(HnnError::Unadmitted {
                    reason: "a finite contact uncertainty is consumed by a loaded or source-issued conditional joint selector",
                });
            }
            if matches!(source, StepSource::Declared(_)) {
                return Err(HnnError::Unadmitted {
                    reason: "finite contact uncertainty requires the shared certified joint candidate, not a declared exponent",
                });
            }
            for ((locus, family), bound) in uncertainty {
                let Some((_, _, _, _, _)) = factors
                    .iter()
                    .find(|(at, prepared, ..)| *at == *locus && prepared.family == *family)
                else {
                    return Err(HnnError::Unadmitted {
                        reason: "a finite contact uncertainty has a matching prepared factor step",
                    });
                };
                let (Locus::Channel(contact), Family::Factor(index)) = (*locus, *family) else {
                    return Err(HnnError::Unadmitted {
                        reason: "a finite contact uncertainty names a channel C/K/D family",
                    });
                };
                let matrix = factor_matrix(&deposit.producer_material().contacts[contact], index)?;
                if bound.raw_shape != [matrix.rows(), matrix.columns()] {
                    return Err(HnnError::Unadmitted {
                        reason: "a finite contact uncertainty matches the producer's certified raw factor shape",
                    });
                }
            }
            let reach = reach.expect("a stepped contact has its reach");
            let producer = deposit.producer_material();
            let receiver = reach.receiver;
            let original_readout = producer
                .rings
                .get(receiver)
                .and_then(|ring| ring.receiving.as_ref())
                .map(NormalLaw::map);
            let retry_readout = self
                .rings
                .get(receiver)
                .and_then(|ring| ring.receiving.as_ref())
                .map(NormalLaw::map);
            if original_readout != retry_readout {
                return Err(HnnError::Unadmitted {
                    reason: "a finite contact certificate does not transport across a forgotten receiving map",
                });
            }
            for (locus, ..) in factors {
                if let Locus::Channel(contact) = *locus {
                    for family in 0..3 {
                        if factor_matrix(&self.contacts[contact], family)?
                            != factor_matrix(&producer.contacts[contact], family)?
                        {
                            return Err(HnnError::Unadmitted {
                                reason: "a finite contact certificate does not transport across a forgotten C/K/D matrix",
                            });
                        }
                    }
                }
            }
        }
        // A robust contact comparison can legitimately have no selected update. Preserve the
        // attempted action as an identity through the shared producer/retry/publication read;
        // do not manufacture a zero-size step or a positive certificate.
        if parts.is_empty() {
            let reach = reach.ok_or(HnnError::MissingReach)?;
            let producer = deposit.producer_material();
            let contacts: BTreeSet<usize> = factors
                .iter()
                .filter_map(|(locus, ..)| match locus {
                    Locus::Channel(contact) => Some(*contact),
                    _ => None,
                })
                .collect();
            let mut factor_identities = BTreeMap::new();
            for contact in contacts {
                for family in 0..3 {
                    let before = factor_matrix(&producer.contacts[contact], family)?;
                    let retry = factor_matrix(&self.contacts[contact], family)?;
                    if before != retry {
                        return Err(HnnError::Unadmitted {
                            reason: "an inactive scoped C/K/D family keeps the producer's identity action at retry",
                        });
                    }
                    factor_identities.insert(
                        (Locus::Channel(contact), Family::Factor(family)),
                        vec![Rat::zero(); before.entries().len()],
                    );
                }
            }
            let receiver = reach.receiver;
            let before = producer
                .rings
                .get(receiver)
                .and_then(|ring| ring.receiving.as_ref())
                .ok_or(HnnError::MissingReceivingMap { ring: receiver })?
                .map();
            let retry = self
                .rings
                .get(receiver)
                .and_then(|ring| ring.receiving.as_ref())
                .ok_or(HnnError::MissingReceivingMap { ring: receiver })?
                .map();
            if before != retry {
                return Err(HnnError::Unadmitted {
                    reason: "an inactive scoped receiving map keeps the producer's identity action at retry",
                });
            }
            let receiver_identities = BTreeMap::from([(
                Locus::ReceivingMap(receiver),
                ExactRatMatrix::zero(before.rows(), before.columns())?,
            )]);
            return Ok(source.unstepped().map(|()| {
                (
                    BTreeMap::new(),
                    None,
                    None,
                    None,
                    factor_identities,
                    receiver_identities,
                )
            }));
        }
        let reach = reach.ok_or(HnnError::MissingReach)?;
        // A declared boost is refused where the word reads its channel's transit (`Reach::loci`,
        // record B §8): a released channel's stiffness is zero, so its signature signs nothing.
        if let Some(contact) = (0..self.contacts.len()).find(|&contact| {
            self.contacts[contact].boost.is_some()
                && (loaded.is_some() || reach.loci.contains(&Locus::Channel(contact)))
        }) {
            return Err(HnnError::ActiveContact { contact });
        }
        for (locus, ..) in &parts {
            if let Locus::Channel(contact) = *locus
                && self.conductances[contact].is_none()
            {
                return Err(HnnError::UncertifiedConductance { contact });
            }
        }
        // `s`, the station score's curvature in its realified logits (module header).
        let score = rat(1, 2);
        // The readout's certified spectral norm `‖R‖₂` (module header, "The tightened certificate").
        let readout_base = self.readout_base(reach.receiver)?;
        // The pumped medium's reach (module header, "The pumped medium's reach"): each ring not
        // certified passive read by its Floquet bound (refused where its certificate is), the span
        // factors over the stations' spans, and the ring's own gain families held where their rays
        // would read a reach no certificate covers: always for a pumped ring (its pumped stiffness
        // also has no certified storage growth at the commit), and for a signed stiffness unless
        // the readout is zero along the whole joint ray (then every gain is zero, whatever the
        // reach).
        let span = reach.stations.iter().max().copied().unwrap_or(0);
        // Only the rings the word's diamond holds carry the stepped difference to a station
        // (`Reach::reads_ring`, record B §8).
        let silent = readout_base.is_zero()
            && !parts.iter().any(|(locus, family, _)| {
                *locus == Locus::ReceivingMap(reach.receiver) && *family == Family::Map
            });
        let rings = if loaded.is_some() { Vec::new() } else { self.ring_reaches(span, |ring| {
            reach.reads_ring(ring)
                && !(silent
                    && self.rings[ring]
                        .resonator
                        .as_ref()
                        .is_some_and(|law| law.saturation().is_some() && !pumped(law)))
        })? };
        let amplitude_factors = (!rings.is_empty()).then(|| Self::factors_of(&rings, span));
        let mut held = Vec::new();
        if !rings.is_empty() {
            let silent = readout_base.is_zero()
                && !parts.iter().any(|(locus, family, _)| {
                    *locus == Locus::ReceivingMap(reach.receiver) && *family == Family::Map
                });
            let holds = |locus: &Locus| match *locus {
                Locus::Resonator(ring) => {
                    rings.iter().any(|reached| reached.ring == ring)
                        && (!silent || self.rings[ring].resonator.as_ref().is_some_and(pumped))
                }
                _ => false,
            };
            held = parts
                .iter()
                .filter(|(locus, ..)| holds(locus))
                .map(|(locus, family, _)| (*locus, *family))
                .collect();
            parts.retain(|(locus, ..)| !holds(locus));
        }
        let pumped_reading = amplitude_factors.as_ref().map(|factors| PumpedReading {
            rings: rings.clone(),
            span,
            factor: factors.last().cloned().unwrap_or_else(Rat::one),
            held: held.clone(),
        });
        if parts.is_empty() {
            return Ok(source
                .unstepped()
                .map(|()| (
                    BTreeMap::new(),
                    None,
                    pumped_reading,
                    None,
                    BTreeMap::new(),
                    BTreeMap::new(),
                )));
        }
        let place: BTreeMap<(Locus, Family), usize> = parts
            .iter()
            .enumerate()
            .map(|(index, (locus, family, _))| ((*locus, *family), index))
            .collect();
        let contrast_base: Vec<(Rat, Rat)> = self
            .rings
            .iter()
            .map(|material| ceilings(&schur_norms(material.contrast.map())))
            .collect();
        let grains: Vec<u32> = (0..self.rings.len())
            .map(|g| Ok(self.lattice(Locus::Element(g))?.exponent()))
            .collect::<Result<_, HnnError>>()?;
        // The slices' Schur norms by ring (their rows the slices `ρ`), which the standing's lock
        // chart reads at every ring it reaches.
        let slice_base: Vec<((Rat, Rat), (Rat, Rat))> = self
            .rings
            .iter()
            .map(|material| {
                let (u, v) = slice_norms(&material.slices);
                (ceilings(&u), ceilings(&v))
            })
            .collect();
        // Each channel's storage and stiffness factors' Schur norms, at their ceilings.
        let channel_base = self.channel_bases();
        let actual_factor_moves: RefCell<BTreeMap<(Locus, Family), Moves>> = RefCell::new(BTreeMap::new());
        let actual_linear_faces: RefCell<BTreeMap<(Locus, Family), LinearFace>> =
            RefCell::new(BTreeMap::new());
        // Each loaded resonator's gains and its storage bases' Schur products.
        let resonator_base: Vec<Option<(Vec<Rat>, Rat, Rat)>> = self
            .rings
            .iter()
            .map(|material| {
                material.resonator.as_ref().map(|resonator| {
                    let (capacity, stiffness, ..) = resonator.gain_bases();
                    let product = |form: &ExactRatMatrix| {
                        let (column, row) = ceilings(&schur_norms(form));
                        column * row
                    };
                    (
                        resonator.gains().clone(),
                        product(capacity),
                        product(stiffness),
                    )
                })
            })
            .collect();
        // The step a family takes (zero when it does not step).
        let taken = |steps: &[Option<CertifiedStep>], key: (Locus, Family)| -> Rat {
            place
                .get(&key)
                .and_then(|&index| steps[index].as_ref())
                .map_or_else(Rat::zero, |step| step.step.clone())
        };
        // The Schur bound at the end of a ray: `(‖W‖₁ + η‖D‖₁)(‖W‖_∞ + η‖D‖_∞)`.
        let ray = |base: &(Rat, Rat), moved: Option<(&Rat, &(Rat, Rat))>| -> Rat {
            match moved {
                Some((step, unit)) => ray_product(base, unit, step),
                None => &base.0 * &base.1,
            }
        };
        let gains = |steps: &[Option<CertifiedStep>]| -> (Rat, Rat) {
            let moved = |key: (Locus, Family)| {
                place.get(&key).and_then(|&index| match &parts[index].2 {
                    Part::Linear(face) => {
                        let step = steps[index].as_ref()?;
                        let faces = actual_linear_faces.borrow();
                        let face = faces.get(&key).unwrap_or(face);
                        Some((step.step.clone(), face.unit.clone()))
                    }
                    Part::Factor(_) => None,
                })
            };
            // `(‖R‖₂ + η‖D‖₂)²` at the end of the receiving map's ray (the triangle on the
            // certified spectral norms).
            let key = (Locus::ReceivingMap(reach.receiver), Family::Map);
            let reached = place
                .get(&key)
                .and_then(|&index| match (&parts[index].2, steps[index].as_ref()) {
                    (Part::Linear(face), Some(step)) => {
                        let faces = actual_linear_faces.borrow();
                        let face = faces.get(&key).unwrap_or(face);
                        Some(&step.step * &face.norm)
                    }
                    _ => None,
                })
                .map_or_else(|| readout_base.clone(), |moved| &readout_base + moved);
            let readout = &reached * &reached;
            let omega = (0..self.rings.len())
                .filter(|&r| reach.reads_ring(r))
                .map(|r| {
                    let moved = moved((Locus::Element(r), Family::Map));
                    sqrt_ceiling(
                        &ray(&contrast_base[r], moved.as_ref().map(|(step, unit)| (step, unit))),
                        grains[r],
                    )
                })
                .max()
                .unwrap_or_else(Rat::zero);
            (readout, Rat::one() + omega)
        };
        // A factor family's square carrier at the end of its ray, `S(x + ηD)` (its current value
        // when it does not step).
        let square_ray =
            |steps: &[Option<CertifiedStep>], key: (Locus, Family), base: &(Rat, Rat)| {
                let actual = actual_factor_moves.borrow();
                match actual.get(&key).or_else(|| factor_at(&parts, &place, key).map(|p| &p.moves)) {
                    Some(Moves::Square { unit, factor, .. }) => {
                        ray_product(factor, unit, &taken(steps, key))
                    }
                    _ => &base.0 * &base.1,
                }
            };
        let loaded_read = |steps: &[Option<CertifiedStep>]| {
            loaded.map(|spans| {
                let forms = channel_base.iter().enumerate().map(|(a,(c,k))| (
                    square_ray(steps,(Locus::Channel(a),Family::Factor(0)),c),
                    square_ray(steps,(Locus::Channel(a),Family::Factor(1)),k),
                )).collect::<Vec<_>>();
                spans.read(&forms)
            }).transpose()
        };
        // Each family's gain `κ²` and moves `b` at the end of every ray.
        let curvature = |index: usize,
                         steps: &[Option<CertifiedStep>],
                         readout: &Rat,
                         sums: &(Rat, Rat),
                         loaded: Option<&crate::hnn::word::finite_gain::LoadedSpanReading>|
         -> Result<(Rat, Rat), HnnError> {
            let (locus, family, part) = &parts[index];
            let prepared = match part {
                Part::Linear(face) => {
                    let faces = actual_linear_faces.borrow();
                    let face = faces.get(&(*locus, *family)).unwrap_or(face);
                    return Ok((
                        self.gain(face.kind, reach, readout, sums),
                        face.moves.clone(),
                    ));
                }
                Part::Factor(prepared) => prepared,
            };
            let own = &taken(steps, (*locus, *family));
            let tick = || sums.0.clone();
            let candidate_moves = actual_factor_moves
                .borrow()
                .get(&(*locus, *family))
                .cloned()
                .unwrap_or_else(|| prepared.moves.clone());
            match (*locus, &candidate_moves) {
                (Locus::Standing(_), Moves::Standing { unit, reach: rings }) => {
                    let tick = tick();
                    let (mut moves, mut widest, mut terms) = (Rat::zero(), Rat::zero(), 0u64);
                    for (r, energy) in rings {
                        if energy.is_zero() {
                            continue;
                        }
                        let (u, v) = &slice_base[*r];
                        let (s_u, s_v) =
                            match factor_at(&parts, &place, (Locus::Element(*r), Family::Slices))
                                .map(|prepared| &prepared.moves)
                            {
                                Some(Moves::Slices { du, dv, .. }) => {
                                    let step = taken(steps, (Locus::Element(*r), Family::Slices));
                                    (ray_product(u, du, &step), ray_product(v, dv, &step))
                                }
                                _ => (&u.0 * &u.1, &v.0 * &v.1),
                            };
                        let term =
                            Rat::from_integer(BigInt::from(4)) * unit * unit * s_u * s_v * energy;
                        if term.is_zero() {
                            continue;
                        }
                        let gain = self.element_gain(*r, reach, readout, &tick);
                        if gain > widest {
                            widest = gain;
                        }
                        moves += term;
                        terms += 1;
                    }
                    Ok((Rat::from_integer(BigInt::from(terms)) * widest, moves))
                }
                (Locus::Element(r), moves) => Ok((
                    self.element_gain(r, reach, readout, &tick()),
                    moves.own(&prepared.energy, own)?,
                )),
                (Locus::SourcePort(g), moves) => Ok((
                    self.source_gain(g, reach, readout, &sums.1),
                    moves.own(&prepared.energy, own)?,
                )),
                (Locus::Channel(a), moves) => {
                    if let Some(loaded) = loaded {
                        return Ok((loaded.gain(a,readout),moves.own(&prepared.energy,own)?));
                    }
                    let conductance = self.conductances[a]
                        .as_ref()
                        .ok_or(HnnError::UncertifiedConductance { contact: a })?;
                    let (storage, stiffness) = &channel_base[a];
                    let storage = square_ray(steps, (*locus, Family::Factor(0)), storage);
                    let stiffness = square_ray(steps, (*locus, Family::Factor(1)), stiffness);
                    let power = self.difference_power(conductance, &storage, &stiffness);
                    Ok((
                        self.power_gain(&power, reach, readout, &tick()),
                        moves.own(&prepared.energy, own)?,
                    ))
                }
                (Locus::Resonator(g), moves) => {
                    let (gains, capacity, stiffness) = resonator_base[g]
                        .as_ref()
                        .ok_or(HnnError::Lattice { locus: *locus })?;
                    // `g_i + η|D_i|` at the end of each gain's ray.
                    let reached = |family: usize| -> Rat {
                        let key = (*locus, Family::Resonator(family));
                        match factor_at(&parts, &place, key).map(|prepared| &prepared.moves) {
                            Some(Moves::Resonator { unit, gain }) => {
                                gain + taken(steps, key) * unit
                            }
                            _ => gains[family].abs(),
                        }
                    };
                    let (c, k) = (reached(0), reached(1));
                    let power = self.difference_power(
                        &(Rat::from_integer(BigInt::from(2)) * &self.admittances[g]),
                        &(&c * &c * capacity),
                        &(&k * &k * stiffness),
                    );
                    Ok((
                        self.power_gain(&power, reach, readout, &tick()),
                        moves.own(&prepared.energy, own)?,
                    ))
                }
                _ => Err(HnnError::Lattice { locus: *locus }),
            }
        };
        // The reach's tick and entry sums at an amplitude growth, at their ceilings, read once a
        // pass.
        let sums = |amplitude: &Rat| {
            (
                ceiling(&reach.tick_gain(amplitude, amplitude_factors.as_deref())),
                ceiling(&reach.entry_gain(amplitude, amplitude_factors.as_deref())),
            )
        };
        let reading = |steps: &[Option<CertifiedStep>]| -> Result<Vec<(Rat, Rat)>, HnnError> {
            let (readout, amplitude) = gains(steps);
            let sums = sums(&amplitude);
            let loaded = loaded_read(steps)?;
            (0..parts.len())
                .map(|index| curvature(index, steps, &readout, &sums, loaded.as_ref()))
                .collect()
        };
        let alignment = |part: &Part| -> (Rat, Rat) {
            match part {
                Part::Linear(face) => (face.alignment.clone(), face.covector.clone()),
                Part::Factor(prepared) => (prepared.alignment.clone(), prepared.covector.clone()),
            }
        };
        // The joint moves by the triangle: `m = √(κ² b)` at its dyadic ceiling.
        let bounds_of = |read: &[(Rat, Rat)]| -> Vec<Rat> {
            read.iter()
                .map(|(gain, moves)| root_ceiling(&ceiling(&(gain * moves))))
                .collect()
        };
        // The joint certificate reads the realized score's moves: a standing's step stays in
        // its lobes (module header, "Within a lobe"), where the element reads it not at all, so
        // its realized move and decrease are both zero and it leaves the joint certificate
        // (Lean `HNN/Normal.lobe_move_is_null`); its own lock-chart certificate still rates it.
        let realized: Vec<bool> = parts
            .iter()
            .map(|(_, family, _)| *family != Family::Standing)
            .collect();
        let joint_of = |certified: &[&CertifiedStep], bounds: &[Rat]| -> JointReading {
            JointReading::read(
                &score,
                certified
                    .iter()
                    .zip(bounds)
                    .zip(&realized)
                    .filter(|(_, realized)| **realized)
                    .map(|((step, bound), _)| (&step.step, &step.alignment, bound)),
            )
        };
        // The exponent source, the only part of the certificate the two sources do not share.
        let (steps, read, bounds, joint, actual_deltas, actual_receiver_deltas) = match source {
            StepSource::Certified => {
                // The first steps: each family's own certificate at the current constitution (its
                // curvature `C = s κ² b`, the largest dyadic with `ηC ≤ a` and `ηc ≤ 1`).
                let none = vec![None; parts.len()];
                if let Some(precision) = precision { precision.pulse("initial certificate curvature:start")?; }
                let first = reading(&none)?;
                let mut steps: Vec<Option<CertifiedStep>> = parts
                    .iter()
                    .zip(&first)
                    .map(|((.., part), (gain, moves))| {
                        let (a, c) = alignment(part);
                        CertifiedStep::certify(&a, &(&score * gain * moves), &c)
                    })
                    .collect::<Result<_, _>>()?;
                let mut actual_deltas = BTreeMap::new();
                let mut actual_receiver_deltas = BTreeMap::new();
                loop {
                    if positive_uncertainty {
                        if loaded.is_none() && deposit.contact_candidate_scope().is_none() {
                            return Err(HnnError::Unadmitted {
                                reason: "finite contact radii require the loaded or source-issued conditional joint candidate",
                            });
                        }
                        actual_deltas.clear();
                        actual_receiver_deltas.clear();
                        actual_factor_moves.borrow_mut().clear();
                        actual_linear_faces.borrow_mut().clear();
                        #[cfg(test)]
                        reset_last_robust_contact_candidate();
                        let mut changed_exponent = false;
                        let mut robust_alignment_refused = false;
                        for candidate in factors {
                            let (locus, prepared, step, ..) = candidate;
                            let key = (*locus, prepared.family);
                            let Some(index) = place.get(&key).copied() else {
                                continue;
                            };
                            let Some(current) = steps[index].as_ref() else {
                                continue;
                            };
                            let eta = current.step.clone();
                            let prior_curvature = current.curvature.clone();
                            let (delta, gradient, unit_norms, base_norms) =
                                self.preview_contact_factor_delta(
                                    deposit.producer_material(),
                                    candidate,
                                    &eta,
                                )?;
                            let bound = uncertainty.get(&key);
                            if bound.is_some_and(|bound| bound.epsilon.len() != delta.len()) {
                                return Err(HnnError::Shape {
                                    what: "a joint contact uncertainty matches actual raw factor entries",
                                    expected: delta.len(),
                                    found: bound.map_or(0, |bound| bound.epsilon.len()),
                                });
                            }
                            let center: Rat = gradient
                                .entries()
                                .iter()
                                .zip(&delta)
                                .map(|(g, d)| g * d)
                                .sum();
                            let defect: Rat = bound.map_or_else(Rat::zero, |bound| {
                                bound.epsilon.iter().zip(&delta).map(|(e, d)| e * d.abs()).sum()
                            });
                            let lower_unit = floor(&((&center - &defect) / &eta));
                            let radius_peak = bound
                                .and_then(|bound| bound.epsilon.iter().max().cloned())
                                .unwrap_or_else(Rat::zero);
                            let covector = ceiling(&(&prepared.covector + radius_peak));
                            #[cfg(test)]
                            {
                                record_robust_contact_candidate(RobustContactCandidateTerm {
                                    locus: *locus,
                                    family: prepared.family,
                                    eta: eta.clone(),
                                    actual_raw_delta: delta.clone(),
                                    center_pairing: center.clone(),
                                    error_defect: defect.clone(),
                                    robust_lower_unit: lower_unit.clone(),
                                    receiver_prior: None,
                                });
                                eprintln!(
                                    "robust_contact_candidate locus={locus:?} family={:?} eta={eta} center_pairing={center} epsilon_dot_abs_delta={defect} robust_lower_unit={lower_unit} nonzero_delta_entries={}",
                                    prepared.family,
                                    delta.iter().filter(|entry| !entry.is_zero()).count(),
                                );
                            }
                            let actual_null = delta.iter().all(Rat::is_zero);
                            if actual_null {
                                if &eta * &covector > Rat::one() {
                                    steps[index] = Some(current.halved());
                                    changed_exponent = true;
                                } else {
                                    steps[index] = Some(CertifiedStep {
                                        exponent: current.exponent,
                                        step: eta.clone(),
                                        alignment: Rat::zero(),
                                        curvature: Rat::zero(),
                                        covector: covector.clone(),
                                    });
                                }
                            } else if !lower_unit.is_positive() {
                                // Defer the typed refusal until every family and the receiving
                                // map have exposed this same attempted joint candidate.
                                robust_alignment_refused = true;
                            } else {
                                let Some(mut replacement) =
                                    CertifiedStep::certify(&lower_unit, &Rat::zero(), &covector)?
                                else {
                                    return Err(HnnError::Unadmitted {
                                        reason: "the actual joint contact candidate satisfies its robust covector scale",
                                    });
                                };
                                // Curvature/joint backtracking is monotone. The actual lattice
                                // preview can only retain or lower the current eta, never reset it
                                // to the larger covector-only maximum on the next loop.
                                if replacement.step > eta {
                                    replacement.step = eta.clone();
                                    replacement.exponent = current.exponent;
                                }
                                if replacement.step != eta {
                                    steps[index] = Some(replacement);
                                    changed_exponent = true;
                                } else {
                                    replacement.curvature = prior_curvature;
                                    steps[index] = Some(replacement);
                                }
                            }
                            let moved = match &prepared.moves {
                                Moves::Square { weight, .. } => Moves::Square {
                                    weight: weight.clone(),
                                    unit: unit_norms,
                                    factor: base_norms,
                                },
                                _ => return Err(HnnError::Unadmitted {
                                    reason: "a bounded contact ray has its native square-factor move law",
                                }),
                            };
                            actual_factor_moves.borrow_mut().insert(key, moved);
                            actual_deltas.insert(key, delta);
                        }
                        for candidate in linear {
                            let (locus, kind, prepared, samples, _, _) = candidate;
                            let key = (*locus, Family::Map);
                            let Some(index) = place.get(&key).copied() else {
                                continue;
                            };
                            let Some(current) = steps[index].as_ref() else {
                                continue;
                            };
                            if !matches!(kind, LinearLocus::Receiving(_)) {
                                return Err(HnnError::Unadmitted {
                                    reason: "a robust contact joint candidate previews only its participating receiving map",
                                });
                            }
                            if *kind != LinearLocus::Receiving(reach.receiver)
                                || *locus != Locus::ReceivingMap(reach.receiver)
                            {
                                return Err(HnnError::Unadmitted {
                                    reason: "a robust contact joint candidate binds the actual comparison receiver's map",
                                });
                            }
                            let eta = current.step.clone();
                            let prior_curvature = current.curvature.clone();
                            let (
                                delta,
                                _unit,
                                alignment,
                                covector,
                                moves,
                                unit_norms,
                                norm,
                                prior_reading,
                            ) =
                                self.preview_receiving_map_delta(
                                    deposit.producer_material(),
                                    candidate,
                                    &eta,
                                    prior,
                                )?;
                            let alignment = floor(&alignment);
                            let covector = ceiling(&covector);
                            #[cfg(test)]
                            record_robust_contact_candidate(RobustContactCandidateTerm {
                                locus: *locus,
                                family: Family::Map,
                                eta: eta.clone(),
                                actual_raw_delta: delta.entries().to_vec(),
                                center_pairing: &alignment * &eta,
                                error_defect: Rat::zero(),
                                robust_lower_unit: alignment.clone(),
                                receiver_prior: prior_reading.clone(),
                            });
                            if delta.entries().iter().all(Rat::is_zero) {
                                if &eta * &covector > Rat::one() {
                                    steps[index] = Some(current.halved());
                                    changed_exponent = true;
                                } else {
                                    steps[index] = Some(CertifiedStep {
                                        exponent: current.exponent,
                                        step: eta.clone(),
                                        alignment: Rat::zero(),
                                        curvature: Rat::zero(),
                                        covector: covector.clone(),
                                    });
                                }
                                actual_linear_faces.borrow_mut().insert(key, LinearFace {
                                    kind: *kind,
                                    alignment: Rat::zero(),
                                    covector,
                                    moves: Rat::zero(),
                                    unit: (Rat::zero(), Rat::zero()),
                                    norm: Rat::zero(),
                                });
                            } else if !alignment.is_positive() {
                                robust_alignment_refused = true;
                            } else {
                                let Some(mut replacement) =
                                    CertifiedStep::certify(&alignment, &Rat::zero(), &covector)?
                                else {
                                    return Err(HnnError::Unadmitted {
                                        reason: "the actual receiving-map candidate satisfies its covector scale",
                                    });
                                };
                                if replacement.step > eta {
                                    replacement.step = eta.clone();
                                    replacement.exponent = current.exponent;
                                }
                                if replacement.step != eta {
                                    steps[index] = Some(replacement);
                                    changed_exponent = true;
                                } else {
                                    replacement.curvature = prior_curvature;
                                    steps[index] = Some(replacement);
                                }
                                actual_linear_faces.borrow_mut().insert(key, LinearFace {
                                    kind: *kind,
                                    alignment,
                                    covector,
                                    moves,
                                    unit: unit_norms,
                                    norm,
                                });
                            }
                            actual_receiver_deltas.insert(*locus, delta);
                        }
                        if changed_exponent {
                            continue;
                        }
                        if robust_alignment_refused {
                            return Err(HnnError::Unadmitted {
                                reason: "the actual joint contact candidate has positive robust alignment",
                            });
                        }
                    }
                    if let Some(precision) = precision {
                        // Exact full-deposit scope: only R's numerical endpoint is
                        // re-expressed. Every other native family remains in the
                        // SAME certificate, whose mixed gains read this actual R.
                        let mut changed_exponent = false;
                        for candidate in linear {
                            let (locus, kind, _, _, _, _) = candidate;
                            if *kind != LinearLocus::Receiving(precision.ring()) { continue; }
                            let key = (*locus, Family::Map);
                            let Some(index) = place.get(&key).copied() else { continue; };
                            let Some(current) = steps[index].as_ref() else { continue; };
                            let eta = current.step.clone();
                            let prior_curvature = current.curvature.clone();
                            precision.step_progress("receiving endpoint preview:start", *locus, Family::Map, current.exponent)?;
                            let (delta, _, alignment, covector, moves, unit, norm, _) =
                                self.preview_receiving_map_delta_with_precision(
                                    deposit.producer_material(), candidate, &eta, prior, Some(precision),
                                )?;
                            let alignment = floor(&alignment);
                            let covector = ceiling(&covector);
                            let actual_null = delta.entries().iter().all(Rat::is_zero);
                            if actual_null {
                                if &eta * &covector > Rat::one() {
                                    steps[index] = Some(current.halved());
                                    changed_exponent = true;
                                } else {
                                    steps[index] = Some(CertifiedStep {
                                        exponent: current.exponent, step: eta,
                                        alignment: Rat::zero(), curvature: Rat::zero(),
                                        covector: covector.clone(),
                                    });
                                }
                                actual_linear_faces.borrow_mut().insert(key, LinearFace {
                                    kind: *kind, alignment: Rat::zero(), covector,
                                    moves: Rat::zero(), unit: (Rat::zero(), Rat::zero()), norm: Rat::zero(),
                                });
                            } else {
                                let Some(mut replacement) = CertifiedStep::certify(
                                    &alignment, &Rat::zero(), &covector,
                                )? else {
                                    return Err(HnnError::Unadmitted {
                                        reason: "the full precision candidate has positive actual receiving-map alignment",
                                    });
                                };
                                if replacement.step > eta {
                                    replacement.step = eta.clone(); replacement.exponent = current.exponent;
                                }
                                if replacement.step != eta {
                                    changed_exponent = true;
                                } else { replacement.curvature = prior_curvature; }
                                steps[index] = Some(replacement);
                                actual_linear_faces.borrow_mut().insert(key, LinearFace {
                                    kind: *kind, alignment, covector, moves, unit, norm,
                                });
                            }
                            actual_receiver_deltas.insert(*locus, delta);
                        }
                        if changed_exponent { continue; }
                        precision.certificate_pass(parts.len())?;
                    }
                    if let Some(precision) = precision { precision.pulse("all-family curvature reading:start")?; }
                    let read = reading(&steps)?;
                    if let Some(precision) = precision {
                        precision.certificate_values(&read, &steps)?;
                    }
                    // Each family's own certificate at the rays' ends: a step it no longer admits
                    // is halved.
                    let mut changed = false;
                    for (index, (step, (gain, moves))) in steps.iter_mut().zip(&read).enumerate() {
                        let certified = step
                            .as_mut()
                            .expect("a positive alignment certifies a step");
                        let curvature = &score * gain * moves;
                        if certified.admits(&curvature) {
                            certified.curvature = curvature;
                        } else {
                            if let Some(precision) = precision
                                && parts[index].0 == Locus::ReceivingMap(precision.ring())
                                && parts[index].1 == Family::Map
                                && gain == &Rat::one()
                                && let Some(candidate) = linear.iter().find(|c| c.0 == parts[index].0)
                                && precision.fixed_own_tail(candidate, certified, &score, &curvature, prior)?
                            {
                                // SAME nonzero realized Delta for all smaller positive
                                // dyadic eta: moves=B(Delta)/eta², robust a=A(Delta)/eta.
                                // significant's dyadic face obeys eta*floor(a/eta)=floor(a).
                                // Receiving gain is exactly one; hence eta*C<=a is
                                // eta-INVARIANT on this proved tail. No smaller eta can
                                // repair the own refusal, regardless of other family steps.
                                // End only this representation branch; keep the reached
                                // comparison and all other declared endpoint candidates.
                                return Err(HnnError::Unadmitted {
                                    reason: coarsening::FIXED_TAIL,
                                });
                            }
                            *certified = certified.halved();
                            if let Some(precision) = precision { precision.step_progress("own certificate:halved", parts[index].0, parts[index].1, certified.exponent)?; }
                            changed = true;
                        }
                    }
                    if changed {
                        continue;
                    }
                    if let Some(precision) = precision { precision.pulse("actual joint bounds:start")?; }
                    let bounds = bounds_of(&read);
                    if let Some(precision) = precision { precision.value_progress("actual joint certificate:start", bounds.iter())?; }
                    let certified: Vec<&CertifiedStep> = steps
                        .iter()
                        .map(|step| {
                            step.as_ref()
                                .expect("a positive alignment certifies a step")
                        })
                        .collect();
                    let joint = joint_of(&certified, &bounds);
                    if let Some(precision) = precision { precision.pulse(if joint.holds() { "joint certificate:admitted" } else { "joint certificate:refused" })?; }
                    #[cfg(test)]
                    LAST_ROBUST_CONTACT_CANDIDATE.with_borrow_mut(|slot| {
                        if let Some(probe) = slot.as_mut() {
                            probe.joint_holds = Some(joint.holds());
                        }
                    });
                    if !joint.holds() {
                        // The family whose halving gains the joint certificate most,
                        // `½ η (s m (2 Σ η m − ½ η m) − a)`; the first in the deposit's order at a
                        // tie.
                        let total: Rat = certified
                            .iter()
                            .zip(&bounds)
                            .zip(&realized)
                            .filter(|(_, realized)| **realized)
                            .map(|((step, bound), _)| &step.step * bound)
                            .sum();
                        let two = rat(2, 1);
                        let mut worst: Option<(usize, Rat)> = None;
                        for (index, (step, bound)) in certified.iter().zip(&bounds).enumerate() {
                            if !realized[index] {
                                continue;
                            }
                            let moved = &step.step * bound;
                            let gained = &step.step
                                * (&score * bound * (&two * &total - &moved / &two)
                                    - &step.alignment)
                                / &two;
                            if worst.as_ref().is_none_or(|(_, kept)| gained > *kept) {
                                worst = Some((index, gained));
                            }
                        }
                        let (index, _) = worst.expect("a stepping family");
                        let step = steps[index].as_mut().expect("a stepping family");
                        *step = step.halved();
                        if let Some(precision) = precision { precision.step_progress("joint certificate:halved", parts[index].0, parts[index].1, step.exponent)?; }
                        continue;
                    }
                    break (steps, read, bounds, joint, actual_deltas, actual_receiver_deltas);
                }
            }
            StepSource::Declared(declared) => {
                // One declared candidate: each stepping family at its declared exponent, the
                // covector-scale bound kept, nothing halved and nothing searched.
                let mut steps: Vec<Option<CertifiedStep>> = Vec::with_capacity(parts.len());
                for (locus, family, part) in &parts {
                    let Some(exponent) = declared.exponent(*locus, *family) else {
                        return Ok(Err(DeclaredStepRefusal::Undeclared {
                            locus: *locus,
                            family: *family,
                        }));
                    };
                    let (a, c) = alignment(part);
                    let step = crate::holon::deposition::dyadic(exponent);
                    if &step * &c > Rat::one() {
                        return Ok(Err(DeclaredStepRefusal::CovectorScale {
                            locus: *locus,
                            family: *family,
                            exponent,
                        }));
                    }
                    steps.push(Some(CertifiedStep {
                        exponent,
                        step,
                        alignment: a,
                        curvature: Rat::zero(),
                        covector: c,
                    }));
                }
                if let Some(&(locus, family)) =
                    declared.families().find(|key| !place.contains_key(*key))
                {
                    return Ok(Err(DeclaredStepRefusal::Undeclared { locus, family }));
                }
                // The readings at the declared rays' ends, recorded beside the step.
                let read = reading(&steps)?;
                for (step, (gain, moves)) in steps.iter_mut().zip(&read) {
                    if let Some(step) = step.as_mut() {
                        step.curvature = &score * gain * moves;
                    }
                }
                let bounds = bounds_of(&read);
                let certified: Vec<&CertifiedStep> = steps.iter().flatten().collect();
                let joint = joint_of(&certified, &bounds);
                (steps, read, bounds, joint, BTreeMap::new(), BTreeMap::new())
            }
        };
        let (readout, amplitude) = gains(&steps);
        let readings: BTreeMap<(Locus, Family), StepReading> = parts
            .iter()
            .zip(&steps)
            .zip(read)
            .zip(bounds)
            .map(|((((locus, family, _), step), (gain, moves)), bound)| {
                (
                    (*locus, *family),
                    StepReading {
                        family: *family,
                        step: step.clone().expect("a positive alignment certifies a step"),
                        gain,
                        moves,
                        bound,
                        readout: readout.clone(),
                        amplitude: amplitude.clone(),
                        actual_null: actual_deltas
                            .get(&(*locus, *family))
                            .map(|delta| delta.iter().all(Rat::is_zero))
                            .or_else(|| {
                                actual_receiver_deltas
                                    .get(locus)
                                    .map(|delta| delta.entries().iter().all(Rat::is_zero))
                            }),
                        contact_candidate_scope: deposit.contact_candidate_scope().copied(),
                    },
                )
            })
            .collect();
        Ok(Ok((readings, Some(joint), pumped_reading, loaded_read(&steps)?, actual_deltas, actual_receiver_deltas)))
    }

    /// **The successor of a staged deposit** (design (c), `deposit`): each linear locus's step
    /// prepared at its unit step (its Gram carried and its chart refined) and each factor family's
    /// (its statistic carried, its unit step `G_x / h_x′` read), all certified together against every
    /// family's gains and moves (module header, "The certified step", "The factor families' certified
    /// step") and carried; the commit advanced; the storage growth certified (a deposit with none
    /// certified is refused); and the budget checked on the successor's exact bits before anything
    /// is published. Refused with [`HnnError::ConstitutionBudget`] past `B_Θ`, with
    /// [`HnnError::StaleDeposit`] when the deposit was computed at another commit, with
    /// [`HnnError::ReleasedLocus`] when it names a released locus, with
    /// [`HnnError::RepeatedFactorStep`] when it steps one family twice, and with the certified step's
    /// refusals. A loaded resonator's gain step whose carried gain would be `≤ 0` backtracks to the
    /// midpoint of the admissible side and is named in the reading ([`GainBacktrack`]): deposition
    /// never releases a family. The budget reads every unreleased locus: with no admitted family
    /// declared, the resident holds them all ([`Constitution::deposited_within`]).
    ///
    /// [definition; agent-inferred, October 11; the enforcement record §3] Crate-private: the
    /// candidate arithmetic of the roles that compare and deposit on their own material (the
    /// predictor, the physical action, the contact cut). The public publication is
    /// [`Constitution::published`].
    pub(crate) fn deposited(&self, deposit: &Deposit) -> Result<(Self, DepositReading), HnnError> {
        self.deposited_within(deposit, &self.held())
    }

    /// [definition; agent-inferred, October 11; the enforcement record §3] **The checked
    /// publication's moving pass**: refused unless `issuer`'s occurrence staged the deposit
    /// ([`crate::hnn::port::Issuer::stage`]) and it was computed on this material at this commit;
    /// then [`Constitution::deposited_within`]'s law. The resident's `issuer` is private to it, so a
    /// deposit one resident compared is published by no other.
    ///
    /// [definition; agent-inferred, October 11; device debt #76] Crate-private: its successor is the
    /// moved candidate, which commits only under the receiving comparison's admission. A backend's
    /// resident publishes a staged deposit through [`crate::hnn::reference::Successors`] (`of`, which
    /// calls this, then `admitted`), so no realization commits a moved candidate unadmitted.
    pub(crate) fn published(
        &self,
        deposit: &Deposit,
        retained: &BTreeSet<Locus>,
        issuer: &crate::hnn::port::Issuer,
    ) -> Result<(Self, DepositReading), HnnError> {
        if deposit.cut() != Some(issuer.occurrence()) {
            return Err(HnnError::ForeignDeposit {
                commit: deposit.commit(),
            });
        }
        // [definition; agent-inferred, October 11] The common issuance's publication check
        // (`receiver::reception::comparison::check_witnessed_publication`): a deposit composed under a
        // comparison publishes only on the present law of the producer that issued it, this resident's
        // occurrence at this commit. The adapter law's own checks (the producer's material and commit,
        // the staged cut) stay beside it.
        if let Some(witness) = deposit.comparison_witness() {
            let present = crate::hnn::reference::ComparisonProvenance {
                occurrence: Some(issuer.occurrence()),
                commit: self.commit,
            };
            crate::receiver::reception::comparison::check_witnessed_publication(witness, &present, &())
                .map_err(|reason| HnnError::Unadmitted { reason })?;
        }
        self.deposited_within(deposit, retained)
    }

    /// [definition; agent-inferred, October 11; the enforcement record §3] **The deposit's
    /// producer**: refused at another commit ([`HnnError::StaleDeposit`]) and on other material
    /// ([`HnnError::ForeignDeposit`]). Every successor law's entry reads it; the budget's retries on
    /// a forgetting predecessor are the law's own and do not re-enter here.
    fn admit_producer(&self, deposit: &Deposit) -> Result<(), HnnError> {
        if deposit.commit() != self.commit {
            return Err(HnnError::StaleDeposit {
                staged: deposit.commit(),
                published: self.commit,
            });
        }
        if !deposit.produced_on(self) {
            return Err(HnnError::ForeignDeposit {
                commit: deposit.commit(),
            });
        }
        Ok(())
    }

    /// [definition; agent-inferred, October 4; record B §8] **Every unreleased locus**, the
    /// retention of a resident that admits no collapse family.
    pub fn held(&self) -> BTreeSet<Locus> {
        self.bits_by_locus()
            .into_iter()
            .map(|(locus, _)| locus)
            .collect()
    }

    /// [definition; agent-inferred, October 4; record B §8] **The successor of a staged deposit
    /// against the resident's retention** ([`Constitution::deposited`]): `B_Θ` bounds the bits of
    /// `retained`, the loci the admitted family's collapse keeps
    /// ([`crate::hnn::retention::retained`]), since after the collapse those are what the resident
    /// holds. The collapse releases only loci outside `retained`, so it changes no refusal; the
    /// lock's half-turn reads the same set ([`LockProposal`]).
    ///
    /// [definition; agent-inferred, October 11; the
    /// [forgetting record](../../../../research/records/2026-10-11_A_BUDGET_NEVER_STOPS_DEPOSITION_IT_FORGETS_PRECISION_AND_CONFIDENCE_AT_RETAINED_ADDRESSES.md)
    /// §5] **A successor past `B_Θ` is answered, never stopped** ([`Constitution::within_budget`]):
    /// the predecessor forgets (carried precision first, then confidence at its least evidenced
    /// addresses) and the same deposit is retried on it, then the successor forgets what the deposit
    /// itself added; the reading names every forgetting ([`DepositReading::forgotten`]) and what it
    /// changed in the deposit's own update ([`DepositReading::answer_change`]). Only a successor that
    /// every admitted forgetting leaves past `B_Θ` is refused with [`HnnError::ConstitutionBudget`],
    /// the predecessor published as it was.
    pub(crate) fn deposited_within(
        &self,
        deposit: &Deposit,
        retained: &BTreeSet<Locus>,
    ) -> Result<(Self, DepositReading), HnnError> {
        self.admit_producer(deposit)?;
        self.within_budget(deposit, retained, None, PriorStep::Move)
    }

    /// [definition; agent-inferred, October 10; the prior certificate record §2] **The held
    /// successor**: [`Constitution::deposited_within`] with every located receiving prior held. Each
    /// pair reads its window's terms and locates its member, and nothing moves: where the member
    /// differs from the prior in force, the reading names [`PriorHeld::Comparison`]. Every other law
    /// is the moving pass's, so the two successors differ only by the moves.
    pub(crate) fn deposited_within_holding_priors(
        &self,
        deposit: &Deposit,
        retained: &BTreeSet<Locus>,
    ) -> Result<(Self, DepositReading), HnnError> {
        self.admit_producer(deposit)?;
        self.within_budget(deposit, retained, None, PriorStep::Hold)
    }

    /// Source-private native contact consumer. ContactCut constructs the witness
    /// from its own producing operands; ring/source/receiving families cannot change
    /// under its ray. The complete current constitution remains resident (held()).
    pub(crate) fn deposited_with_contact_spans(&self, deposit:&Deposit,
        loaded:&crate::hnn::word::finite_gain::FiniteContactSpans)
        -> Result<(Self,DepositReading),HnnError>
    {
        Self::contact_only(deposit)?;
        self.admit_producer(deposit)?;
        self.within_budget(deposit, &self.held(), Some(loaded), PriorStep::Move)
    }

    /// [definition; agent-inferred, October 11; the forgetting record §5] **The certified deposit's
    /// successor within `B_Θ`.** The deposit is taken as it stands; a successor whose bits over
    /// `retained` exceed `B_Θ` is answered in this order, each step only while the bits still exceed
    /// it:
    /// 1. **The predecessor forgets, the same deposit is retried.** The loci that grew most are named
    ///    first ([`Constitution::grown`]), and the predecessor forgets
    ///    ([`Constitution::forgotten_until`]) until its own bits fall by the overflow. No forgetting
    ///    moves a present reading, so the staged deposit's returns are the forgetting predecessor's
    ///    own, and it is retried at the same commit; its steps, charts and carries are the new
    ///    predecessor's, so its update changes ([`DepositReading::answer_change`]). Repeated while a
    ///    forgetting remains.
    /// 2. **The successor forgets** what the deposit itself added, the same way.
    /// 3. Otherwise the typed refusal [`HnnError::ConstitutionBudget`], naming the loci that grew
    ///    most, with the successor's bits after every forgetting; the predecessor stays published
    ///    and the next deposit is taken on its own.
    ///
    /// The whole is one publication and one commit; `B_Θ` is never raised.
    fn within_budget(
        &self,
        deposit: &Deposit,
        retained: &BTreeSet<Locus>,
        loaded: Option<&crate::hnn::word::finite_gain::FiniteContactSpans>,
        prior: PriorStep,
    ) -> Result<(Self, DepositReading), HnnError> {
        self.within_budget_with_precision(deposit, retained, loaded, prior, None)
    }

    fn within_budget_with_precision(
        &self,
        deposit: &Deposit,
        retained: &BTreeSet<Locus>,
        loaded: Option<&crate::hnn::word::finite_gain::FiniteContactSpans>,
        prior: PriorStep,
        precision: Option<&coarsening::FullPrecisionEndpoint>,
    ) -> Result<(Self, DepositReading), HnnError> {
        let robust = deposit
            .joint_uncertainties()
            .values()
            .any(|bound| bound.epsilon.iter().any(|radius| !radius.is_zero()));
        let attempt = |base: &Self| {
            base.deposited_in_with_precision(deposit, retained, loaded, DepositMode::Certified, prior, precision)?
                .published()
        };
        let (mut next, mut reading) = attempt(self)?;
        if next.bits_within(retained) <= self.budget {
            return Ok((next, reading));
        }
        let unanswered = next.clone();
        let named = self.grown(&next, retained);
        let mut moves = Vec::new();
        let mut base = self.clone();
        loop {
            let overflow = next.bits_within(retained) - self.budget;
            let target = base.bits_within(retained).saturating_sub(overflow);
            let (reduced, taken) = base.forgotten_until(retained, &named, target)?;
            if taken.is_empty() {
                break;
            }
            base = reduced;
            moves.extend(taken);
            (next, reading) = attempt(&base)?;
            if next.bits_within(retained) <= self.budget {
                return Ok(Self::answered(next, reading, moves, &unanswered));
            }
        }
        let (reduced, taken) = next.forgotten_until(retained, &named, self.budget)?;
        moves.extend(taken);
        let bits = reduced.bits_within(retained);
        if bits <= self.budget {
            if precision.is_some() && reduced != next {
                return Err(HnnError::Unadmitted {
                    reason: "a full precision budget answer cannot reuse a candidate changed after certification and pricing",
                });
            }
            if robust && !same_joint_raw_material(&next, &reduced, deposit)? {
                return Err(HnnError::Unadmitted {
                    reason: "a finite joint candidate is refused when successor forgetting changes its certified R/C/K/D ray",
                });
            }
            return Ok(Self::answered(reduced, reading, moves, &unanswered));
        }
        Err(HnnError::ConstitutionBudget {
            bits,
            budget: self.budget,
            commit: self.commit,
            loci: named,
        })
    }

    /// The successor with the forgetting that answered its budget named in its reading, and the
    /// change it made in the deposit's own map updates against the unanswered successor.
    fn answered(
        next: Self,
        mut reading: DepositReading,
        moves: Vec<Forgetting>,
        unanswered: &Self,
    ) -> (Self, DepositReading) {
        let mut change = Vec::new();
        for (g, (published, plain)) in next.rings.iter().zip(&unanswered.rings).enumerate() {
            for (locus, now, then) in [
                (Locus::Element(g), Some(&published.contrast), Some(&plain.contrast)),
                (Locus::SourcePort(g), published.source.as_ref(), plain.source.as_ref()),
                (Locus::ReceivingMap(g), published.receiving.as_ref(), plain.receiving.as_ref()),
            ] {
                if let (Some(now), Some(then)) = (now, then) {
                    for (entry, (a, b)) in
                        now.map.entries().iter().zip(then.map.entries()).enumerate()
                    {
                        if a != b {
                            change.push((locus, entry, a - b));
                        }
                    }
                }
            }
        }
        reading.bits = next.exact_bits();
        reading.forgotten = moves;
        reading.answer_change = change;
        (next, reading)
    }

    /// **The loci that grew most** from this constitution to `next`, over `retained`: the four with
    /// the largest growth of exact bits, largest first (the budget refusal's naming).
    fn grown(&self, next: &Self, retained: &BTreeSet<Locus>) -> Vec<Locus> {
        let predecessor = self.bits_by_locus();
        let mut grown: Vec<(Locus, i128)> = next
            .bits_by_locus()
            .into_iter()
            .filter(|(locus, _)| retained.contains(locus))
            .map(|(locus, after)| {
                let before = predecessor
                    .iter()
                    .find(|(l, _)| *l == locus)
                    .map_or(0, |(_, bits)| *bits);
                (locus, i128::from(after) - i128::from(before))
            })
            .collect();
        grown.sort_by(|a, b| b.1.cmp(&a.1));
        grown.into_iter().take(4).map(|(locus, _)| locus).collect()
    }

    /// [definition; agent-inferred, October 11; the forgetting record §5] **Forgetting until the bits
    /// over `retained` reach `target`**, or until nothing is left to forget: first every retained
    /// locus's carried precision ([`Forgotten::Precision`]), then rounds of confidence
    /// ([`Constitution::confidence_forgotten_at`]), the named loci in the first round and every
    /// retained locus after, each round forgetting the less evidenced half of each normal law's
    /// remaining support. The order is declared, not derived from any receiver: low diagonal
    /// evidence is not a mode, a spectral gap or a receiver's silence. A round that moves nothing ends
    /// it. Each step checks the target, so nothing is forgotten past it.
    pub(crate) fn forgotten_until(
        &self,
        retained: &BTreeSet<Locus>,
        named: &[Locus],
        target: u64,
    ) -> Result<(Self, Vec<Forgetting>), HnnError> {
        let mut theta = self.clone();
        let mut moves = Vec::new();
        if theta.bits_within(retained) <= target {
            return Ok((theta, moves));
        }
        for &locus in retained {
            if let Some(taken) = theta.precision_forgotten_at(locus)? {
                moves.push(taken);
                if theta.bits_within(retained) <= target {
                    return Ok((theta, moves));
                }
            }
        }
        let first: Vec<Locus> = named
            .iter()
            .copied()
            .filter(|locus| retained.contains(locus))
            .collect();
        let every: Vec<Locus> = retained.iter().copied().collect();
        let mut round = 0usize;
        loop {
            let loci = if round == 0 { &first } else { &every };
            let mut moved = false;
            for &locus in loci {
                if let Some(taken) = theta.confidence_forgotten_at(locus)? {
                    moves.push(taken);
                    moved = true;
                    if theta.bits_within(retained) <= target {
                        return Ok((theta, moves));
                    }
                }
            }
            if round > 0 && !moved {
                return Ok((theta, moves));
            }
            round += 1;
        }
    }

    /// The normal law at a locus: the element's contrast port, the source port, the receiving map.
    fn law_at(&self, locus: Locus) -> Option<&NormalLaw> {
        match locus {
            Locus::Element(g) => self.rings.get(g).map(|material| &material.contrast),
            Locus::SourcePort(g) => self.rings.get(g).and_then(|material| material.source.as_ref()),
            Locus::ReceivingMap(g) => self
                .rings
                .get(g)
                .and_then(|material| material.receiving.as_ref()),
            _ => None,
        }
    }

    fn law_at_mut(&mut self, locus: Locus) -> Option<&mut NormalLaw> {
        match locus {
            Locus::Element(g) => self.rings.get_mut(g).map(|material| &mut material.contrast),
            Locus::SourcePort(g) => self
                .rings
                .get_mut(g)
                .and_then(|material| material.source.as_mut()),
            Locus::ReceivingMap(g) => self
                .rings
                .get_mut(g)
                .and_then(|material| material.receiving.as_mut()),
            _ => None,
        }
    }

    /// A locus's exact bits (zero once released).
    fn locus_bits(&self, locus: Locus) -> u64 {
        self.bits_by_locus()
            .into_iter()
            .find(|(at, _)| *at == locus)
            .map_or(0, |(_, bits)| bits)
    }

    /// [definition; agent-inferred, October 11; the forgetting record §2] **A locus's carried
    /// precision below its fine lattice released** ([`Forgotten::Precision`]; `Carry`'s release at the
    /// precision `k_m` of the clock it advances the locus to): every carried remainder of the
    /// locus's arrays, its normal law's and its factor families' alike. No entry moves. `None` on a
    /// released locus or where every remainder already lies on its fine lattice.
    fn precision_forgotten_at(&mut self, locus: Locus) -> Result<Option<Forgetting>, HnnError> {
        if self.released.contains(&locus) {
            return Ok(None);
        }
        let Ok(lattice) = self.lattice(locus) else {
            return Ok(None);
        };
        let clock = self.clock(locus).checked_add(1).ok_or(HnnError::CountOverflow)?;
        let precision = gamma_length(clock);
        let before = self.locus_bits(locus);
        let mut released: Vec<(Carrier, usize, Rat)> = Vec::new();
        if let Some(law) = self.law_at_mut(locus) {
            if let Some(state)=&law.receiving_release {state.admit(law)?;}
            let codec_mesh=law.map_codec.map(|codec|codec.mesh());
            let bounded=law.receiving_release.is_some();
            for (carrier, carry) in [
                (Carrier::Map, &mut law.map_carry),
                (Carrier::Gram, &mut law.gram_carry),
            ] {
                // Exact remains a separate baseline. Bounded Map precision is
                // its own decoder's fine cell, not the Gram locus's coarse cell.
                if carrier == Carrier::Map && codec_mesh.is_some() && !bounded { continue; }
                let mesh=if carrier==Carrier::Map {codec_mesh.unwrap_or(lattice)} else {lattice};
                released.extend(
                    carry
                        .released_below(&mesh, precision)
                        .into_iter()
                        .map(|(entry, part)| (carrier, entry, part)),
                );
            }
            law.observe_precision_forgetting(&released,lattice,clock)?;
        }
        for ((at, carrier), carry) in self.carries.iter_mut() {
            if *at == locus {
                released.extend(
                    carry
                        .released_below(&lattice, precision)
                        .into_iter()
                        .map(|(entry, part)| (*carrier, entry, part)),
                );
            }
        }
        self.carries.retain(|_, carry| !carry.0.is_empty());
        if released.is_empty() {
            return Ok(None);
        }
        self.clocks.insert(locus, clock);
        Ok(Some(Forgetting {
            locus,
            kind: Forgotten::Precision,
            clock,
            released,
            bits: (before, self.locus_bits(locus)),
            probes: Vec::new(),
        }))
    }

    /// [definition; agent-inferred, October 11; the forgetting record §3] **One round of confidence
    /// forgetting at a locus**: the less evidenced half (rounded up) of its normal law's support
    /// forgotten ([`NormalLaw::confidence_forgotten`]), least first by the excess `H_ii − 2^k` of the
    /// actual carried Gram's diagonal (ties by address). A declared order: the budget releases first
    /// the confidence the least evidence built, and repeated rounds empty the support. `None` off a
    /// normal law, on an empty support, or where the law's forgetting is refused (an uncertified
    /// chart or inertia leaves the locus as it was).
    fn confidence_forgotten_at(&mut self, locus: Locus) -> Result<Option<Forgetting>, HnnError> {
        let Some(law) = self.law_at(locus) else {
            return Ok(None);
        };
        if self.released.contains(&locus) || law.chart.support.is_empty() {
            return Ok(None);
        }
        let prior = law.chart.prior();
        let mut order: Vec<(Rat, usize)> = law
            .chart
            .support
            .iter()
            .map(|&i| (&law.gram[i][i] - &prior, i))
            .collect();
        order.sort();
        let count = order.len().div_ceil(2);
        let coordinates: BTreeSet<usize> = order.into_iter().take(count).map(|(_, i)| i).collect();
        match self.forget_confidence(locus, &coordinates) {
            Ok(taken) => Ok(taken),
            Err(HnnError::Linear(_) | HnnError::Unadmitted { .. }) => Ok(None),
            Err(refusal) => Err(refusal),
        }
    }

    /// The confidence at the given addresses of a locus's normal law forgotten, with the diagonal
    /// probes before and after and the clock advanced; `None` when nothing was held there.
    fn forget_confidence(
        &mut self,
        locus: Locus,
        coordinates: &BTreeSet<usize>,
    ) -> Result<Option<Forgetting>, HnnError> {
        let rule = self.chart_rule(locus)?;
        let Some(law) = self.law_at(locus).cloned() else {
            return Ok(None);
        };
        let Some((next, closed, released)) = law.confidence_forgotten(coordinates, &rule)? else {
            return Ok(None);
        };
        let mut probes = Vec::new();
        for &coordinate in &closed {
            if let (Some(before), Some(after)) =
                (law.probe(coordinate, &rule)?, next.probe(coordinate, &rule)?)
            {
                probes.push((coordinate, before, after));
            }
        }
        let before = self.locus_bits(locus);
        *self.law_at_mut(locus).expect("the law read above") = next;
        let clock = self.clock(locus) + 1;
        self.clocks.insert(locus, clock);
        Ok(Some(Forgetting {
            locus,
            kind: Forgotten::Confidence {
                coordinates: closed.into_iter().collect(),
            },
            clock,
            released,
            bits: (before, self.locus_bits(locus)),
            probes,
        }))
    }

    /// [definition; agent-inferred, October 11; the forgetting record §3] **A declared forgetting at
    /// one locus, published as a commit**: its carried precision released, then the confidence at the
    /// given addresses of its normal law (none when `addresses` is empty). Every present reading is
    /// unchanged; the next update is not. The commit counter advances when anything moved, so a
    /// deposit staged against the predecessor is refused ([`HnnError::StaleDeposit`]). Refused on a
    /// released locus, and where the law's forgetting is refused (its chart or its inertia
    /// uncertified).
    pub fn forgotten(
        &self,
        locus: Locus,
        addresses: &BTreeSet<usize>,
    ) -> Result<(Self, Vec<Forgetting>), HnnError> {
        if self.released.contains(&locus) {
            return Err(HnnError::ReleasedLocus { locus });
        }
        let mut next = self.clone();
        let mut moves = Vec::new();
        if let Some(taken) = next.precision_forgotten_at(locus)? {
            moves.push(taken);
        }
        if !addresses.is_empty()
            && let Some(taken) = next.forget_confidence(locus, addresses)?
        {
            moves.push(taken);
        }
        if !moves.is_empty() {
            next.commit += 1;
        }
        Ok((next, moves))
    }

    /// The finite contact span's scope: no linear step, and every factor step at a channel.
    fn contact_only(deposit: &Deposit) -> Result<(), HnnError> {
        if !deposit.linear().is_empty() || deposit.factors().iter().any(|s|
            !matches!(s.gradient.locus(),Locus::Channel(_))) {
            return Err(HnnError::Realization { what: "the finite contact span keeps ring and receiving material fixed" });
        }
        Ok(())
    }

    /// [definition; agent-inferred, October 9; the medium-of-joints record §7] **The first reach
    /// of each reached contact family, read from this native pass's own state**
    /// ([`first_reach_scan`]). The deposit runs the native law of
    /// [`Constitution::deposited_with_contact_spans`] through its validations, pass 1 (each
    /// family's statistic `h′` carried) and its certificate (each family's `k_cert(f)`), and stops
    /// before pass 2. For each certified family `f` with unit step `d_f = G_f / h′_f` (the boost's
    /// column signs taken, as pass 2 takes them) it reads, entry by entry, the parts `r_i` pass 2
    /// would meet (the staged residual and the carried remainder, exactly as `carried_entry` reads
    /// them) and returns `k_f`, the least `k ≥ k_cert(f)` at which the owner's own split of
    /// `2^k d_{f,i} + r_i` leaves its cell at some entry. The families are declared together, each
    /// at its own `k_f`: one joint candidate, no search over candidates. No family with a step
    /// refuses typed ([`DeclaredStepRefusal::NoReach`]).
    pub(crate) fn first_reach(
        &self,
        deposit: &Deposit,
        loaded: &crate::hnn::word::finite_gain::FiniteContactSpans,
    ) -> Result<Result<DeclaredExponents, DeclaredStepRefusal>, HnnError> {
        Self::contact_only(deposit)?;
        self.admit_producer(deposit)?;
        match self.deposited_in(deposit, &self.held(), Some(loaded), DepositMode::FirstReach, PriorStep::Move)? {
            DepositOutcome::Reached(declared) => Ok(Ok(declared)),
            DepositOutcome::Refused(refusal) => Ok(Err(refusal)),
            DepositOutcome::Published(..) => Err(HnnError::Realization {
                what: "a first-reach read publishes no successor",
            }),
        }
    }

    /// [definition; agent-inferred, October 9; the medium-of-joints record §7] **The declared-step
    /// producer**: [`Constitution::deposited_with_contact_spans`] with each family's exponent
    /// declared instead of certified ([`StepSource::Declared`]), every other law shared (stale,
    /// reach, locus, carry, solve, storage growth, budget, the loaded span read and `η c ≤ 1`),
    /// then the native pass 2 unchanged. A family whose exponent is claimed as this pass's first
    /// reach must commit: after pass 2 its ACTUAL applied movement, read from the produced
    /// constitution against this one, is nonzero at some entry ([`CommittedReach`]); otherwise the
    /// candidate refuses typed ([`DeclaredStepRefusal::Uncommitted`]): proposed reach is not
    /// committed reach. A declared step carries no a priori curvature certificate; the candidate
    /// it produces is only admitted by `hnn::word::continuation::FiniteDecrease`.
    pub(crate) fn deposited_with_contact_spans_at(
        &self,
        deposit: &Deposit,
        loaded: &crate::hnn::word::finite_gain::FiniteContactSpans,
        declared: &DeclaredExponents,
    ) -> Result<Result<(Self, DepositReading, CommittedReach), DeclaredStepRefusal>, HnnError> {
        Self::contact_only(deposit)?;
        self.admit_producer(deposit)?;
        match self.deposited_in(
            deposit,
            &self.held(),
            Some(loaded),
            DepositMode::Declared(declared),
            PriorStep::Move,
        )? {
            DepositOutcome::Published(next, reading, Some(committed)) => {
                Ok(Ok((next, reading, committed)))
            }
            DepositOutcome::Refused(refusal) => Ok(Err(refusal)),
            DepositOutcome::Published(_, _, None) | DepositOutcome::Reached(_) => {
                Err(HnnError::Realization {
                    what: "a declared deposit publishes its successor with its committed reach",
                })
            }
        }
    }

    fn deposited_in(&self, deposit:&Deposit, retained:&BTreeSet<Locus>,
        loaded:Option<&crate::hnn::word::finite_gain::FiniteContactSpans>,
        mode: DepositMode<'_>, prior: PriorStep)
        -> Result<DepositOutcome,HnnError>
    {
        self.deposited_in_with_precision(deposit, retained, loaded, mode, prior, None)
    }

    fn deposited_in_with_precision(&self, deposit:&Deposit, retained:&BTreeSet<Locus>,
        loaded:Option<&crate::hnn::word::finite_gain::FiniteContactSpans>,
        mode: DepositMode<'_>, prior: PriorStep,
        precision: Option<&coarsening::FullPrecisionEndpoint>)
        -> Result<DepositOutcome,HnnError>
    {
        if let Some(precision) = precision {
            precision.admit_original(self, deposit, loaded, mode)?;
        } else { coarsening::admit_standard_deposit(self, deposit)?; }
        // The displacements the commit holds (the contact cut's change), when the loaded witness
        // carries them: the held-state energy certificate reads them (F9).
        let held: Option<Vec<Vec<Rat>>> =
            loaded.and_then(|spans| spans.held_displacements()).map(<[Vec<Rat>]>::to_vec);
        if deposit.commit() != self.commit {
            return Err(HnnError::StaleDeposit {
                staged: deposit.commit(),
                published: self.commit,
            });
        }
        let mut next = self.clone();
        // The deposit's steps by locus, each with its place in the deposit's order (its linear
        // steps, then its factor steps, then its class-mass steps).
        let mut groups: BTreeMap<Locus, Vec<(usize, LocusStep<'_>)>> = BTreeMap::new();
        for (index, step) in deposit.linear().iter().enumerate() {
            groups
                .entry(step.locus.locus())
                .or_default()
                .push((index, LocusStep::Linear(step)));
        }
        for (locus, steps) in &groups {
            if steps.len() > 1 {
                return Err(HnnError::RepeatedLinearStep { locus: *locus });
            }
        }
        let linear = deposit.linear().len();
        let mut families: BTreeSet<(Locus, Family)> = BTreeSet::new();
        for (index, step) in deposit.factors().iter().enumerate() {
            let locus = step.gradient.locus();
            if !families.insert((locus, step.gradient.family())) {
                return Err(HnnError::RepeatedFactorStep {
                    locus,
                    family: step.gradient.family(),
                });
            }
            groups
                .entry(locus)
                .or_default()
                .push((linear + index, LocusStep::Factor(step)));
        }
        let factors = linear + deposit.factors().len();
        for (index, step) in deposit.landmarks().iter().enumerate() {
            groups
                .entry(Locus::ReceivingMap(step.ring))
                .or_default()
                .push((factors + index, LocusStep::Landmark(step)));
        }
        let landmarks = factors + deposit.landmarks().len();
        for (index, step) in deposit.receiving().iter().enumerate() {
            groups
                .entry(Locus::ReceivingMap(step.ring))
                .or_default()
                .push((landmarks + index, LocusStep::Receiving(step)));
        }
        let resonators_to_certify: Vec<usize> = groups
            .keys()
            .filter_map(|locus| match locus {
                Locus::Resonator(ring) => Some(*ring),
                _ => None,
            })
            .collect();
        // Each locus's material and carried remainders, taken apart: a locus's steps read and
        // write only its own, so the loci run together (`hnn::realization`), each in its
        // steps' order with its own budgeted carry, at the clock it would advance it to.
        let mut local: BTreeMap<Locus, Carries> = groups
            .keys()
            .map(|locus| (*locus, Carries::new()))
            .collect();
        let mut rest = Carries::new();
        for (key, carry) in std::mem::take(&mut next.carries) {
            match local.get_mut(&key.0) {
                Some(map) => {
                    map.insert(key, carry);
                }
                None => {
                    rest.insert(key, carry);
                }
            }
        }
        let mut materials = LocusMaterial::split(&mut next.rings, &mut next.contacts, &groups);
        let mut regions: Vec<_> = groups
            .iter()
            .zip(local)
            .map(|((locus, steps), (_, carries))| (*locus, steps, materials.remove(locus), carries))
            .collect();
        drop(materials);
        // Pass 1: each locus's linear step and factor families prepared at their unit steps, the
        // loci together.
        if let Some(precision) = precision { precision.pulse("all native loci preparation:start")?; }
        let prepared: Vec<Result<Prepared, (usize, HnnError)>> = regions
            .par_iter_mut()
            .map(|(locus, steps, material, carries)| {
                self.prepare_at(*locus, steps, material.as_mut(), carries)
            })
            .collect();
        let mut first: Option<(usize, HnnError)> = None;
        let mut ready = Vec::with_capacity(prepared.len());
        for region in prepared {
            match region {
                Ok(region) => ready.push(region),
                Err(refusal) => {
                    if first.as_ref().is_none_or(|(index, _)| refusal.0 < *index) {
                        first = Some(refusal);
                    }
                }
            }
        }
        if let Some((_, refusal)) = first {
            return Err(refusal);
        }
        if let Some(precision) = precision { precision.prepared(self, deposit, &ready)?; }
        // The certificate reads every prepared step at once.
        let (certified, joint, pumped, loaded, mut actual_factor_deltas, mut actual_receiver_deltas) = {
            let linear: Vec<LinearCandidateInput<'_>> = regions
                .iter()
                .zip(&ready)
                .filter_map(|((locus, steps, ..), region)| {
                    region
                        .linear
                        .as_ref()
                        .and_then(|(index, locus_kind, prepared)| {
                            let samples = steps.iter().find_map(|(at, step)| match step {
                                LocusStep::Linear(step) if at == index => Some(step.samples.as_slice()),
                                _ => None,
                            })?;
                            prepared
                                .as_ref()
                                .map(|prepared| {
                                    (
                                        *locus,
                                        *locus_kind,
                                        prepared,
                                        samples,
                                        &region.stroke,
                                        &region.terms,
                                    )
                                })
                        })
                })
                .collect();
            let mut factors: Vec<FactorCandidateInput<'_>> = Vec::new();
            for ((locus, steps, _, carries), region) in regions.iter().zip(&ready) {
                for prepared in &region.factors {
                    let factor_step = steps.iter().find_map(|(at, step)| match step {
                        LocusStep::Factor(step) if *at == prepared.index => Some(*step),
                        _ => None,
                    }).ok_or(HnnError::Lattice { locus: *locus })?;
                    factors.push((*locus, prepared, factor_step, carries, &region.stroke));
                }
            }
            let source = match mode {
                DepositMode::Declared(declared) => StepSource::Declared(declared),
                DepositMode::Certified | DepositMode::FirstReach => StepSource::Certified,
            };
            match self.certify_steps(
                deposit.reach(),
                &linear,
                &factors,
                loaded,
                source,
                deposit,
                prior,
                precision,
            )? {
                Ok(steps) => steps,
                Err(refusal) => return Ok(DepositOutcome::Refused(refusal)),
            }
        };
        // [definition; agent-inferred, October 9] The first reach is read here, from this pass's
        // own state: after pass 1 carried each family's statistic and before pass 2 moves any
        // entry ([`Constitution::first_reach`]).
        if matches!(mode, DepositMode::FirstReach) {
            let mut reached: BTreeMap<(Locus, Family), DeclaredExponent> = BTreeMap::new();
            for ((locus, steps, material, carries), region) in regions.iter().zip(&ready) {
                for prepared in &region.factors {
                    let key = (*locus, prepared.family);
                    let Some(reading) = certified.get(&key) else {
                        continue;
                    };
                    let Family::Factor(index) = prepared.family else {
                        return Err(HnnError::Realization {
                            what: "a first reach is read on a contact factor family",
                        });
                    };
                    let step = steps
                        .iter()
                        .find_map(|(at, step)| match step {
                            LocusStep::Factor(step) if *at == prepared.index => Some(*step),
                            _ => None,
                        })
                        .ok_or(HnnError::Lattice { locus: *locus })?;
                    // The unit step pass 2 carries: `G` (its columns signed where a boost
                    // declares a signature, as `factor_step` signs them) over `h′`.
                    let gradient = match (&step.gradient, material) {
                        (
                            FactorGradient::Stiffness { gradient, .. },
                            Some(LocusMaterial::Channel(channel)),
                        ) => match &channel.boost {
                            Some(boost) => signed_columns(gradient, &boost.signature)?,
                            None => gradient.clone(),
                        },
                        (
                            FactorGradient::Storage { gradient, .. }
                            | FactorGradient::Dissipation { gradient, .. },
                            Some(LocusMaterial::Channel(_)),
                        ) => gradient.clone(),
                        _ => return Err(HnnError::Lattice { locus: *locus }),
                    };
                    let carrier = Carrier::Factor(index);
                    let entries: Vec<(Rat, Rat)> = gradient
                        .entries()
                        .iter()
                        .enumerate()
                        .map(|(i, g)| {
                            let staged = region
                                .stroke
                                .as_ref()
                                .and_then(|at| at.staged.get(&(carrier, i)))
                                .map_or_else(Rat::zero, |(residual, _)| residual.clone());
                            let previous = carries
                                .get(&(*locus, carrier))
                                .map_or_else(Rat::zero, |carry| carry.at(i));
                            (g / &prepared.scale, staged + previous)
                        })
                        .collect();
                    let lattice = self.lattice(*locus)?;
                    if let Some(reach) =
                        first_reach_scan(&lattice, reading.step.exponent, &entries)?
                    {
                        reached.insert(
                            key,
                            DeclaredExponent {
                                exponent: reach.exponent,
                                reach: Some(reach),
                            },
                        );
                    }
                }
            }
            if reached.is_empty() {
                return Ok(DepositOutcome::Refused(DeclaredStepRefusal::NoReach));
            }
            return Ok(DepositOutcome::Reached(DeclaredExponents { steps: reached }));
        }
        let mut certified = certified;
        // The standing's fold (module header, "Within a lobe", "At a node"): each standing
        // family's step held inside its lobes, and the crossings its lock chart offered proposed
        // to the lock.
        let (lobe, lock) = {
            let stepping: Vec<(usize, &[Rat], Rat)> = regions
                .iter()
                .zip(&ready)
                .filter_map(|((locus, steps, ..), region)| {
                    let Locus::Standing(g) = *locus else {
                        return None;
                    };
                    let gradient = steps.iter().find_map(|(_, step)| match step {
                        LocusStep::Factor(FactorStep {
                            gradient: FactorGradient::Standing { gradient, .. },
                            ..
                        }) => Some(gradient.as_slice()),
                        _ => None,
                    })?;
                    let scale = region
                        .factors
                        .iter()
                        .find(|prepared| prepared.family == Family::Standing)?
                        .scale
                        .clone();
                    Some((g, gradient, scale))
                })
                .collect();
            self.lobe(deposit.reach(), retained, &stepping, &mut certified)?
        };
        // Pass 2: every locus's steps in the deposit's order, each family at its certified step,
        // the loci together.
        let done: Vec<LocusDeposit> = regions
            .into_par_iter()
            .zip(ready)
            .map(|((locus, steps, mut material, mut carries), region)| {
                self.deposit_at(
                    locus,
                    steps,
                    material.as_mut(),
                    &mut carries,
                    region,
                    |family| {
                        certified
                            .get(&(locus, family))
                            .map_or_else(Rat::zero, |reading| reading.step.step.clone())
                    },
                    prior,
                    precision,
                )
                .map(|at| (locus, carries, at))
            })
            .collect();
        // The refusal is the first in the deposit's order: the one the steps taken in that order
        // meet first.
        let (mut deposited, mut refusals) = (Vec::with_capacity(done.len()), Vec::new());
        for region in done {
            match region {
                Ok(region) => deposited.push(region),
                Err(refusal) => refusals.push(refusal),
            }
        }
        if let Some((_, refusal)) = refusals.into_iter().min_by_key(|(index, _)| *index) {
            return Err(refusal);
        }
        if let Some(precision) = precision {
            precision.check_published(deposit.producer_material(), &next, &actual_receiver_deltas)?;
        }
        let robust_contact = deposit
            .joint_uncertainties()
            .values()
            .any(|bound| bound.epsilon.iter().any(|epsilon| !epsilon.is_zero()));
        if robust_contact {
            let producer = deposit.producer_material();
            let receiver = deposit.reach().ok_or(HnnError::MissingReach)?.receiver;
            let participating_contacts: BTreeSet<usize> = deposit
                .factors()
                .iter()
                .filter_map(|step| match step.gradient.locus() {
                    Locus::Channel(contact) => Some(contact),
                    _ => None,
                })
                .collect();
            for contact in participating_contacts {
                for family in 0..3 {
                    let key = (Locus::Channel(contact), Family::Factor(family));
                    if actual_factor_deltas.contains_key(&key) {
                        continue;
                    }
                    let before = factor_matrix(&producer.contacts[contact], family)?;
                    let retry = self
                        .contacts
                        .get(contact)
                        .ok_or(HnnError::Unadmitted {
                            reason: "an inactive scoped contact family keeps its retry-base address",
                        })?;
                    let retry = factor_matrix(retry, family)?;
                    let after = factor_matrix(&next.contacts[contact], family)?;
                    if before != retry || before != after {
                        return Err(HnnError::Unadmitted {
                            reason: "an unselected scoped C/K/D family remains the producer's identity action through publication",
                        });
                    }
                    let identity = vec![Rat::zero(); before.entries().len()];
                    #[cfg(test)]
                    record_robust_contact_identity(
                        Locus::Channel(contact),
                        Family::Factor(family),
                        identity.clone(),
                    );
                    actual_factor_deltas.insert(key, identity);
                }
            }
            let receiver_key = Locus::ReceivingMap(receiver);
            if !actual_receiver_deltas.contains_key(&receiver_key) {
                // An absent/unselected R direction is fixed in this candidate. Retain its
                // producer-to-successor zero delta explicitly for the mixed bound and final
                // equality check; do not invent an R step, covector, or feature move.
                let before = producer
                    .rings
                    .get(receiver)
                    .and_then(|material| material.receiving.as_ref())
                    .ok_or(HnnError::MissingReceivingMap { ring: receiver })?
                    .map();
                let current = self
                    .rings
                    .get(receiver)
                    .and_then(|material| material.receiving.as_ref())
                    .ok_or(HnnError::MissingReceivingMap { ring: receiver })?
                    .map();
                let after = next
                    .rings
                    .get(receiver)
                    .and_then(|material| material.receiving.as_ref())
                    .ok_or(HnnError::MissingReceivingMap { ring: receiver })?
                    .map();
                if current != before || after != before {
                    return Err(HnnError::Unadmitted {
                        reason: "an absent receiving-map candidate remains exactly fixed from producer through publication",
                    });
                }
                actual_receiver_deltas.insert(
                    receiver_key,
                    ExactRatMatrix::zero(before.rows(), before.columns())?,
                );
            }
            if actual_receiver_deltas.len() != 1 {
                return Err(HnnError::Unadmitted {
                    reason: "a robust contact joint candidate certifies exactly its actual receiving map",
                });
            }
            for (key, expected) in &actual_factor_deltas {
                let (Locus::Channel(contact), Family::Factor(family)) = *key else {
                    return Err(HnnError::Unadmitted {
                        reason: "a finite contact preview names a native channel factor",
                    });
                };
                let before = factor_matrix(&producer.contacts[contact], family)?;
                let after = factor_matrix(&next.contacts[contact], family)?;
                if (before.rows(), before.columns()) != (after.rows(), after.columns()) {
                    return Err(HnnError::Unadmitted {
                        reason: "the actual finite contact successor preserves its producer's factor shape",
                    });
                }
                let actual: Vec<Rat> = after
                    .entries()
                    .iter()
                    .zip(before.entries())
                    .map(|(new, old)| new - old)
                    .collect();
                if &actual != expected {
                    return Err(HnnError::Unadmitted {
                        reason: "the published finite contact factor equals its certified actual candidate ray",
                    });
                }
            }
            if deposit
                .joint_uncertainties()
                .keys()
                .any(|key| !actual_factor_deltas.contains_key(key))
            {
                return Err(HnnError::Unadmitted {
                    reason: "every nonzero joint contact radius has an actual certified factor move",
                });
            }
            for (locus, expected) in &actual_receiver_deltas {
                let Locus::ReceivingMap(ring) = *locus else {
                    return Err(HnnError::Unadmitted {
                        reason: "a robust joint receiving preview names its receiving-map locus",
                    });
                };
                let before = producer
                    .rings
                    .get(ring)
                    .and_then(|material| material.receiving.as_ref())
                    .ok_or(HnnError::MissingReceivingMap { ring })?
                    .map();
                let after = next
                    .rings
                    .get(ring)
                    .and_then(|material| material.receiving.as_ref())
                    .ok_or(HnnError::MissingReceivingMap { ring })?
                    .map();
                if (before.rows(), before.columns()) != (after.rows(), after.columns()) {
                    return Err(HnnError::Unadmitted {
                        reason: "the published finite receiving map preserves its producer shape",
                    });
                }
                let actual: Vec<Rat> = after
                    .entries()
                    .iter()
                    .zip(before.entries())
                    .map(|(new, old)| new - old)
                    .collect();
                if &actual != expected.entries() {
                    #[cfg(test)]
                    {
                        let actual_prior = deposited
                            .iter()
                            .find(|(at, ..)| *at == Locus::ReceivingMap(ring))
                            .and_then(|(_, _, (_, readings))| {
                                readings.iter().find_map(|reading| reading.prior.clone())
                            });
                        record_robust_contact_final_receiver_delta(
                            expected.entries(),
                            &actual,
                            actual_prior,
                        );
                    }
                    return Err(HnnError::Unadmitted {
                        reason: "the published receiving map equals its certified actual joint candidate",
                    });
                }
            }
        }
        let mut strokes: BTreeMap<Locus, BudgetedCarry> = BTreeMap::new();
        let mut charts: Vec<(Locus, ChartReading)> = Vec::new();
        next.carries = rest;
        for (locus, carries, (at, read)) in deposited {
            next.carries.extend(carries);
            strokes.insert(locus, at);
            charts.extend(read.into_iter().map(|reading| (locus, reading)));
        }
        next.carries.retain(|_, carry| !carry.0.is_empty());
        let vanished: Vec<(Locus, Family)> = certified
            .iter()
            .filter(|(_, reading)| reading.step.step.is_positive())
            .filter(|((locus, family), _)| {
                strokes
                    .get(locus)
                    .is_none_or(|at| !at.family_moved(*family))
            })
            .map(|(key, _)| *key)
            .collect();
        let mut vanished = vanished;
        // A channel every certified family of which vanished is frozen at its grain: its families
        // refine it. A channel on which any certified family moved learns at its grain, and its
        // vanished families carry as before.
        let frozen: Vec<(Locus, Family)> = vanished
            .iter()
            .filter(|(locus, _)| {
                certified.iter().all(|((at, family), reading)| {
                    at != locus
                        || !reading.step.step.is_positive()
                        || vanished.contains(&(*at, *family))
                })
            })
            .copied()
            .collect();
        // The grain refines where the realization carries it: the loaded witness (read here as its
        // reading, `DepositReading::loaded`) is issued only on the exact word, whose operands are exact
        // at any lattice. A charted (fixed-width) word keeps its declared grain; its frozen channels
        // stay carried and named in `vanished`.
        let refined = match (&mode, loaded.is_some()) {
            (DepositMode::Certified | DepositMode::Declared(_), true) => {
                next.refined_below_grain(&frozen, &self.storage_forms()?, held.as_deref(), retained, self.budget)?
            }
            _ => Vec::new(),
        };
        // A family whose carried move landed at its channel's refined grain moved.
        vanished.retain(|(locus, family)| {
            !refined.iter().any(|refinement| {
                refinement.locus == *locus
                    && refinement.landed.iter().any(|(carrier, ..)| family.carries(carrier))
            })
        });
        // A deposit that would make a boost's solve singular is refused, with its direction.
        for (contact, material) in next.contacts.iter().enumerate() {
            if let Some(boost) = &material.boost {
                boost.certify(contact, material)?;
            }
        }
        // The resonator's four gain families may share one comparison. Certify their complete
        // successor once, at every pump phase, before this cloned constitution can be published.
        for ring in resonators_to_certify {
            let material = &next.rings[ring];
            let resonator = material.resonator.as_ref().ok_or(HnnError::Lattice {
                locus: Locus::Resonator(ring),
            })?;
            let hop = material.resonator_step.as_ref().ok_or(HnnError::Lattice {
                locus: Locus::Resonator(ring),
            })?;
            resonator.certify(ring, hop)?;
        }
        next.commit += 1;
        // The clocks of the loci whose update was nonzero advance; the released residuals and the
        // stepped entries are read off the budgeted carries.
        let (mut released, mut stepped) = (Vec::new(), 0u64);
        for (locus, at) in &strokes {
            if at.moved() {
                next.clocks.insert(*locus, at.clock());
            }
            stepped += at.stepped();
            released.extend(
                at.released()
                    .into_iter()
                    .map(|(carrier, entry, residual)| (*locus, carrier, entry, residual)),
            );
        }
        next.finalize_receiving_releases(&strokes)?;
        let released_bits = released.iter().map(|(.., residual)| bits(residual)).sum();
        let backtracks: Vec<GainBacktrack> = strokes
            .values()
            .flat_map(|at| at.backtracks().iter().cloned())
            .collect();
        // The committed energy bound at the commit: the storage growth certified by inertia, or on
        // the state the commit holds where the loaded witness carries it (F9), or the deposit refused
        // (module header, "The committed energy bound, enforced at the commit").
        let (storage_growth, held_contacts) = certify_held_growth(
            &self.storage_forms()?,
            &next.storage_forms()?,
            self.contacts.len(),
            held.as_deref(),
        )?
        .ok_or(HnnError::UncertifiedStorage)?;
        next.storage_product = &self.storage_product * (Rat::one() + &storage_growth);
        // The budget reads the bits of the resident's retention (record B §8): the loci the
        // admitted family's collapse keeps, which are what the resident holds after it. The collapse
        // releases only loci outside it, so it changes no refusal.
        // A certified deposit's budget is answered by its caller ([`Constitution::within_budget`]);
        // a declared step's candidate is refused here.
        let bits = next.bits_within(retained);
        if bits > self.budget && !matches!(mode, DepositMode::Certified) {
            return Err(HnnError::ConstitutionBudget {
                bits,
                budget: self.budget,
                commit: self.commit,
                loci: self.grown(&next, retained),
            });
        }
        // [definition; agent-inferred, October 9] Proposed reach is not committed reach: each family
        // a declaration claims as this pass's first reach must have moved some entry of its
        // factor, read from the produced constitution against this one.
        let committed = match mode {
            DepositMode::Declared(declared) => {
                let mut families = BTreeMap::new();
                for (&(locus, family), step) in declared.families_with_steps() {
                    if step.reach.is_none() {
                        continue;
                    }
                    let (Locus::Channel(contact), Family::Factor(index)) = (locus, family) else {
                        return Err(HnnError::Realization {
                            what: "a first reach is claimed on a contact factor family",
                        });
                    };
                    let (before, after) = match index {
                        0 => (&self.contacts[contact].storage, &next.contacts[contact].storage),
                        1 => (
                            &self.contacts[contact].stiffness,
                            &next.contacts[contact].stiffness,
                        ),
                        _ => (
                            &self.contacts[contact].dissipation,
                            &next.contacts[contact].dissipation,
                        ),
                    };
                    // The successor's lattice: a refined channel's applied movement lies on its
                    // finer lattice.
                    let lattice = next.lattice(locus)?;
                    let mut moved = Vec::new();
                    for (entry, (old, new)) in
                        before.entries().iter().zip(after.entries()).enumerate()
                    {
                        let delta = new - old;
                        if delta.is_zero() {
                            continue;
                        }
                        let (quotient, remainder) = lattice.div_rem(&delta);
                        if !remainder.is_zero() {
                            return Err(HnnError::Realization {
                                what: "an applied contact factor movement lies on its lattice",
                            });
                        }
                        moved.push((entry, quotient));
                    }
                    if moved.is_empty() {
                        return Ok(DepositOutcome::Refused(DeclaredStepRefusal::Uncommitted {
                            locus,
                            family,
                        }));
                    }
                    families.insert((locus, family), moved);
                }
                Some(CommittedReach { families })
            }
            DepositMode::Certified | DepositMode::FirstReach => None,
        };
        let reading = DepositReading {
            storage_growth,
            storage_product: next.storage_product.clone(),
            unresolved_contact_material: next.carries.iter().filter(|((l,c),_)|
                retained.contains(l) && matches!(l, Locus::Channel(_))
                    && matches!(c, Carrier::Factor(_) | Carrier::FactorScale(_)))
                .flat_map(|((l,c),carry)| carry.0.iter().map(|(i,r)| (*l,*c,*i,r.clone()))).collect(),
            steps: certified
                .into_iter()
                .map(|((locus, _), reading)| (locus, reading))
                .collect(),
            joint,
            amplitude: next.amplitude()?,
            commit: next.commit,
            bits: next.exact_bits(),
            budget: self.budget,
            loci: deposit.loci(),
            released,
            released_bits,
            stepped,
            vanished,
            refined,
            held_certified: held_contacts.into_iter().map(Locus::Channel).collect(),
            charts,
            landmarks: deposit.landmarks().len() as u64,
            backtracks,
            lobe,
            lock,
            pumped,
            loaded,
            contact_candidate_scope: deposit.contact_candidate_scope().copied(),
            joint_contact_deltas: actual_factor_deltas
                .iter()
                .map(|((locus, family), delta)| (*locus, *family, delta.clone()))
                .collect(),
            joint_receiver_deltas: actual_receiver_deltas
                .iter()
                .map(|(locus, delta)| (*locus, delta.clone()))
                .collect(),
            prior_certificate: None,
            forgotten: Vec::new(),
            answer_change: Vec::new(),
        };
        Ok(DepositOutcome::Published(next, reading, committed))
    }

    /// [definition; agent-inferred, September 29] **The lobe law at a deposit** (module header,
    /// "Within a lobe", "At a node: the lock's half-turn"). Each stepping standing family's move is
    /// read on its carried lattice successor, exactly as pass 2 carries it; the contrasts `Δ = M q`
    /// of every ring are read before and after. When the lock chart's certified steps keep every
    /// slice in its lobe (no class changes, no slice carried onto its node from off it), nothing
    /// changes. Otherwise the crossings are offered to the lock: the standings the chart's steps
    /// reach are the lock's proposal, and the families whose moves reach a crossed slice are halved
    /// together (the joint ray scaled), until no slice leaves its lobe; a family whose step falls
    /// below half its fine lattice's unit on its widest entry moves nothing there and is dropped
    /// (its statistic moved in pass 1, its entries do not). The halving ends: a dropped family moves
    /// no coordinate, so a crossing that remains is read by a family still stepping.
    ///
    /// [definition; agent-inferred, October 4; record B §8] The lobes read are the slices of the
    /// rings the word's diamond holds ([`Reach::reads_ring`]): the lobe holds a move so that no element
    /// the word reads changes its class, and an element outside the diamond is read by no admitted
    /// reading. Every term of such a slice's contrast is a standing the collapse retains (a standing
    /// is retained beside every retained element), so the hold, like the joint step, is a function
    /// of retained material.
    fn lobe(
        &self,
        reach: Option<&Reach>,
        retained: &BTreeSet<Locus>,
        stepping: &[(usize, &[Rat], Rat)],
        certified: &mut BTreeMap<(Locus, Family), StepReading>,
    ) -> Result<(Option<LobeReading>, Option<LockProposal>), HnnError> {
        struct Trial {
            standing: Vec<Rat>,
            carry: Carry,
            clock: u64,
            released: Vec<(Carrier, usize, Rat)>,
        }
        // The families that step, with their gradient, metric, chart step and fine half-unit.
        let mut families: Vec<(usize, &[Rat], Rat, CertifiedStep, Rat)> = Vec::new();
        for (g, gradient, scale) in stepping {
            let Some(reading) = certified.get(&(Locus::Standing(*g), Family::Standing)) else {
                continue;
            };
            let locus = Locus::Standing(*g);
            let precision = gamma_length(self.clock(locus) + 1);
            let exponent = self.lattice(locus)?.exponent() + precision + 1;
            let half_fine = Rat::new(BigInt::one(), BigInt::one() << exponent as usize);
            families.push((*g, gradient, scale.clone(), reading.step.clone(), half_fine));
        }
        if families.is_empty() {
            return Ok((None, None));
        }
        let reach = reach.ok_or(HnnError::MissingReach)?;
        let crossings = |before: &[Vec<Rat>], after: &[Vec<Rat>]| -> Vec<(usize, usize)> {
            crossings(before, after)
                .into_iter()
                .filter(|&(r, _)| reach.reads_ring(r))
                .collect()
        };
        let trial =
            |g: usize, gradient: &[Rat], scale: &Rat, step: &Rat| -> Result<Trial, HnnError> {
                let locus = Locus::Standing(g);
                let mut carry = self
                    .carries
                    .get(&(locus, Carrier::Standing))
                    .cloned()
                    .unwrap_or_default();
                let mut at = BudgetedCarry::new(self.lattice(locus)?, self.clock(locus) + 1);
                let mut standing = self.rings[g].standing.clone();
                let rate = step / scale;
                for (i, (x, dx)) in standing.iter_mut().zip(gradient).enumerate() {
                    carry.deposit(&mut at, Carrier::Standing, i, x, &rate_times(&rate, dx));
                }
                Ok(Trial {
                    standing,
                    carry,
                    clock: at.clock(),
                    released: at.released(),
                })
            };
        let before_standings: Vec<&[Rat]> = self
            .rings
            .iter()
            .map(|material| material.standing.as_slice())
            .collect();
        let before = self.lock.contrast(&before_standings);
        // The successor's contrasts at the families' steps (`None`: the family does not step).
        let successor =
            |steps: &[Option<Rat>]| -> Result<(Vec<Option<Trial>>, Vec<Vec<Rat>>), HnnError> {
                let trials: Vec<Option<Trial>> = families
                    .iter()
                    .zip(steps)
                    .map(|((g, gradient, scale, ..), step)| {
                        step.as_ref()
                            .map(|step| trial(*g, gradient, scale, step))
                            .transpose()
                    })
                    .collect::<Result<_, HnnError>>()?;
                let mut standings = before_standings.clone();
                for ((g, ..), moved) in families.iter().zip(&trials) {
                    if let Some(moved) = moved {
                        standings[*g] = moved.standing.as_slice();
                    }
                }
                let after = self.lock.contrast(&standings);
                Ok((trials, after))
            };
        let chart_steps: Vec<Option<Rat>> = families
            .iter()
            .map(|(.., step, _)| Some(step.step.clone()))
            .collect();
        let (proposed, proposed_after) = successor(&chart_steps)?;
        let offered = crossings(&before, &proposed_after);
        if offered.is_empty() {
            return Ok((None, None));
        }
        let mut steps = chart_steps;
        let mut halvings = vec![0i64; families.len()];
        let held_after = loop {
            let (trials, after) = successor(&steps)?;
            let crossed = crossings(&before, &after);
            if crossed.is_empty() {
                break after;
            }
            let mut halved = false;
            for (index, (g, gradient, scale, _, half_fine)) in families.iter().enumerate() {
                let (Some(step), Some(moved)) = (&steps[index], &trials[index]) else {
                    continue;
                };
                let coordinates: BTreeSet<usize> = moved
                    .standing
                    .iter()
                    .zip(before_standings[*g])
                    .enumerate()
                    .filter(|(_, (x, y))| x != y)
                    .map(|(j, _)| j)
                    .collect();
                if !crossed
                    .iter()
                    .any(|&(r, rho)| self.lock.reads(r, rho, *g, &coordinates))
                {
                    continue;
                }
                halvings[index] += 1;
                halved = true;
                // The halving law both deposits share (`holon::deposition::halved_while_landing`).
                steps[index] = halved_while_landing(step, &(widest(gradient) / scale), half_fine);
            }
            if !halved {
                return Err(HnnError::Carrier {
                    what: "a standing's crossing that no stepping family's move reads",
                });
            }
        };
        // The lock's proposal: the chart's standings where the lobe held a family, and the classes
        // they turn against the held successor.
        let proposal_crossings: Vec<(usize, usize)> = held_after
            .iter()
            .zip(&proposed_after)
            .enumerate()
            .filter(|&(r, _)| reach.reads_ring(r))
            .flat_map(|(r, (held, proposed))| {
                held.iter()
                    .zip(proposed)
                    .enumerate()
                    .filter(|(_, (x, y))| x.is_negative() != y.is_negative())
                    .map(move |(rho, _)| (r, rho))
            })
            .collect();
        let mut standings = Vec::new();
        let mut lobe_held = Vec::new();
        for (index, ((g, ..), proposed)) in families.iter().zip(proposed).enumerate() {
            if halvings[index] == 0 {
                continue;
            }
            let key = (Locus::Standing(*g), Family::Standing);
            match &steps[index] {
                Some(_) => {
                    let reading = certified.get_mut(&key).expect("a stepping standing family");
                    for _ in 0..halvings[index] {
                        reading.step = reading.step.halved();
                    }
                    lobe_held.push((*g, Some(reading.step.exponent)));
                }
                None => {
                    certified.remove(&key);
                    lobe_held.push((*g, None));
                }
            }
            if let Some(proposed) = proposed {
                standings.push(ProposedStanding {
                    ring: *g,
                    standing: proposed.standing,
                    carry: proposed.carry,
                    clock: proposed.clock,
                    released: proposed.released,
                });
            }
        }
        let lock = (!proposal_crossings.is_empty()).then(|| LockProposal {
            commit: self.commit + 1,
            standings,
            crossings: proposal_crossings,
            retained: retained.clone(),
        });
        Ok((
            Some(LobeReading {
                offered,
                held: lobe_held,
            }),
            lock,
        ))
    }

    /// [definition; agent-inferred, September 29] **The lock's half-turn** (module header, "At a
    /// node: the lock's half-turn"): the successor with the lock's proposal taken, its standings
    /// moved to the chart's certified step so every proposed slice's sheet turns by `e^{iπ}`, as a
    /// commit of its own. The caller takes it only where the lock's exact comparison of the
    /// comparison's code at both sheets says the turned sheets are strictly better
    /// ([`crate::holon::deposition::strictly_better`]); the constitution certifies only that the
    /// proposal was made at this commit, on retained standings, within the budget. Refused with
    /// [`HnnError::StaleDeposit`] at another commit, [`HnnError::ReleasedLocus`] on a released
    /// standing and [`HnnError::ConstitutionBudget`] past `B_Θ`.
    pub fn locked(&self, proposal: &LockProposal) -> Result<(Self, LockReading), HnnError> {
        if proposal.commit != self.commit {
            return Err(HnnError::StaleDeposit {
                staged: proposal.commit,
                published: self.commit,
            });
        }
        let mut next = self.clone();
        let mut released = Vec::new();
        for proposed in &proposal.standings {
            let locus = Locus::Standing(proposed.ring);
            if self.released.contains(&locus) {
                return Err(HnnError::ReleasedLocus { locus });
            }
            next.rings[proposed.ring].standing = proposed.standing.clone();
            if proposed.carry.0.is_empty() {
                next.carries.remove(&(locus, Carrier::Standing));
            } else {
                next.carries
                    .insert((locus, Carrier::Standing), proposed.carry.clone());
            }
            next.clocks.insert(locus, proposed.clock);
            released.extend(
                proposed
                    .released
                    .iter()
                    .map(|(carrier, entry, residual)| (locus, *carrier, *entry, residual.clone())),
            );
        }
        next.commit += 1;
        let bits = next.bits_within(&proposal.retained);
        if bits > self.budget {
            return Err(HnnError::ConstitutionBudget {
                bits,
                budget: self.budget,
                commit: self.commit,
                loci: proposal
                    .standings
                    .iter()
                    .map(|proposed| Locus::Standing(proposed.ring))
                    .collect(),
            });
        }
        Ok((
            next,
            LockReading {
                crossings: proposal.crossings.clone(),
                commit: self.commit + 1,
                bits,
                released,
            },
        ))
    }

    /// **The field's fixed nodes** (module header, "The founding"): the slices `(r, ρ)` of the lock
    /// chart's singular components, founded on their node, where a combination of the contrasts is
    /// fixed by the chart's kernel whatever the standings.
    #[cfg(test)]
    pub(crate) fn fixed_nodes(&self) -> &[(usize, usize)] {
        &self.fixed
    }

    /// **The standing contrasts** `Δ_r = (M q)_r` of every ring, read through the lock chart.
    #[cfg(test)]
    pub(crate) fn standing_contrasts(&self) -> Vec<Vec<Rat>> {
        let standings: Vec<&[Rat]> = self
            .rings
            .iter()
            .map(|material| material.standing.as_slice())
            .collect();
        self.lock.contrast(&standings)
    }

    /// **One locus's steps prepared** (pass 1 of [`Constitution::deposited`]): the locus's budgeted
    /// carry opened at the clock the deposit would advance it to; its normal law's Gram carried, chart
    /// refined and unit step formed ([`NormalLaw::prepare`]); and each factor family's statistic
    /// carried and unit step read ([`factor_prepared`]). A locus with neither opens nothing here.
    fn prepare_at(
        &self,
        locus: Locus,
        steps: &[(usize, LocusStep<'_>)],
        material: Option<&mut LocusMaterial<'_>>,
        carries: &mut Carries,
    ) -> Result<Prepared, (usize, HnnError)> {
        self.prepare_at_realized(locus, steps, material, carries,
            &mut response::realization::HostLocalResponseArithmetic)
    }

    fn prepare_at_realized(&self, locus: Locus, steps: &[(usize, LocusStep<'_>)],
        mut material: Option<&mut LocusMaterial<'_>>, carries: &mut Carries,
        arithmetic: &mut dyn response::realization::LocalResponseArithmetic)
        -> Result<Prepared, (usize, HnnError)> {
        let mut prepared = Prepared {
            stroke: None,
            linear: None,
            factors: Vec::new(),
            terms: None,
        };
        for (index, step) in steps {
            let refused = |refusal: HnnError| (*index, refusal);
            match step {
                LocusStep::Linear(step) => {
                    if self.released.contains(&locus) {
                        return Err(refused(HnnError::ReleasedLocus { locus }));
                    }
                    let law = material
                        .as_deref_mut()
                        .and_then(|material| material.law(step.locus))
                        .ok_or(HnnError::MissingSourcePort {
                            ring: match step.locus {
                                LinearLocus::SourcePort(g)
                                | LinearLocus::Contrast(g)
                                | LinearLocus::Receiving(g) => g,
                            },
                        })
                        .map_err(refused)?;
                    let at = self.stroke(locus, &mut prepared.stroke).map_err(refused)?;
                    let rule = self.chart_rule(locus).map_err(refused)?;
                    // The receiving map's step in its class Fisher metric (the contact loop record
                    // §19): the normal law's own step (its `1/n` feature metric unchanged) with its
                    // covectors' magnitudes taken through the inverse of the readings' mean class
                    // Fisher, and certified in the readings' own Fisher form, at most the unit step.
                    let metric_cost = migration_profile::Span::begin("prepare.receiving_metric", Some(*index));
                    migration_profile::Span::rats("prepare.issued", "g", step.samples.iter().flat_map(|s| &s.covector));
                    migration_profile::Span::rats("prepare.issued", "f", step.samples.iter().flat_map(|s| &s.feature));
                    migration_profile::Span::rats("prepare.issued", "masses", step.samples.iter().filter_map(|s| s.masses.as_ref()).flatten());
                    let metric = match step.locus {
                        LinearLocus::Receiving(_) => receiving_metric_samples(&step.samples),
                        _ => None,
                    };
                    drop(metric_cost);
                    let terms_cost = migration_profile::Span::begin("prepare.prequential", Some(*index));
                    // A located prior's terms read through the map before this window's deposit
                    // (the prior carry's design §2): no reading meets its own window's deposit.
                    if law.located.is_some() {
                        prepared.terms = Some(prequential_terms(&step.samples, law.map()));
                    }
                    drop(terms_cost);
                    let samples = metric.as_deref().unwrap_or(&step.samples[..]);
                    let mut step_prepared = law.prepare_realized(samples, &rule, at, arithmetic).map_err(refused)?;
                    let face_cost = migration_profile::Span::begin("prepare.fisher_odometer", Some(*index));
                    let receiving = match (step.locus, step_prepared.as_ref()) {
                        (LinearLocus::Receiving(_), Some(prepared_step)) =>
                            receiving_arithmetic(&step.samples, &prepared_step.unit),
                        _ => None,
                    };
                    if let (Some(_), Some(prepared_step), Some(read)) =
                        (&metric, step_prepared.as_mut(), receiving.as_ref()) {
                            prepared_step.moves = read.moves.clone();
                            // The certified decrease pairs the original comparison's covector with
                            // the move: the metric shapes the direction, never the law it descends
                            // (Astra's review, October 2).
                            prepared_step.original_alignment = read.alignment.clone();
                            prepared_step.alignment = read.alignment.clone();
                            // At most the unit step: `η · max(osc, 1) ≤ 1`.
                            prepared_step.covector = read.oscillation.clone().max(Rat::one());
                    }
                    // The receiving step's alignment certified against the smooth face it descends
                    // ([`odometer_alignment_defect`], October 8): the odometer's misreading is taken
                    // off it, and an alignment it leaves at or below zero, or a face whose masses
                    // are unread, refuses the map's step (the Gram and chart still move). A negative
                    // alignment is left for the certificate to refuse, as before.
                    if let (LinearLocus::Receiving(_), Some(prepared_step)) =
                        (step.locus, step_prepared.as_mut())
                    {
                        if !prepared_step.alignment.is_negative() {
                            let defect = receiving.as_ref().and_then(|read| read.odometer.clone());
                            prepared_step.odometer_defect = defect.clone();
                            prepared_step.alignment = match defect {
                                Some(defect) if prepared_step.alignment > defect => {
                                    &prepared_step.alignment - &defect
                                }
                                _ => Rat::zero(),
                            };
                        }
                    }
                    drop(face_cost);
                    prepared.linear = Some((*index, step.locus, step_prepared));
                }
                LocusStep::Factor(step) => {
                    if self.released.contains(&locus) {
                        return Err(refused(HnnError::ReleasedLocus { locus }));
                    }
                    let at = self.stroke(locus, &mut prepared.stroke).map_err(refused)?;
                    let material = material
                        .as_deref_mut()
                        .ok_or(HnnError::Lattice { locus })
                        .map_err(refused)?;
                    let factor =
                        factor_prepared(material, carries, step, at, &self.hop).map_err(refused)?;
                    prepared.factors.push(FactorPrepared {
                        index: *index,
                        ..factor
                    });
                }
                LocusStep::Landmark(_) | LocusStep::Receiving(_) => {}
            }
        }
        Ok(prepared)
    }

    /// The locus's budgeted carry for this deposit, opened at the clock the deposit would advance it
    /// to when no step has opened it yet.
    fn stroke<'s>(
        &self,
        locus: Locus,
        stroke: &'s mut Option<BudgetedCarry>,
    ) -> Result<&'s mut BudgetedCarry, HnnError> {
        if stroke.is_none() {
            *stroke = Some(BudgetedCarry::new(
                self.lattice(locus)?,
                self.clock(locus) + 1,
            ));
        }
        Ok(stroke.as_mut().expect("opened above"))
    }

    /// **One locus's steps of a deposit** (pass 2 of [`Constitution::deposited`]), in the deposit's
    /// order, on the locus's material and carried remainders alone, with the locus's budgeted carry
    /// (opened by its preparation, or here at the clock the deposit would advance it to): its linear
    /// step taken at the caller's exact numeric step with its normal law's chart reading, and each
    /// factor family moved along its prepared unit step, `Δx = η G_x / h_x′`. A zero step still
    /// consumes the Gram, chart and statistics prepared in pass 1. This numerical writer issues
    /// no step or joint certificate; its caller owns that admission and its reading. A refusal
    /// returns with the place of the step that met it in the deposit's order.
    fn deposit_at(
        &self,
        locus: Locus,
        steps: &[(usize, LocusStep<'_>)],
        mut material: Option<&mut LocusMaterial<'_>>,
        carries: &mut Carries,
        prepared: Prepared,
        step_of: impl Fn(Family) -> Rat,
        prior: PriorStep,
        precision: Option<&coarsening::FullPrecisionEndpoint>,
    ) -> Result<(BudgetedCarry, Vec<ChartReading>), (usize, HnnError)> {
        let Prepared {
            mut stroke,
            mut linear,
            factors,
            terms,
        } = prepared;
        let mut charts = Vec::new();
        for (index, step) in steps {
            let refused = |refusal: HnnError| (*index, refusal);
            if self.released.contains(&locus) {
                return Err(refused(HnnError::ReleasedLocus { locus }));
            }
            match step {
                LocusStep::Linear(step) => {
                    let law = material
                        .as_deref_mut()
                        .and_then(|material| material.law(step.locus))
                        .ok_or(HnnError::MissingSourcePort {
                            ring: match step.locus {
                                LinearLocus::SourcePort(g)
                                | LinearLocus::Contrast(g)
                                | LinearLocus::Receiving(g) => g,
                            },
                        })
                        .map_err(refused)?;
                    let at = self.stroke(locus, &mut stroke).map_err(refused)?;
                    // The step prepared in pass 1 (none when nothing reached the locus), at its
                    // certified step (zero when its alignment was zero: the Gram and chart move,
                    // the map does not).
                    if let Some((_, _, Some(prepared))) = linear.take() {
                        if let Some(precision) = precision {
                            precision.native_successor_work(&prepared, step.locus, step.samples.len(), &terms, prior)
                                .map_err(refused)?;
                        }
                        let (mut next, reading) = prepared
                            .native_successor(
                                &step_of(Family::Map),
                                at,
                                step.locus,
                                &step.samples,
                                &terms,
                                prior,
                            )
                            .map_err(refused)?;
                        if let Some(precision) = precision {
                            precision.native_chart_reading(&reading).map_err(refused)?;
                            precision.reexpress(&mut next, step.locus, &step_of(Family::Map), true)
                                .map_err(refused)?;
                        }
                        *law = next;
                        charts.push(reading);
                    }
                }
                LocusStep::Factor(step) => {
                    let at = self.stroke(locus, &mut stroke).map_err(refused)?;
                    let material = material
                        .as_deref_mut()
                        .ok_or(HnnError::Lattice { locus })
                        .map_err(refused)?;
                    let prepared = factors
                        .iter()
                        .find(|prepared| prepared.index == *index)
                        .ok_or(HnnError::Lattice { locus })
                        .map_err(refused)?;
                    let rate = step_of(prepared.family) / &prepared.scale;
                    factor_step(material, carries, step, &rate, at).map_err(refused)?;
                }
                LocusStep::Landmark(step) => {
                    // The tree carries no lattice remainder, so the stroke is opened for the locus's
                    // reading and nothing moves its clock.
                    self.stroke(locus, &mut stroke).map_err(refused)?;
                    let tree = material
                        .as_deref_mut()
                        .and_then(LocusMaterial::tree)
                        .ok_or(HnnError::MissingReceivingMap { ring: step.ring })
                        .map_err(refused)?;
                    tree.deposit(&step.address, step.class)
                        .map_err(|refusal| refused(refusal.into()))?;
                }
                LocusStep::Receiving(step) => {
                    // The population carries its likelihoods' bounds, so it moves no lattice clock.
                    self.stroke(locus, &mut stroke).map_err(refused)?;
                    let population = material
                        .as_deref_mut()
                        .and_then(LocusMaterial::population)
                        .ok_or(HnnError::MissingReceivingMap { ring: step.ring })
                        .map_err(refused)?;
                    population
                        .receive(&step.faces())
                        .map_err(crate::hnn::receiving::population_refusal)
                        .map_err(refused)?;
                }
            }
        }
        stroke
            .map(|at| (at, charts))
            .ok_or(HnnError::Lattice { locus })
            .map_err(|refusal| (0, refusal))
    }

    /// **Release loci** (the collapse's only mutator, `hnn::retention`): each released locus's
    /// learned material becomes the zero map (an element's contrast law and a source port's normal
    /// law return to their prior), and its carried remainders and clock leave with it; it counts no
    /// bits and no reading reads it. The scale statistics stay where they are (the standing's,
    /// the passive map's, the slices', the pair ports' and a channel's three), except a released
    /// resonator's, which return to zero as the resonator leaves (Lean `HNN/LocusStatistics`: the
    /// released state is any `rel`).
    pub(crate) fn release(&mut self, loci: &BTreeSet<Locus>) -> Result<(), HnnError> {
        for locus in loci {
            match *locus {
                Locus::Element(g) => {
                    let material = &mut self.rings[g];
                    let n = material.standing.len();
                    material.passive = ExactRatMatrix::zero(n, material.passive.columns())?;
                    material.contrast = NormalLaw::with_prior(ExactRatMatrix::zero(n, n)?);
                    material.slices = vec![(vec![Rat::zero(); n], vec![Rat::zero(); n]); n];
                }
                Locus::Standing(g) => {
                    let material = &mut self.rings[g];
                    material.standing = vec![Rat::zero(); material.standing.len()];
                }
                Locus::Resonator(g) => {
                    let material = &mut self.rings[g];
                    material.resonator = None;
                    material.resonator_scales.fill(Rat::zero());
                    material.resonator_step = None;
                }
                Locus::SourcePort(g) => {
                    let material = &mut self.rings[g];
                    if let Some(source) = &material.source {
                        let (m, n) = (source.map.rows(), source.map.columns());
                        material.source = Some(NormalLaw::with_prior(ExactRatMatrix::zero(m, n)?));
                    }
                    for (_, pair) in &mut material.pairs {
                        let zero = |family: &[Vec<Rat>]| -> Vec<Vec<Rat>> {
                            family.iter().map(|x| vec![Rat::zero(); x.len()]).collect()
                        };
                        *pair = PairPort::new(
                            zero(pair.outputs()),
                            zero(pair.current_reads()),
                            zero(pair.earlier_reads()),
                        )?;
                    }
                }
                Locus::Channel(a) => {
                    let material = &mut self.contacts[a];
                    let k = material.storage.rows();
                    material.storage = ExactRatMatrix::zero(k, material.storage.columns())?;
                    material.stiffness = ExactRatMatrix::zero(k, material.stiffness.columns())?;
                    material.dissipation = ExactRatMatrix::zero(k, material.dissipation.columns())?;
                }
                // The receiving map is never released; junctions and conductances are declared.
                Locus::ReceivingMap(_) | Locus::Junction(_) | Locus::Conductance(_) => {}
            }
            self.released.insert(*locus);
        }
        // A released locus leaves whole, with its carried remainders and its clock (Lean
        // `carriedRel`); the retained loci keep theirs.
        let kept = |locus: &Locus| !loci.contains(locus) || matches!(locus, Locus::ReceivingMap(_));
        self.carries.retain(|(locus, _), _| kept(locus));
        self.clocks.retain(|locus, _| kept(locus));
        Ok(())
    }
}

/// **The receiving map's samples in its class metric** (the contact loop record §19): each
/// covector's magnitude parts (its even entries) scaled by [`receiving_class_metric`], its phase
/// parts kept; `None` where the metric is. The host's step reads them, and so does the card's
/// mirror of the normal law (`holonics-cuda`, `hnn::lattice::normal_deposit_on_card`).
pub fn receiving_metric_samples(samples: &[Sample]) -> Option<Vec<Sample>> {
    let scale = receiving_class_metric(samples)?;
    Some(
        samples
            .iter()
            .map(|sample| Sample {
                weight: sample.weight.clone(),
                feature: sample.feature.clone(),
                covector: sample
                    .covector
                    .iter()
                    .enumerate()
                    .map(|(i, c)| if i % 2 == 0 { c * &scale } else { c.clone() })
                    .collect(),
                masses: sample.masses.clone(),
            })
            .collect(),
    )
}

/// [definition; agent-inferred, October 2; the contact loop record §19] **The receiving readings'
/// class metric**: the inverse of their mean class Fisher eigenvalue on the zero-sum classes,
/// `λ̄ = mean_t (1 − Σ_c p̃_(t,c)²)/(|A| − 1)` (the trace of `diag p̃ − p̃ p̃ᵀ` over its rank), held at
/// the power of two at or below `1/λ̄`: about `|A|` at a uniform reading, so the step's magnitude
/// part is the normal law's own scaled into the receiver's own curvature. `None` when a covector is
/// not a face's `q − p̃`, or the readings carry no curvature.
/// The mean over the readings that reached the receiving map at this deposit stands for the
/// accumulated class Fisher. Its certified counterpart is the
/// factored certificate (`Holonics.HNN.Ratio.Certificate.factored_accumulated_code_le`), which reads
/// each reading's largest face mass `μ_i` in place of the mean eigenvalue: the accumulated bound's
/// curvature is `P₀ ⊗ Σ μ_i x_i x_iᵀ`, and its step solves `cen D · G = M − cen W · G − b/(ln 2·2^ω)`.
/// The stored-statistics owner of that law is unbuilt.
pub fn receiving_class_metric(samples: &[Sample]) -> Option<Rat> {
    let (mut trace, mut count, mut classes) = (Rat::zero(), 0u64, 0usize);
    for sample in samples.iter().filter(|s| !s.weight.is_zero()) {
        let masses = face_masses(sample)?;
        classes = masses.len();
        trace += Rat::one() - masses.iter().map(|p| p * p).sum::<Rat>();
        count += 1;
    }
    if count == 0 || classes < 2 || !trace.is_positive() {
        return None;
    }
    let mean = trace / Rat::from_integer(BigInt::from(count * (classes as u64 - 1)));
    let exponent = crate::ratio::disk::floor_log2(&mean.recip());
    Some(if exponent >= 0 {
        Rat::from_integer(BigInt::from(1) << exponent as usize)
    } else {
        Rat::new(BigInt::from(1), BigInt::from(1) << (-exponent) as usize)
    })
}

/// [definition; agent-inferred, October 2; the
/// [contact loop record](../../../../research/records/2026-10-02_THE_CONTACT_LOOP_THE_RETURN_REACHES_EVERY_CONTACT_AND_ITS_CHANGE_IS_RELEASED_BEFORE_THE_LATER_CUT.md)
/// §18] **The receiving map's step in its own Fisher form.** A receiving read's code in bits is
/// `f(v) = −v_t + log₂ Σ_c 2^(v_c)`, whose Hessian in the exponents is `ln 2 (diag p − p pᵀ)`, so
/// `δᵀ ∇²f δ = ln 2 · Var_p(δ)`. A logit change `Δ` multiplies every class's mass by at most
/// `2^(osc Δ)`, `osc Δ = max Δ − min Δ`, so along the whole ray `[0, η]` with `η · osc ≤ 1` the
/// second derivative is at most `2 ln 2 · Var_p(Δ)` (the bound `f(v + Δ) ≤ f + gᵀΔ +
/// (e^(osc)/2) Var_p(Δ)` in nats, carried to bits). The covector's masses are the odometer chart
/// `p̃` (`p̃ − q`, the HNN adjoint's), and at the grain representative
/// `p_c/p̃_c ≤ 2/(e ln 2) < 17/16` (`2^x/(1 + x)` lies in `[e ln 2/2, 1]` on `[0, 1]`; off the
/// grain the factor is `2^(1/L)·2/(e ln 2) < 8/7` at `L = 16`, and the constant below would be
/// `8/5`), so
/// `Var_p(Δ) ≤ E_p[(Δ − E_p̃ Δ)²] ≤ (17/16) Var_p̃(Δ)`. The phase part's curvature is at most `¼`
/// (module header, "The certified step"). With `ln 2 ≤ 7/10`, each read's curvature
/// along the unit step `Δ_t = D f_t` is at most `(119/80) Var_p̃(Δ_t^Re) + ¼ |Δ_t^Im|²`. The
/// certificate's `C = s κ² b` with `s = ½`, `κ² = 1` then takes `b = 2 Σ_t (…)`, and its covector
/// scale is the largest magnitude oscillation `max_t osc(Δ_t^Re)` (`ηc ≤ 1` is `η · osc ≤ 1`).
/// Its alignment is the original comparison's, `a = Σ_t w ⟨g_t, Δ_t⟩` with `g_t` the read's own
/// `q − p̃`: the class metric shapes `D`, and the decrease it certifies is the original code's
/// (Astra's review, October 2: pairing the scaled covector overstated it by the metric's factor).
/// `None`, leaving the worst-case readings, when a covector is not a face's `q − p̃`. Lean
/// `HNN/Ratio/Certificate.{codeLength_add_le_fisher, face_mass_le_odometer_on_grain,
/// codeLength_add_le_odometer}` (the magnitude part, at half this second-derivative bound).

/// Exact shared reading of the existing prepared integer direction. For masses P/p and
/// the image d/z, mean=A/(pz), second=B/(pz²), so Var=(pB-A²)/(p²z²).
/// The odometer spread uses min_s sum_c P_c |d_c-d_s|/(pz). No approximation or
/// changed certificate is introduced, and the same image serves both readings.
struct ReceivingArithmetic {
    moves: Rat,
    oscillation: Rat,
    alignment: Rat,
    odometer: Option<Rat>,
}

fn receiving_arithmetic(samples: &[Sample], unit: &IntegralMatrix) -> Option<ReceivingArithmetic> {
    let (mut curvature, mut oscillation, mut alignment) = (Rat::zero(), Rat::zero(), Rat::zero());
    let mut defect = Some(Rat::zero());
    for sample in samples.iter().filter(|s| !s.weight.is_zero()) {
        let masses = face_masses(sample)?;
        let (p, pd) = integral(&masses);
        let (delta, zd) = unit.apply(&integral(&sample.feature));
        let real: Vec<&BigInt> = delta.iter().step_by(2).collect();
        let mean: BigInt = p.iter().zip(&real).map(|(p,d)| p * *d).sum();
        let second: BigInt = p.iter().zip(&real).map(|(p,d)| p * *d * *d).sum();
        let variance = &pd * second - &mean * &mean;
        let phase: BigInt = delta.iter().skip(1).step_by(2).map(|d| d*d).sum();
        let pd2 = &pd * &pd;
        let numerator = BigInt::from(119) * variance + BigInt::from(20) * &pd2 * phase;
        let part = crate::ratio::canonical_ratio(sample.weight.numer().abs() * numerator,
            sample.weight.denom() * BigInt::from(80) * &pd2 * &zd * &zd);
        curvature = crate::ratio::add_canonical(&curvature, &part);
        let (g, gd) = integral(&sample.covector);
        let part = crate::ratio::canonical_ratio(sample.weight.numer() * integer_dot(&g, &delta),
            sample.weight.denom() * gd * &zd);
        alignment = crate::ratio::add_canonical(&alignment, &part);
        if let (Some(high), Some(low)) = (real.iter().max(), real.iter().min()) {
            oscillation = oscillation.max(crate::ratio::canonical_ratio(*high - *low, zd.clone()));
        }
        let spread = real.iter().map(|s| p.iter().zip(&real)
            .map(|(p,d)| p * (*d - *s).abs()).sum::<BigInt>()).min();
        defect = match (defect, spread) {
            (Some(total), Some(spread)) => {
                let part = crate::ratio::canonical_ratio(sample.weight.numer().abs() * spread,
                    sample.weight.denom() * pd * &zd);
                Some(crate::ratio::add_canonical(&total, &part))
            }
            _ => None,
        };
    }
    Some(ReceivingArithmetic { moves: integer(2) * curvature, oscillation, alignment,
        odometer: defect.map(|d| d / integer(16)) })
}

fn receiving_arithmetic_rows(samples: &[Sample], unit: &[Vec<Rat>]) -> Option<ReceivingArithmetic> {
    if let Some(sample) = samples.iter().find(|s| !s.weight.is_zero()) {
        let unit = IntegralMatrix::from_exact_rows(unit, sample.feature.len()).ok()?;
        receiving_arithmetic(samples, &unit)
    } else {
        Some(ReceivingArithmetic { moves: Rat::zero(), oscillation: Rat::zero(),
            alignment: Rat::zero(), odometer: Some(Rat::zero()) })
    }
}

fn receiving_fisher_face(samples: &[Sample], unit: &[Vec<Rat>]) -> Option<(Rat, Rat, Rat)> {
    let read = receiving_arithmetic_rows(samples, unit)?;
    Some((read.moves, read.oscillation, read.alignment))
}

/// The receiving Fisher face's three readings for a test: its curvature, oscillation and the
/// original comparison's alignment `Σ_t w ⟨g_t, D f_t⟩`.
#[cfg(test)]
pub(crate) fn receiving_fisher_face_probe(
    samples: &[Sample],
    unit: &[Vec<Rat>],
) -> Option<(Rat, Rat, Rat)> {
    receiving_fisher_face(samples, unit)
}

/// [proved-derived; agent-inferred, October 8] **What the odometer misreads of a receiving step's
/// alignment.** The certified decrease is of the smooth score at the grain representative, whose
/// linear term pairs the smooth face's `p − q` with the move (Lean
/// `HNN/Ratio/Certificate.codeLength_add_le_odometer`), while the deposited alignment
/// `a = Σ_t w ⟨g_t, Δ_t⟩` pairs the odometer covector `g_t = q − p̃` (`Δ_t = D f_t`). The target
/// cancels in the difference, `(p − q) − (p̃ − q) = p − p̃`, so the gap holds for a one-hot and a soft
/// target alike. At the representative each odometer weight over its face weight lies in
/// `[1, 2/(e ln 2)]` (the chord above `2^y` on the cell and `HNN/Ratio/Resolution.two_rpow_ge_chord`
/// below it), so the normalized masses lie within `K = 2/(e ln 2) < 17/16` of each other both ways,
/// and `Resolution.odometer_mismatch_le` reads every class `s`:
///
/// ```text
/// |⟨p − p̃, Δ⟩| ≤ (K − 1) Σ_c p̃_c |Δ_c − Δ_s| ,     the phase rows exact (their comparison is quadratic)
/// a_cert = a − (1/16) Σ_t |w_t| min_s Σ_c p̃_(t,c) |Δ_(t,c) − Δ_(t,s)|
/// ```
///
/// This returns that subtracted defect over the magnitude rows of the reached faces, `None` when a
/// reached sample's face masses are unread ([`face_masses`]): its gap cannot be bounded, so the
/// map's step is refused rather than advertised as a descent. The composition of the two Lean
/// statements for a soft target is owed (#62).
fn odometer_alignment_defect(samples: &[Sample], unit: &[Vec<Rat>]) -> Option<Rat> {
    receiving_arithmetic_rows(samples, unit)?.odometer
}

/// The receiving step's odometer defect for a test ([`odometer_alignment_defect`]).
#[cfg(test)]
pub(crate) fn odometer_alignment_defect_probe(samples: &[Sample], unit: &[Vec<Rat>]) -> Option<Rat> {
    odometer_alignment_defect(samples, unit)
}

/// One locus's deposited carried remainders, budgeted carry and chart readings, or the refusal its
/// steps met with the place of the refusing step in the deposit's order.
type LocusDeposit = Result<(Locus, Carries, (BudgetedCarry, Vec<ChartReading>)), (usize, HnnError)>;

/// A deposit's certified steps by family, the joint certificate they hold together (`None` when
/// no family stepped), and the pumped medium's reach they read (`None` when every resonator is
/// certified passive).
type CertifiedSteps = (
    BTreeMap<(Locus, Family), StepReading>,
    Option<JointReading>,
    Option<PumpedReading>,
    Option<crate::hnn::word::finite_gain::LoadedSpanReading>,
    BTreeMap<(Locus, Family), Vec<Rat>>,
    BTreeMap<Locus, ExactRatMatrix>,
);

/// A channel factor's unit-step source and the exact carry state from pass one, used to preview
/// the same `factor_step` law for each candidate exponent.
type FactorCandidateInput<'a> = (
    Locus,
    &'a FactorPrepared,
    &'a FactorStep,
    &'a Carries,
    &'a Option<BudgetedCarry>,
);

/// A prepared linear normal law and the exact samples its own map changes.
type LinearCandidateInput<'a> = (
    Locus,
    LinearLocus,
    &'a PreparedStep,
    &'a [Sample],
    &'a Option<BudgetedCarry>,
    &'a Option<Option<(Rat, Rat)>>,
);

#[cfg(test)]
mod chart_admission_tests {
    use super::*;
    use crate::ratio::integer;

    fn margin_refusal(result: Result<(SolvedChart, Refinement), HnnError>) {
        assert!(matches!(
            result,
            Err(HnnError::Unadmitted {
                reason: "a solved Gram at its ChartRule read margin"
            })
        ));
    }

    #[test]
    fn rounded_gram_below_declared_margin_refuses_each_chart_constructor() {
        let rule = ChartRule::new(Lattice::new(0), 16);
        let rounded = vec![vec![Rat::one(), Rat::one()], vec![Rat::one(), integer(2)]];
        let full = vec![vec![Rat::one(), rat(1, 2)], vec![rat(1, 2), rat(3, 2)]];
        for gram in [&rounded, &full] {
            assert_eq!(
                inertia(&SymmetricForm::from_rows(gram.to_vec()).unwrap()).positive,
                2
            );
        }
        let c = rat(31, 32);
        assert_eq!(
            (&rounded[0][0] - &c) * (&rounded[1][1] - &c) - Rat::one(),
            rat(-991, 1024)
        );
        // This is the exact inverse of the rounded Gram. Its zero residual
        // certifies an inverse, but supplies no quantitative read margin.
        let exact = SolvedChart {
            exponent: 0,
            scale: 0,
            support: vec![0, 1],
            block: [2, -1, -1, 1].into_iter().map(BigInt::from).collect(),
            certificate: Rat::zero(),
        };
        let h = rows_matrix(&rounded);
        let x = rows_matrix(&exact.dense(2));
        assert_eq!(x.multiply(&h).unwrap(), ExactRatMatrix::identity(2).unwrap());
        margin_refusal(exact.deposited(&rounded, &[], &rule));
        margin_refusal(exact.moved(&rounded, 0, &rule));
        margin_refusal(exact.reduced(&rounded, &rule));

        // The same unsafe rounded Gram is reached by the native two-split
        // normal update at an unrestricted coarse declaration, not a clamp.
        let law = NormalLaw::with_prior(ExactRatMatrix::zero(1, 2).unwrap());
        let sample = Sample {
            weight: Rat::one(),
            feature: vec![rat(2, 5), rat(4, 5)],
            covector: vec![Rat::zero()],
            masses: None,
        };
        let mut at = BudgetedCarry::new(Lattice::new(0), 1);
        assert!(matches!(
            law.deposited(&[sample], &Rat::one(), &rule, &mut at),
            Err(HnnError::Unadmitted {
                reason: "a solved Gram at its ChartRule read margin"
            })
        ));
    }

    #[test]
    fn a_gram_at_the_chart_margin_is_admitted() {
        let rule = ChartRule::new(Lattice::new(5), 16);
        let gram = vec![vec![Rat::one(), Rat::zero()], vec![Rat::zero(), rat(31, 32)]];
        let chart = SolvedChart::identity();
        for result in [
            chart.deposited(&gram, &[], &rule),
            chart.moved(&gram, 0, &rule),
            chart.reduced(&gram, &rule),
        ] {
            let (next, _) = result.unwrap();
            assert!(next.certificate() <= &rule.target());
        }
        // The bound uses an integer denominator even at the largest declared
        // grain; it never overflows a primitive `2 * L_R` calculation.
        let widest = ChartRule::new(Lattice::new(0), u128::MAX);
        assert_eq!(
            widest.read(&Rat::one()),
            Rat::new(BigInt::one(), BigInt::from(u128::MAX) * 2 - 1)
        );
    }

    #[test]
    fn a_native_evidenced_donor_refuses_a_policy_chart_below_the_read_margin() {
        use super::consolidation::{
            AttainedContact, ConfidenceExchange, ConfidenceLocus, ConsolidationHold,
            prepare_confidence_exchange,
        };
        use crate::hnn::propagation::{ContactOperands, ExponentReading, transit};
        let lattice = Lattice::new(0);
        let rule = ChartRule::new(lattice, 16);
        let donor = NormalLaw::with_prior(ExactRatMatrix::zero(2, 2).unwrap());
        let previous = Sample {
            weight: Rat::one(),
            feature: vec![rat(13, 20), rat(31, 20)],
            covector: vec![Rat::zero(); 2],
            masses: None,
        };
        let (donor, _) = donor
            .deposited(&[previous], &Rat::zero(), &rule, &mut BudgetedCarry::new(lattice, 1))
            .unwrap();
        let full = donor.gram().add(&donor.gram_remainder()).unwrap();
        assert_eq!(full.to_rows(), vec![vec![rat(3, 2), Rat::one()], vec![Rat::one(), rat(7, 2)]]);
        let excess = full.subtract(&ExactRatMatrix::identity(2).unwrap()).unwrap();
        assert_eq!(inertia(&matrix_form(&excess).unwrap()).negative, 0);
        let confidence = excess.get(0, 0).unwrap() + excess.get(1, 1).unwrap();
        assert_eq!(confidence, integer(3));

        // Attain the directional fraction through the existing numerical
        // nonstoring contact; these are not an issued Resident comparison.
        let zero = ExactRatMatrix::zero(1, 1).unwrap();
        let factor = ExactRatMatrix::shaped(1, 2, vec![vec![Rat::one(), Rat::one()]]).unwrap();
        let material = crate::holon::element::ContactConstitution::new(
            zero.clone(), zero.clone(), gram(&factor).unwrap(),
        ).unwrap();
        let operands = ContactOperands::new(
            (0, 1), (vec![0], vec![0]),
            ExponentReading {
                quadrance: Rat::zero(), exponent: Rat::zero(),
                carry: BigInt::zero(), phase: 0,
            },
            Rat::one(), &Rat::one(), &zero, &zero, &factor,
        ).unwrap();
        let passed = transit(
            &operands, &Rat::one(), &[integer(2)], &[Rat::zero()],
            &[Rat::zero()], &[Rat::zero()],
        ).unwrap();
        let energy = |wave: &[Rat]| wave.iter().map(|v| v * v).sum::<Rat>() * rat(1, 4);
        let contact = AttainedContact {
            contact: 0, source_ring: 0, sink_ring: 1,
            outgoing_energy: [energy(&passed.channel_in.0), energy(&passed.channel_in.1)],
            source_work: energy(&passed.channel_in.0) - energy(&passed.channel_out.0),
            sink_work: energy(&passed.channel_out.1) - energy(&passed.channel_in.1),
            heat: passed.dissipation,
            solve_defect: Rat::zero(), split_defect: Rat::zero(),
            interval: Default::default(),
        }.accounted_nonstoring();
        let fraction = &contact.sink_work / &contact.outgoing_energy[0];
        assert_eq!(fraction, rat(1, 4));
        let transferred = &fraction * &confidence / (Rat::one() + &fraction);
        assert_eq!(transferred, rat(3, 5));
        let retained = (&confidence - &transferred) / &confidence;
        let next_full = ExactRatMatrix::identity(2).unwrap().add(&excess.scaled(&retained)).unwrap();
        assert_eq!(next_full.to_rows(), vec![vec![rat(7, 5), rat(4, 5)], vec![rat(4, 5), integer(3)]]);
        let rounded: Vec<Vec<Rat>> = next_full.to_rows().into_iter().map(|row| {
            row.into_iter().map(|value| Rat::new(lattice.div_rem(&value).0, lattice.scale())).collect()
        }).collect();
        assert_eq!(rounded, vec![vec![Rat::one(), Rat::one()], vec![Rat::one(), integer(3)]]);
        let c = rat(31, 32);
        assert_eq!(
            (&rounded[0][0] - &c) * (&rounded[1][1] - &c) - Rat::one(),
            rat(-959, 1024)
        );
        let recipient = NormalLaw::with_receiving_prior(ExactRatMatrix::zero(2, 1).unwrap(), 0);
        let incoming = [Sample {
            weight: Rat::one(), feature: vec![Rat::one()],
            covector: vec![Rat::zero(); 2], masses: None,
        }];
        let originals = [donor.clone(), recipient.clone()];
        let result = prepare_confidence_exchange(
            ConfidenceLocus {
                locus: LinearLocus::SourcePort(0), law: &donor, rule,
                prior_scale: 0, samples: &[], effort: None,
            },
            ConfidenceLocus {
                locus: LinearLocus::Receiving(1), law: &recipient, rule,
                prior_scale: 0, samples: &incoming, effort: None,
            },
            &material, Some(&contact), u64::MAX,
        );
        let ConfidenceExchange::Held { reason, work } = result else {
            panic!("a donor chart below its read margin must not be returned");
        };
        assert_eq!(reason, ConsolidationHold::ChartUnavailable);
        assert_eq!(work.chart_attempts, 1);
        assert_eq!([donor, recipient], originals);
    }

    #[test]
    fn an_active_normal_update_refuses_a_singular_full_carried_gram() {
        let lattice = Lattice::new(0);
        let rule = ChartRule::new(lattice, 16);
        let mut law = NormalLaw::with_prior(ExactRatMatrix::zero(1, 2).unwrap());
        // An arbitrary stored carrier can accompany an invertible raw Gram.
        // It is a numerical boundary falsifier, not reached donor evidence.
        for index in 0..4 {
            law.gram_carry.0.insert(index, rat(-1, 2));
        }
        let sample = Sample {
            weight: Rat::one(), feature: vec![Rat::one(), -Rat::one()],
            covector: vec![Rat::zero()], masses: None,
        };
        let original = law.clone();
        assert!(matches!(
            law.deposited(&[sample], &Rat::zero(), &rule, &mut BudgetedCarry::new(lattice, 2)),
            Err(HnnError::Unadmitted {
                reason: "a normal law's full carried Gram positive definite"
            })
        ));
        assert_eq!(law, original);
    }

    #[test]
    fn a_prior_shift_refuses_singular_full_gram_before_map_staging() {
        let lattice = Lattice::new(0);
        let rule = ChartRule::new(lattice, 16);
        let mut law = NormalLaw::with_receiving_prior(ExactRatMatrix::identity(2).unwrap(), 1);
        law.located = Some(LocatedPrior::from_parts(
            1,
            Rat::zero(),
            Rat::one(),
            Rat::one(),
            std::array::from_fn(|_| Rat::zero()),
        ));
        for index in 0..4 {
            law.gram_carry.0.insert(index, rat(-1, 2));
        }
        let original = law.clone();
        let old_full = law.gram().add(&law.gram_remainder()).unwrap();
        assert_eq!(inertia(&matrix_form(&old_full).unwrap()).positive, 2);
        let rounded_new = ExactRatMatrix::identity(2).unwrap();
        let full_new = rounded_new.add(&law.gram_remainder()).unwrap();
        let signs = inertia(&matrix_form(&full_new).unwrap());
        assert_eq!((signs.positive, signs.zero, signs.negative), (1, 1, 0));
        rule.admit_gram_margin(&rounded_new.to_rows()).unwrap();
        let (raw_chart, _) = law.chart.moved(&rounded_new.to_rows(), 0, &rule).unwrap();
        assert_eq!(raw_chart.certificate(), &Rat::zero());
        assert_eq!(law.located.as_ref().unwrap().member(1).unwrap().0, 1);

        let mut at = BudgetedCarry::new(lattice, 2);
        let before = at.clone();
        let (held, reading) = law.moved_prior(&rule, &mut at).unwrap().unwrap();
        assert_eq!(held, original);
        assert_eq!(law, original);
        assert_eq!(at, before);
        assert_eq!((reading.from, reading.to), (1, 1));
        assert_eq!(reading.held, Some(PriorHeld::CarriedGram));
        assert!(reading.certificate.is_none());

        // A strictly positive carried candidate at the same prior/rounded
        // chart is still allowed: the guard does not forbid prior reduction.
        for value in law.gram_carry.0.values_mut() {
            *value = rat(-1, 4);
        }
        let (moved, reading) = law.moved_prior(&rule, &mut at).unwrap().unwrap();
        assert_eq!((reading.from, reading.to, reading.held), (1, 0, None));
        assert_eq!(
            inertia(&matrix_form(&moved.gram().add(&moved.gram_remainder()).unwrap()).unwrap())
                .positive,
            2
        );
    }
}

#[cfg(test)]
mod numeric_deposition_tests {
    use super::*;

    /// The full native two-pass writer absorbs an attained feature even when
    /// every error direction is zero. No positive step or joint certificate is
    /// manufactured to obtain the Gram and factor-statistic update.
    #[test]
    fn zero_error_numeric_deposition_keeps_material_and_absorbs_statistics() {
        let field = crate::hnn::tests::learning::chain();
        let theta = crate::hnn::tests::learning::generic(&field, 9);
        let source = theta.source_law(0).unwrap();
        let feature = vec![Rat::one(); source.map.columns()];
        let passive = theta.rings[1].passive.clone();
        let statistic = theta.rings[1].passive_scale.clone();
        let deposit = Deposit::new(
            &theta,
            vec![LinearStep {
                locus: LinearLocus::SourcePort(0),
                samples: vec![Sample {
                    weight: Rat::one(),
                    feature,
                    covector: vec![Rat::zero(); source.map.rows()],
                    masses: None,
                }],
            }],
            vec![FactorStep {
                gradient: FactorGradient::Passive {
                    ring: 1,
                    gradient: ExactRatMatrix::zero(passive.rows(), passive.columns()).unwrap(),
                },
                energy: Rat::one(),
                covector: Rat::zero(),
            }],
            Vec::new(),
        );
        let (next, reading) = theta.deposited(&deposit).unwrap();
        let reached = next.source_law(0).unwrap();
        assert_eq!(reached.map, source.map);
        for (old, new) in source.gram.iter().flatten().zip(reached.gram.iter().flatten()) {
            assert_eq!(new - old, Rat::one());
        }
        assert_eq!(next.rings[1].passive, passive);
        assert_eq!(next.rings[1].passive_scale, statistic + Rat::one());
        assert_eq!(next.commit, theta.commit + 1);
        assert!(reading.steps.is_empty() && reading.joint.is_none());
        assert_eq!(reading.storage_growth, Rat::zero());
    }
}

// -------------------------------------------------------------------------------------------
// the declared first-reach step

/// [definition; agent-inferred, October 9] **Where a deposit's step exponents come from**
/// ([`Constitution::certify_steps`]): the native certificate (the own-curvature fixed point and
/// the joint halving), or one declared candidate's exponents. Nothing else differs.
#[derive(Clone, Copy)]
enum StepSource<'d> {
    Certified,
    Declared(&'d DeclaredExponents),
}

impl StepSource<'_> {
    /// A deposit in which no family steps: a declaration then names none.
    fn unstepped(&self) -> Result<(), DeclaredStepRefusal> {
        match self {
            StepSource::Certified => Ok(()),
            StepSource::Declared(declared) => match declared.families().next() {
                Some(&(locus, family)) => Err(DeclaredStepRefusal::Undeclared { locus, family }),
                None => Ok(()),
            },
        }
    }
}

/// What one pass of the deposit law is asked for: the native successor, the first reach read
/// before pass 2, or the successor at declared exponents.
#[derive(Clone, Copy)]
enum DepositMode<'d> {
    Certified,
    FirstReach,
    Declared(&'d DeclaredExponents),
}

/// What one pass of the deposit law returns: a successor with its reading (and, for a declared
/// pass, its committed reach), the first reach, or a declared step's typed refusal.
enum DepositOutcome {
    Published(Constitution, DepositReading, Option<CommittedReach>),
    Reached(DeclaredExponents),
    Refused(DeclaredStepRefusal),
}

impl DepositOutcome {
    /// The native successor; the native pass returns nothing else.
    fn published(self) -> Result<(Constitution, DepositReading), HnnError> {
        match self {
            DepositOutcome::Published(next, reading, _) => Ok((next, reading)),
            DepositOutcome::Reached(_) | DepositOutcome::Refused(_) => Err(HnnError::Realization {
                what: "the certified deposit publishes its successor",
            }),
        }
    }
}

/// [definition; agent-inferred, October 9; the medium-of-joints record §7] **A declared step's
/// typed refusals** ([`Constitution::first_reach`],
/// [`Constitution::deposited_with_contact_spans_at`]). None is answered by another exponent,
/// a halving or a second candidate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DeclaredStepRefusal {
    /// No reached family has a step: nothing can reach the lattice.
    NoReach,
    /// The declared exponent breaks the covector-scale bound `η c ≤ 1`.
    CovectorScale {
        locus: Locus,
        family: Family,
        exponent: i64,
    },
    /// A stepping family the declaration does not name, or a declared family that does not step.
    Undeclared { locus: Locus, family: Family },
    /// A family claimed at its first reach whose applied factor did not move: proposed reach is
    /// not committed reach.
    Uncommitted { locus: Locus, family: Family },
}

/// [definition; agent-inferred, October 9] **One family's first reach** ([`first_reach_scan`]):
/// `k_f`, the scan's start `k_cert(f)` and certain end `max(k_cert, k_max)`, and each entry whose
/// split leaves its cell at `k_f`, with its coordinate `q_i(k_f) ≠ 0` (the proposed reach).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FirstReach {
    pub exponent: i64,
    pub certified: i64,
    pub endpoint: i64,
    pub reached: Vec<(usize, BigInt)>,
}

/// One family's declared exponent, with its first reach when it is claimed as one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeclaredExponent {
    pub exponent: i64,
    pub reach: Option<FirstReach>,
}

/// [definition; agent-inferred, October 9] **The declared exponents of one candidate step**: each
/// stepping family's `k`, read from this pass by [`Constitution::first_reach`] (each claimed at its
/// first reach). Simultaneous families are one joint candidate, each at its own exponent. Its only
/// constructors are the first-reach read and, in the crate's tests, the certified anchor and a
/// declared refusal fixture.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeclaredExponents {
    steps: BTreeMap<(Locus, Family), DeclaredExponent>,
}

impl DeclaredExponents {
    /// A family's declared exponent `k` (the step is `2^k`).
    pub fn exponent(&self, locus: Locus, family: Family) -> Option<i64> {
        self.steps.get(&(locus, family)).map(|step| step.exponent)
    }

    /// A family's first reach, when it is claimed as one.
    pub fn first_reach(&self, locus: Locus, family: Family) -> Option<&FirstReach> {
        self.steps
            .get(&(locus, family))
            .and_then(|step| step.reach.as_ref())
    }

    /// The declared families, in order.
    pub fn families(&self) -> impl Iterator<Item = &(Locus, Family)> + '_ {
        self.steps.keys()
    }

    /// The declared families with their exponents and claims.
    pub fn families_with_steps(
        &self,
    ) -> impl Iterator<Item = (&(Locus, Family), &DeclaredExponent)> + '_ {
        self.steps.iter()
    }

    /// [definition; agent-inferred, October 9; the held-carry record §5c] **Every declared exponent
    /// raised by `by` dyadic steps**, each family's first-reach read kept: the raised exponent lies at
    /// or above that family's first reach, so its applied factor still moves, which the declared-step
    /// producer re-checks. `None` on overflow.
    pub(crate) fn raised(&self, by: i64) -> Option<Self> {
        let steps = self
            .steps
            .iter()
            .map(|(key, step)| {
                Some((
                    *key,
                    DeclaredExponent {
                        exponent: step.exponent.checked_add(by)?,
                        reach: step.reach.clone(),
                    },
                ))
            })
            .collect::<Option<_>>()?;
        Some(Self { steps })
    }

    /// The certified exponents a native publication took, declared as they are with no reach
    /// claimed: the anchor at which only the exponent source differs.
    #[cfg(test)]
    pub(crate) fn certified(reading: &DepositReading) -> Self {
        Self {
            steps: reading
                .steps
                .iter()
                .map(|(locus, step)| {
                    (
                        (*locus, step.family),
                        DeclaredExponent {
                            exponent: step.step.exponent,
                            reach: None,
                        },
                    )
                })
                .collect(),
        }
    }

    /// Exponents declared by a test, with no reach claimed (a refusal fixture only).
    #[cfg(test)]
    pub(crate) fn declare(exponents: impl IntoIterator<Item = ((Locus, Family), i64)>) -> Self {
        Self {
            steps: exponents
                .into_iter()
                .map(|(key, exponent)| {
                    (
                        key,
                        DeclaredExponent {
                            exponent,
                            reach: None,
                        },
                    )
                })
                .collect(),
        }
    }
}

/// [definition; agent-inferred, October 9] **The committed reach of a declared step**: for each
/// family claimed at its first reach, every entry whose factor actually moved, with its applied
/// lattice coordinate `q ≠ 0`, read from the produced constitution against the producing one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CommittedReach {
    pub families: BTreeMap<(Locus, Family), Vec<(usize, BigInt)>>,
}

/// [definition; agent-inferred, October 9; Lean `HNN/FiniteDecrease.{split_spec, split_bounds,
/// quot_ne_zero_of_half_lt, first_reach_endpoint}`] **The first reach of one family, entry by
/// entry from the owner's own split** ([`Lattice::div_rem`]: nearest, ties upward). Each entry
/// is its unit step `d_i` and the part `r_i` pass 2 meets there (the staged residual and the
/// carried remainder, with the invariant `−u/2 ≤ r_i < u/2`, refused where it fails). With
/// `q_i(k)` the coordinate of `2^k d_i + r_i`, the first reach is
/// `k_f = min { k ≥ k_cert : some q_i(k) ≠ 0 }`. The scan is finite: at `k_max`, the least `k`
/// with `2^k max_i |d_i| > u`, the widest entry has `|2^k d_i + r_i| > u − u/2`, so its `q_i ≠ 0`,
/// and the scan has ended by `max(k_cert, k_max)`. `None` when every `d_i = 0`: such a family is
/// not in the candidate. The split decides, never `max |η d|`: a remainder of the opposite sign
/// can hold the widest entry in its cell while a narrower entry, its remainder of the same
/// sign, leaves its own.
pub(crate) fn first_reach_scan(
    lattice: &Lattice,
    certified: i64,
    entries: &[(Rat, Rat)],
) -> Result<Option<FirstReach>, HnnError> {
    let unit = lattice.unit();
    let half = &unit / rat(2, 1);
    let below = -half.clone();
    if entries.iter().any(|(_, r)| *r < below || *r >= half) {
        return Err(HnnError::Realization {
            what: "a carried remainder lies in its half-open cell",
        });
    }
    let Some(widest) = entries
        .iter()
        .map(|(d, _)| d.abs())
        .max()
        .filter(|widest| widest.is_positive())
    else {
        return Ok(None);
    };
    // The least `k` with `2^k · widest > u`: `⌊log₂(u / widest)⌋ + 1`.
    let reaching = crate::ratio::disk::floor_log2(&(&unit / &widest)) + 1;
    let endpoint = certified.max(reaching);
    for exponent in certified..=endpoint {
        let step = crate::holon::deposition::dyadic(exponent);
        let reached: Vec<(usize, BigInt)> = entries
            .iter()
            .enumerate()
            .filter_map(|(entry, (d, r))| {
                let (quotient, _) = lattice.div_rem(&(&step * d + r));
                (!quotient.is_zero()).then_some((entry, quotient))
            })
            .collect();
        if !reached.is_empty() {
            return Ok(Some(FirstReach {
                exponent,
                certified,
                endpoint,
                reached,
            }));
        }
    }
    Err(HnnError::Realization {
        what: "the first-reach scan reaches by its endpoint",
    })
}

/// One locus's pass-1 preparation: its budgeted carry (opened by its first step), its linear step's
/// place, kind and prepared unit step (none when nothing reached the locus), and its factor
/// families' prepared unit steps.
struct Prepared {
    stroke: Option<BudgetedCarry>,
    linear: Option<(usize, LinearLocus, Option<PreparedStep>)>,
    factors: Vec<FactorPrepared>,
    /// A located receiving prior's window terms at the map in force ([`prequential_terms`]):
    /// `None` on a law with no pair, `Some(None)` where the readings are not a face's.
    terms: Option<Option<(Rat, Rat)>>,
}

/// [definition; agent-inferred] **A factor family's step prepared at its unit step** (module
/// header, "The factor families' certified step"): its place in the deposit's order, its family, its
/// carried statistic `h_x′` (the metric of the unit step `D = G_x / h_x′`), the unit step's alignment
/// `a = |G_x|² / h_x′`, the covector scale `c`, the feature energy `e`, and the norms its output's
/// moves read.
#[derive(Clone)]
pub(crate) struct FactorPrepared {
    index: usize,
    family: Family,
    scale: Rat,
    alignment: Rat,
    covector: Rat,
    energy: Rat,
    moves: Moves,
}

/// **The norms a factor family's output moves read** (module header's table), each Schur pair
/// `(‖X‖₁, ‖X‖_∞)` exact.
#[derive(Clone)]
enum Moves {
    /// A square carrier `w x xᵀ` read at its feature: `weight = 4w²`, the unit step's and the
    /// factor's Schur norms; `b(η) = weight S(D) S(x + ηD) e`.
    Square {
        weight: Rat,
        unit: (Rat, Rat),
        factor: (Rat, Rat),
    },
    /// The slices, their rows the slices `ρ`: the unit step's `dU`, `dV` and the factors' `U`, `V`;
    /// `b(η) = 8 (S(dU) S(V + η dV) + S(U + η dU) S(dV)) e`.
    Slices {
        du: (Rat, Rat),
        dv: (Rat, Rat),
        u: (Rat, Rat),
        v: (Rat, Rat),
    },
    /// The standing: `|D|_∞` and its lock chart's reach (each ring with the energy of what reached
    /// its element); its moves read the reached rings' slices (the certificate).
    Standing { unit: Rat, reach: Vec<(usize, Rat)> },
    /// A resonator gain: `|D|` and `|g_i| > 0`; `b(η) = |D|² e ((|g_i| + η|D|) / |g_i|)²`.
    Resonator { unit: Rat, gain: Rat },
    /// A pair port, per rank `(|De_ρ|², |Da_ρ|², |Db_ρ|², |e_ρ|², |a_ρ|², |b_ρ|²)`;
    /// `b(η) = 3 k e Σ_ρ (|De_ρ|² A_ρ B_ρ + E_ρ |Da_ρ|² B_ρ + E_ρ A_ρ |Db_ρ|²)`,
    /// `X_ρ = 2|x_ρ|² + 2η²|Dx_ρ|²`.
    Pair { ranks: Vec<[Rat; 6]> },
}

impl Moves {
    /// `b(η)` at the family's own ray (the standing's reads its chart's rings, in the certificate).
    fn own(&self, energy: &Rat, step: &Rat) -> Result<Rat, HnnError> {
        let integer = |n: i64| Rat::from_integer(BigInt::from(n));
        Ok(match self {
            Moves::Square {
                weight,
                unit,
                factor,
            } => weight * &unit.0 * &unit.1 * ray_product(factor, unit, step) * energy,
            Moves::Slices { du, dv, u, v } => {
                integer(8)
                    * (&du.0 * &du.1 * ray_product(v, dv, step)
                        + ray_product(u, du, step) * &dv.0 * &dv.1)
                    * energy
            }
            Moves::Resonator { unit, gain } => {
                if !gain.is_positive() {
                    return Err(HnnError::Carrier {
                        what: "a resonator gain's certified step at a gain that is not positive",
                    });
                }
                let reached = (gain + step * unit) / gain;
                unit * unit * energy * &reached * &reached
            }
            Moves::Pair { ranks } => {
                let square = step * step;
                let bound = |x: &Rat, dx: &Rat| integer(2) * x + integer(2) * &square * dx;
                let sum: Rat = ranks
                    .iter()
                    .map(|[de, da, db, e, a, b]| {
                        let (big_e, big_a, big_b) = (bound(e, de), bound(a, da), bound(b, db));
                        de * &big_a * &big_b + &big_e * da * &big_b + &big_e * &big_a * db
                    })
                    .sum();
                integer(3) * integer(ranks.len() as i64) * energy * sum
            }
            Moves::Standing { .. } => {
                return Err(HnnError::Carrier {
                    what: "the standing's moves read its lock chart's rings, in the certificate",
                });
            }
        })
    }
}

/// [definition; agent-inferred] **The certificate's faces**: every reading a certified step
/// compares is carried at [`FACE`] significant bits, its decrease `a` at its floor and every factor
/// of its curvature `C`, its covector scale `c` and the gains' norms at their ceilings
/// (`holon::deposition::significant`), so `ηC⁺ ≤ a⁻` and `ηc⁺ ≤ 1` imply the exact certificate while
/// its products stay a few hundred bits wide, whatever the exact readings' own (thousands of bits
/// from the pullback). The step is exact; only the certificate's comparison reads the faces.
const FACE: u32 = 64;

/// A reading's floor at the certificate's face.
fn floor(x: &Rat) -> Rat {
    significant(x, FACE, false)
}

/// A reading's ceiling at the certificate's face.
fn ceiling(x: &Rat) -> Rat {
    significant(x, FACE, true)
}

/// A Schur pair's ceilings at the certificate's face.
fn ceilings(pair: &(Rat, Rat)) -> (Rat, Rat) {
    (ceiling(&pair.0), ceiling(&pair.1))
}

/// `(‖X‖₁ + η‖D‖₁)(‖X‖_∞ + η‖D‖_∞)`: the Schur bound at the end of a ray `X + tD`, `t ∈ [0, η]`.
fn ray_product(base: &(Rat, Rat), unit: &(Rat, Rat), step: &Rat) -> Rat {
    (&base.0 + step * &unit.0) * (&base.1 + step * &unit.1)
}

/// **The Schur norms `(‖X‖₁, ‖X‖_∞)` of a flat row-major array** of `columns` columns, read in the
/// integral chart (one normalization per norm).
fn schur_flat(entries: &[Rat], columns: usize) -> (Rat, Rat) {
    if entries.is_empty() || columns == 0 {
        return (Rat::zero(), Rat::zero());
    }
    let (values, denominator) = integral(entries);
    let mut column_sums = vec![BigInt::zero(); columns];
    let mut row_widest = BigInt::zero();
    for row in values.chunks(columns) {
        let mut sum = BigInt::zero();
        for (total, value) in column_sums.iter_mut().zip(row) {
            let magnitude = value.abs();
            sum += &magnitude;
            *total += magnitude;
        }
        if sum > row_widest {
            row_widest = sum;
        }
    }
    let column_widest = column_sums.into_iter().max().unwrap_or_default();
    (
        Rat::new(column_widest, denominator.clone()),
        Rat::new(row_widest, denominator),
    )
}

/// `Σ x²` of an array, read in the integral chart.
fn squared(entries: &[Rat]) -> Rat {
    if entries.is_empty() {
        return Rat::zero();
    }
    let (values, denominator) = integral(entries);
    Rat::new(
        values.iter().map(|x| x * x).sum(),
        &denominator * &denominator,
    )
}

/// `max |x|` of an array.
fn widest(entries: &[Rat]) -> Rat {
    entries
        .iter()
        .map(Signed::abs)
        .max()
        .unwrap_or_else(Rat::zero)
}

/// The Schur norms of the slices' two factor matrices `U`, `V`, their rows the slices `ρ`.
fn slice_norms(slices: &[(Vec<Rat>, Vec<Rat>)]) -> ((Rat, Rat), (Rat, Rat)) {
    let width = slices.first().map_or(0, |(u, _)| u.len());
    let u: Vec<Rat> = slices.iter().flat_map(|(u, _)| u.iter().cloned()).collect();
    let v: Vec<Rat> = slices.iter().flat_map(|(_, v)| v.iter().cloned()).collect();
    (schur_flat(&u, width), schur_flat(&v, width))
}

/// **One factor family's statistic carried and its unit step read** (pass 1 of
/// [`Constitution::deposited`]; module header, "The factor families' certified step"): `h_x` carried
/// to `h_x′ = h_x + e`, and the unit step `D = G_x / h_x′` read by its alignment `a = |G_x|²/h_x′`
/// and the norms its output's moves read, on the family's locus's material and carried remainders.
/// The family's entries do not move here ([`factor_step`] moves them at the certified step).
fn factor_prepared(
    material: &mut LocusMaterial<'_>,
    carries: &mut Carries,
    step: &FactorStep,
    at: &mut BudgetedCarry,
    hop: &Rat,
) -> Result<FactorPrepared, HnnError> {
    let locus = step.gradient.locus();
    let energy = &step.energy;
    let integer = |n: i64| Rat::from_integer(BigInt::from(n));
    let (scale, alignment, moves) = match (&step.gradient, material) {
        (
            FactorGradient::Passive { gradient, .. },
            LocusMaterial::Element {
                passive,
                passive_scale,
                ..
            },
        ) => {
            let scale = advance(
                carries,
                at,
                (locus, Carrier::PassiveScale),
                passive_scale,
                energy,
            )?;
            let (column, row) = schur_flat(gradient.entries(), gradient.columns());
            let moves = Moves::Square {
                weight: integer(4),
                unit: ceilings(&(column / &scale, row / &scale)),
                factor: ceilings(&schur_norms(passive)),
            };
            (scale.clone(), squared(gradient.entries()) / &scale, moves)
        }
        (
            FactorGradient::Slices { gradient, .. },
            LocusMaterial::Element {
                slices,
                slice_scale,
                ..
            },
        ) => {
            let scale = advance(
                carries,
                at,
                (locus, Carrier::SliceScale),
                slice_scale,
                energy,
            )?;
            let width = gradient.first().map_or(0, |(du, _)| du.len());
            let du: Vec<Rat> = gradient
                .iter()
                .flat_map(|(du, _)| du.iter().cloned())
                .collect();
            let dv: Vec<Rat> = gradient
                .iter()
                .flat_map(|(_, dv)| dv.iter().cloned())
                .collect();
            let per = |(column, row): (Rat, Rat)| ceilings(&(column / &scale, row / &scale));
            let (u, v) = slice_norms(slices);
            let moves = Moves::Slices {
                du: per(schur_flat(&du, width)),
                dv: per(schur_flat(&dv, width)),
                u: ceilings(&u),
                v: ceilings(&v),
            };
            (scale.clone(), (squared(&du) + squared(&dv)) / &scale, moves)
        }
        (
            FactorGradient::Standing {
                gradient, reach, ..
            },
            LocusMaterial::Standing { scale, .. },
        ) => {
            let scale = advance(carries, at, (locus, Carrier::StandingScale), scale, energy)?;
            let moves = Moves::Standing {
                unit: ceiling(&(widest(gradient) / &scale)),
                reach: reach
                    .iter()
                    .map(|(ring, energy)| (*ring, ceiling(energy)))
                    .collect(),
            };
            (scale.clone(), squared(gradient) / &scale, moves)
        }
        (
            FactorGradient::Resonator {
                ring,
                family,
                gradient,
            },
            LocusMaterial::Resonator {
                ring: material_ring,
                material,
                scales,
                ..
            },
        ) if ring == material_ring => {
            let current = material.as_ref().ok_or(HnnError::Lattice { locus })?;
            if *family >= current.gain_count() {
                return Err(HnnError::Resonator {
                    ring: *ring,
                    what: "a gain family lies outside the declared resonator material",
                });
            }
            let gain = current.gains()[*family].abs();
            let scale = advance(
                carries,
                at,
                (locus, Carrier::ResonatorScale(*family)),
                &mut scales[*family],
                energy,
            )?;
            let moves = Moves::Resonator {
                unit: ceiling(&(gradient.abs() / &scale)),
                gain: floor(&gain),
            };
            (scale.clone(), gradient * gradient / &scale, moves)
        }
        (
            FactorGradient::PairPort {
                offset,
                outputs,
                current,
                earlier,
                ..
            },
            LocusMaterial::SourcePort { pairs, scale, .. },
        ) => {
            let scale = advance(carries, at, (locus, Carrier::PairScale), scale, energy)?;
            let slot = pairs
                .iter()
                .find(|(declared, _)| declared == offset)
                .ok_or(HnnError::Offset { offset: *offset })?;
            let square_scale = &scale * &scale;
            let ranks: Vec<[Rat; 6]> = (0..slot.1.rank())
                .map(|rho| {
                    [
                        squared(&outputs[rho]) / &square_scale,
                        squared(&current[rho]) / &square_scale,
                        squared(&earlier[rho]) / &square_scale,
                        squared(&slot.1.outputs()[rho]),
                        squared(&slot.1.current_reads()[rho]),
                        squared(&slot.1.earlier_reads()[rho]),
                    ]
                    .map(|x| ceiling(&x))
                })
                .collect();
            let total: Rat = [outputs, current, earlier]
                .into_iter()
                .flatten()
                .map(|row| squared(row))
                .sum();
            (scale.clone(), total / &scale, Moves::Pair { ranks })
        }
        (
            FactorGradient::Storage { gradient, .. }
            | FactorGradient::Stiffness { gradient, .. }
            | FactorGradient::Dissipation { gradient, .. },
            LocusMaterial::Channel(material),
        ) => {
            let index = match &step.gradient {
                FactorGradient::Storage { .. } => 0,
                FactorGradient::Stiffness { .. } => 1,
                _ => 2,
            };
            let scale = advance(
                carries,
                at,
                (locus, Carrier::FactorScale(index)),
                &mut material.scales[index],
                energy,
            )?;
            // The transit reads `2C(w − ω)`, `hK(u + ½hω)` and `hDω`: the output's weight `w` enters
            // the moves as `4w²` (16, `4h²`, `4h²`). A boost's signature flips columns only, so the
            // unit step's norms are the gradient's.
            let weight = match index {
                0 => integer(16),
                _ => integer(4) * hop * hop,
            };
            let factor = match index {
                0 => &material.storage,
                1 => &material.stiffness,
                _ => &material.dissipation,
            };
            let (column, row) = schur_flat(gradient.entries(), gradient.columns());
            let moves = Moves::Square {
                weight,
                unit: ceilings(&(column / &scale, row / &scale)),
                factor: ceilings(&schur_norms(factor)),
            };
            (scale.clone(), squared(gradient.entries()) / &scale, moves)
        }
        // A factor step's locus is its gradient's, so its material is this locus's.
        _ => return Err(HnnError::Lattice { locus }),
    };
    Ok(FactorPrepared {
        index: 0,
        family: step.gradient.family(),
        scale,
        alignment: floor(&alignment),
        covector: ceiling(&step.covector),
        energy: ceiling(energy),
        moves,
    })
}

/// Whether a resonator is pumped (its declared pump at a nonzero strength).
fn pumped(resonator: &ResonatorMaterial) -> bool {
    resonator
        .pump()
        .is_some_and(|pump| !pump.strength().is_zero())
}

/// [definition; agent-inferred, September 29] **A resonator certified passive** (module header, "The
/// pumped medium's reach"): unpumped with its stiffness `K ⪰ 0` by exact inertia (its `C, D ⪰ 0` by
/// declaration), so its tick keeps or dissipates its storage `diag(K, C)` (Lean
/// `HNN/Floquet.storage_form_certifies_passive`). Otherwise (a pump, or a signed stiffness) its
/// growth is its Floquet reach.
fn certified_passive(resonator: &ResonatorMaterial) -> Result<bool, HnnError> {
    // Quartic positivity is a storage fact, not a passivity certificate for the loaded
    // kick/drift step: its signed integration defect need not be nonpositive.
    if pumped(resonator) || resonator.saturation().is_some() {
        return Ok(false);
    }
    let (_, stiffness, _) = resonator.forms();
    Ok(inertia(&crate::hnn::contact::symmetric(stiffness)?).negative == 0)
}

/// One step of a deposit at its locus.
#[derive(Clone, Copy)]
enum LocusStep<'d> {
    Linear(&'d LinearStep),
    Factor(&'d FactorStep),
    Landmark(&'d LandmarkStep),
    Receiving(&'d ReceivingStep),
}

/// [definition; agent-inferred] **One locus's material, borrowed apart from the rest** of the
/// successor a deposit builds (the module header's loci): the element's passive factor, contrast
/// port and slices with their statistics (and the ring's width, which the slices' carry indexes
/// by); the standing and its statistic; the source port with the pair ports and their statistic;
/// the receiving map with the receiving parametron's landmark tree; a contact's channel factors. No
/// two loci share a part, so their steps run together.
enum LocusMaterial<'a> {
    Element {
        passive: &'a mut ExactRatMatrix,
        passive_scale: &'a mut Rat,
        contrast: &'a mut NormalLaw,
        slices: &'a mut Vec<(Vec<Rat>, Vec<Rat>)>,
        slice_scale: &'a mut Rat,
        width: usize,
    },
    Standing {
        standing: &'a mut Vec<Rat>,
        scale: &'a mut Rat,
    },
    SourcePort {
        source: &'a mut Option<NormalLaw>,
        pairs: &'a mut Vec<(usize, PairPort)>,
        scale: &'a mut Rat,
    },
    ReceivingMap {
        receiving: &'a mut Option<NormalLaw>,
        tree: &'a mut Option<Landmarks>,
        population: &'a mut Option<PortPopulation>,
    },
    Resonator {
        ring: usize,
        material: &'a mut Option<ResonatorMaterial>,
        scales: &'a mut Vec<Rat>,
        step: &'a mut Option<Rat>,
    },
    Channel(&'a mut ContactMaterial),
}

impl<'a> LocusMaterial<'a> {
    /// Each locus the steps name, its material borrowed apart.
    fn split<S>(
        rings: &'a mut [RingMaterial],
        contacts: &'a mut [ContactMaterial],
        named: &BTreeMap<Locus, S>,
    ) -> BTreeMap<Locus, Self> {
        let mut materials = BTreeMap::new();
        for (g, material) in rings.iter_mut().enumerate() {
            let RingMaterial {
                standing,
                standing_scale,
                passive,
                passive_scale,
                contrast,
                slices,
                slice_scale,
                source,
                pairs,
                pair_scale,
                receiving,
                tree,
                population,
                resonator,
                resonator_scales,
                resonator_step,
                transport: _,
            } = material;
            let width = standing.len();
            if named.contains_key(&Locus::Element(g)) {
                materials.insert(
                    Locus::Element(g),
                    LocusMaterial::Element {
                        passive,
                        passive_scale,
                        contrast,
                        slices,
                        slice_scale,
                        width,
                    },
                );
            }
            if named.contains_key(&Locus::Standing(g)) {
                materials.insert(
                    Locus::Standing(g),
                    LocusMaterial::Standing {
                        standing,
                        scale: standing_scale,
                    },
                );
            }
            if named.contains_key(&Locus::SourcePort(g)) {
                materials.insert(
                    Locus::SourcePort(g),
                    LocusMaterial::SourcePort {
                        source,
                        pairs,
                        scale: pair_scale,
                    },
                );
            }
            if named.contains_key(&Locus::ReceivingMap(g)) {
                materials.insert(
                    Locus::ReceivingMap(g),
                    LocusMaterial::ReceivingMap {
                        receiving,
                        tree,
                        population,
                    },
                );
            }
            if named.contains_key(&Locus::Resonator(g)) {
                if resonator.is_some() {
                    materials.insert(
                        Locus::Resonator(g),
                        LocusMaterial::Resonator {
                            ring: g,
                            material: resonator,
                            scales: resonator_scales,
                            step: resonator_step,
                        },
                    );
                }
            }
        }
        for (a, material) in contacts.iter_mut().enumerate() {
            if named.contains_key(&Locus::Channel(a)) {
                materials.insert(Locus::Channel(a), LocusMaterial::Channel(material));
            }
        }
        materials
    }

    /// The normal law a linear step deposits on, when this locus carries it.
    fn law(&mut self, locus: LinearLocus) -> Option<&mut NormalLaw> {
        match (locus, self) {
            (LinearLocus::SourcePort(_), LocusMaterial::SourcePort { source, .. }) => {
                source.as_mut()
            }
            (LinearLocus::Contrast(_), LocusMaterial::Element { contrast, .. }) => Some(contrast),
            (LinearLocus::Receiving(_), LocusMaterial::ReceivingMap { receiving, .. }) => {
                receiving.as_mut()
            }
            _ => None,
        }
    }

    /// The receiver's population, when this locus carries it.
    fn population(&mut self) -> Option<&mut PortPopulation> {
        match self {
            LocusMaterial::ReceivingMap { population, .. } => population.as_mut(),
            _ => None,
        }
    }

    /// The receiving parametron's landmark tree, when this locus carries it.
    fn tree(&mut self) -> Option<&mut Landmarks> {
        match self {
            LocusMaterial::ReceivingMap { tree, .. } => tree.as_mut(),
            _ => None,
        }
    }
}

/// **One factor family's carried step** (pass 2 of [`Constitution::deposited`]; module header, "The
/// factor families' certified step"): `Δx = rate · G_x` carried onto the family's entries at
/// `rate = η / h_x′`, `η` the family's certified step and `h_x′` the statistic carried in pass 1
/// ([`factor_prepared`]), on the family's locus's material and carried remainders.
fn factor_step(
    material: &mut LocusMaterial<'_>,
    carries: &mut Carries,
    step: &FactorStep,
    rate: &Rat,
    at: &mut BudgetedCarry,
) -> Result<(), HnnError> {
    let locus = step.gradient.locus();
    match (&step.gradient, material) {
        (FactorGradient::Passive { gradient, .. }, LocusMaterial::Element { passive, .. }) => {
            **passive = carried_matrix(
                carries.entry((locus, Carrier::Passive)).or_default(),
                at,
                Carrier::Passive,
                passive,
                &rate_matrix(rate, gradient)?,
                "a passive factor gradient",
            )?;
        }
        (FactorGradient::Slices { gradient, .. }, LocusMaterial::Element { slices, width, .. }) => {
            let n = *width;
            let carry = carries.entry((locus, Carrier::Slices)).or_default();
            for (rho, ((u, v), (du, dv))) in slices.iter_mut().zip(gradient).enumerate() {
                for (side, (x, dx)) in [(u, du), (v, dv)].into_iter().enumerate() {
                    for (i, (x, dx)) in x.iter_mut().zip(dx).enumerate() {
                        carry.deposit(
                            at,
                            Carrier::Slices,
                            (2 * rho + side) * n + i,
                            x,
                            &rate_times(rate, dx),
                        );
                    }
                }
            }
        }
        (FactorGradient::Standing { gradient, .. }, LocusMaterial::Standing { standing, .. }) => {
            let carry = carries.entry((locus, Carrier::Standing)).or_default();
            for (i, (x, dx)) in standing.iter_mut().zip(gradient).enumerate() {
                carry.deposit(at, Carrier::Standing, i, x, &rate_times(rate, dx));
            }
        }
        (
            FactorGradient::Resonator {
                ring,
                family,
                gradient,
            },
            LocusMaterial::Resonator {
                ring: material_ring,
                material,
                step: hop,
                ..
            },
        ) if ring == material_ring => {
            let current = material.as_ref().ok_or(HnnError::Lattice { locus })?;
            if *family >= current.gain_count() {
                return Err(HnnError::Resonator {
                    ring: *ring,
                    what: "a gain family lies outside the declared resonator material",
                });
            }
            // The candidate step, carried on copies of the entry's carry; kept when the carried
            // gain stays positive, backtracked otherwise ([`GainBacktrack`]).
            let carrier = Carrier::Resonator(*family);
            let from = current.gains()[*family].clone();
            let delta = rate_times(rate, gradient);
            let carry = carries.entry((locus, carrier)).or_default();
            let (mut trial, mut stroke, mut gain) = (carry.clone(), at.clone(), from.clone());
            trial.deposit(&mut stroke, carrier, 0, &mut gain, &delta);
            if gain.is_positive() {
                *carry = trial;
                *at = stroke;
            } else {
                let candidate = gain;
                let (quotient, _) = at.lattice.div_rem(&(&from * rat(1, 2)));
                let midpoint = Rat::from_integer(quotient) * at.lattice.unit();
                gain = from.clone();
                carry.deposit(at, carrier, 0, &mut gain, &(&midpoint - &from));
                if !gain.is_positive() {
                    return Err(HnnError::Resonator {
                        ring: *ring,
                        what: "a backtracked gain stays positive on its lattice",
                    });
                }
                at.backtracks.push(GainBacktrack {
                    ring: *ring,
                    family: *family,
                    from,
                    candidate,
                    to: gain.clone(),
                });
            }
            let mut gains = current.gains().clone();
            gains[*family] = gain;
            let candidate = current.with_gains(gains)?;
            let _hop = hop.as_ref().ok_or(HnnError::Lattice { locus })?;
            **material = Some(candidate);
        }
        (
            FactorGradient::PairPort {
                offset,
                outputs,
                current,
                earlier,
                ..
            },
            LocusMaterial::SourcePort { pairs, .. },
        ) => {
            let slot = pairs
                .iter_mut()
                .find(|(declared, _)| declared == offset)
                .ok_or(HnnError::Offset { offset: *offset })?;
            let mut family = |index: usize, base: &[Vec<Rat>], delta: &[Vec<Rat>]| {
                let carrier = Carrier::Pair {
                    offset: *offset,
                    family: index,
                };
                carried_rows(
                    carries.entry((locus, carrier)).or_default(),
                    at,
                    carrier,
                    base,
                    delta,
                    rate,
                )
            };
            let outputs = family(0, slot.1.outputs(), outputs);
            let current = family(1, slot.1.current_reads(), current);
            let earlier = family(2, slot.1.earlier_reads(), earlier);
            slot.1 = PairPort::new(outputs, current, earlier)?;
        }
        (
            FactorGradient::Storage { gradient, .. }
            | FactorGradient::Stiffness { gradient, .. }
            | FactorGradient::Dissipation { gradient, .. },
            LocusMaterial::Channel(material),
        ) => {
            let index = match &step.gradient {
                FactorGradient::Storage { .. } => 0,
                FactorGradient::Stiffness { .. } => 1,
                _ => 2,
            };
            // A boost's stiffness factor carries its signature: its gradient's columns take their
            // signs (`signed_columns`).
            let gradient = match (index, &material.boost) {
                (1, Some(boost)) => signed_columns(gradient, &boost.signature)?,
                _ => gradient.clone(),
            };
            let factor = match index {
                0 => &mut material.storage,
                1 => &mut material.stiffness,
                _ => &mut material.dissipation,
            };
            *factor = carried_matrix(
                carries.entry((locus, Carrier::Factor(index))).or_default(),
                at,
                Carrier::Factor(index),
                factor,
                &rate_matrix(rate, &gradient)?,
                "a channel factor gradient",
            )?;
        }
        // A factor step's locus is its gradient's, so its material is this locus's.
        _ => return Err(HnnError::Lattice { locus }),
    }
    Ok(())
}

/// The least `ε ∈ {0} ∪ {2^k : −20 ≤ k ≤ 40}` certifying `Q_(k+1) ⪯ (1 + ε) Q_k` on every storage
/// form a deposit can change ([`Constitution::storage_forms`]), or `None` when no candidate
/// certifies them, which refuses the deposit.
///
/// [definition; agent-inferred] Read form by form: the joint form is block-diagonal, so it is
/// certified at `ε` exactly when every block is (its negative inertia is the blocks' sum), and the
/// least joint `ε` is the largest of the blocks' least. Each block's `Q_k` is positive semidefinite
/// (a Gram `c cᵀ`, `b bᵀ`, or a squared gain times a declared base), so `(1 + ε) Q_k − Q_(k+1)`
/// only gains the PSD term `(ε′ − ε) Q_k` as `ε` grows to `ε′`: a block's certified candidates are
/// upward closed, and its least is found by bisection over the ordered candidates. An unchanged
/// block certifies at `0`.
pub(crate) fn certify_storage_growth(
    before: &[ExactRatMatrix],
    after: &[ExactRatMatrix],
) -> Result<Option<Rat>, HnnError> {
    let candidates = growth_candidates();
    let last = candidates.len() - 1;
    let mut least = 0usize;
    for (old, new) in before.iter().zip(after) {
        if old == new {
            continue;
        }
        let form = |m: &ExactRatMatrix| matrix_form(m).map_err(crate::holon::HolonError::from);
        let (old, new) = (form(old)?, form(new)?);
        let certifies = |index: usize| {
            CommittedEnergyBound::certify_deposit(&old, &new, &candidates[index]).is_ok()
        };
        if certifies(least) {
            continue;
        }
        if !certifies(last) {
            return Ok(None);
        }
        // `lo` fails and `hi` certifies.
        let (mut lo, mut hi) = (least, last);
        while hi - lo > 1 {
            let middle = lo + (hi - lo) / 2;
            if certifies(middle) {
                hi = middle;
            } else {
                lo = middle;
            }
        }
        least = hi;
    }
    Ok(Some(candidates[least].clone()))
}

/// The declared search of storage growths: `{0} ∪ {2^k : −20 ≤ k ≤ 40}`, ascending.
fn growth_candidates() -> Vec<Rat> {
    std::iter::once(Rat::zero())
        .chain((-20i32..=40).map(|k| {
            if k < 0 {
                Rat::new(BigInt::one(), BigInt::one() << (-k) as usize)
            } else {
                Rat::from_integer(BigInt::one() << k as usize)
            }
        }))
        .collect()
}

/// [definition; agent-inferred, October 11; the library endgame record's F9; Lean
/// `Holon/Deposition.held_committed_energy_bound`] **The commit's storage growth read on the state
/// it holds.** The commit chain needs `E(x; Q_(k+1)) ≤ (1 + ε) E(x; Q_k)` only at the state `x` the
/// commit holds; the uniform order `Q_(k+1) ⪯ (1 + ε) Q_k` is one sufficient condition, and under it no
/// deposit reopens a silent mode (Lean `silent_mode_reopens_only_held`). Each changed block is certified
/// uniformly where it can be ([`certify_storage_growth`]). A contact's stiffness block that no uniform
/// `ε` certifies (it grows on `K_k`'s null direction) is certified on the displacement `u_a` the commit
/// holds exactly (`held`, the contact cut's change), `u_aᵀ K′ u_a ≤ (1 + ε) u_aᵀ K u_a` at the least
/// declared `ε`. Where `u_aᵀ K u_a = 0 < u_aᵀ K′ u_a`, a zero-energy drift would become energy, and
/// nothing certifies it. Storage blocks keep the uniform order: the continuation holds their momentum
/// `C w`, not their rate. Returns the least joint `ε` and the contacts certified on the held state;
/// `None` refuses.
pub(crate) fn certify_held_growth(
    before: &[ExactRatMatrix],
    after: &[ExactRatMatrix],
    contacts: usize,
    held: Option<&[Vec<Rat>]>,
) -> Result<Option<(Rat, Vec<usize>)>, HnnError> {
    let (mut joint, mut on_state) = (Rat::zero(), Vec::new());
    for (block, (old, new)) in before.iter().zip(after).enumerate() {
        if old == new {
            continue;
        }
        if let Some(epsilon) =
            certify_storage_growth(std::slice::from_ref(old), std::slice::from_ref(new))?
        {
            joint = joint.max(epsilon);
            continue;
        }
        let contact = block / 2;
        let stiffness = block < 2 * contacts && block % 2 == 1;
        let Some(u) = held.and_then(|held| held.get(contact)).filter(|_| stiffness) else {
            return Ok(None);
        };
        let energy = |form: &ExactRatMatrix| -> Result<Rat, HnnError> {
            Ok(u.iter().zip(form.apply(u)?).fold(Rat::zero(), |sum, (a, b)| sum + a * b))
        };
        let (was, now) = (energy(old)?, energy(new)?);
        let epsilon = if now <= was {
            Rat::zero()
        } else if was.is_zero() {
            return Ok(None);
        } else {
            let need = &now / &was - Rat::one();
            match growth_candidates().into_iter().find(|candidate| candidate >= &need) {
                Some(candidate) => candidate,
                None => return Ok(None),
            }
        };
        joint = joint.max(epsilon);
        on_state.push(contact);
    }
    Ok(Some((joint, on_state)))
}

// -------------------------------------------------------------------------------------------
// the continuing state

/// [definition; agent-inferred, September 30, completed October 4; step 1b's pin §13.6 and the
/// reception carry §9] **The complete continuing state**: the constitution's learned material whole,
/// which every later move reads, and nothing it does not. Retention is the future-sufficient quotient
/// of the constitution, never a record of what moved it, so the state is the moved material itself:
///
/// - every ring's learned material ([`LearnedRing`]): its standing, its element (the passive map,
///   the contrast's normal law, the slices) with their statistics, its source port's normal law
///   whole (the map `E`, the carried Gram `H`, the solved chart `X̂` with its lattice, support and
///   certificate, and the carried remainders) with its pair ports and the navigator's transport
///   modulus `ρ`, its receiving map's normal law whole with its located prior's pair and its phase
///   statistics, its landmark
///   tree's executed standing, its population's reading, and its resonator's declared gains with their
///   statistics;
/// - every contact's channel factors `c`, `b`, `F` and their statistics;
/// - every locus's lattice (a rebase moves it), the factor families' carried remainders, every
///   locus's deposit clock, the released loci, the commit counter and the committed storage
///   growth's product.
///
/// What it does not carry is the declared material (the field's lattices aside): the junctions and
/// conductances, the admittances and the hop, the grain, the lock chart, the fixed nodes, each
/// receiving map's founding member, the tree's law, the population's priors, the resonator's base
/// forms and pump, the boosts and the surfaces. Its identity ([`Constitution::material_identity`])
/// is exactly that part: a declared-material compatibility fingerprint, not an occurrence's identity. A
/// state restores onto any opening of the same declared material whatever its learned founding, and is
/// refused onto another.
///
/// Its consumer: [`Constitution::continued`] restores it onto the declared opening. The restored
/// constitution's represented values equal the saved ones, so one move from it equals, in its represented
/// state and under the declared law and inputs, the same move continued without a checkpoint, exactly (the
/// owner's tests over successive receptions). [definition; Brandon, October 11: "Never the same, ever"] The
/// restore is a new occurrence of a construction with equal represented values; it never recovers the
/// original physical interior, and its saved clock coordinates do not make it the earlier occurrence (the
/// library endgame record §3h). A remount of `E` and `ρ` alone
/// ([`Constitution::with_ports`] and [`Constitution::with_transport`]) rebuilds the normal law from
/// its prior, losing the Gram, the chart, the remainders, the clock and everything else that moved:
/// it is partial, and every reader of one says so.
///
/// The text ([`ContinuingState::to_text`]) opens with the source ring's port rows and its modulus in
/// the form the harness's partial remount reads (`E rows cols`, the rows, `rho ρ`), so a checkpoint
/// is also a partial remount's input; the rest follows it line by line, every value exact.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContinuingState {
    /// The source ring whose port heads the text.
    ring: usize,
    rings: Vec<LearnedRing>,
    contacts: Vec<LearnedContact>,
    lattices: BTreeMap<Locus, Lattice>,
    carries: Carries,
    clocks: BTreeMap<Locus, u64>,
    released: BTreeSet<Locus>,
    commit: u64,
    storage_product: Rat,
    /// The identity of the declared material the state continues
    /// ([`Constitution::material_identity`]).
    material: u128,
    /// [definition; agent-inferred, October 3; the reception carry §2.4] The reception's carried
    /// end ([`ReceptionCarry`]: the change at its last crossing and the field's elapsed ticks), where the state was
    /// written under the carry; `None` at rest (`A = I`, and every state written before the carry).
    /// It is resident motion, not constitution: [`Constitution::continued`] does not read it, and
    /// its consumer mounts it beside the restored constitution
    /// ([`crate::hnn::reference::Reference::mount_carried`]).
    carry: Option<ReceptionCarry>,
    /// [definition; agent-inferred, October 4; the reception carry §10] The resident's passage
    /// between two windows, as its owner writes it (`crate::hnn::reference`'s `passage` module):
    /// the lift point, the open moment, the aeon in progress, the first law's balance, the charts,
    /// the address register and the admitted ranks. `None` where the state was taken from a
    /// constitution alone. It is resident motion, read on the field by its consumer
    /// ([`crate::hnn::reference::Reference::mount_continued`]); here its lines are carried inside
    /// the check.
    passage: Option<String>,
}

/// [definition; agent-inferred, October 4; the reception carry §9] **A ring's learned material**:
/// every field of its material a deposit, a lock, a move, a rebase or the collapse writes, and none
/// it declares.
#[derive(Clone, Debug, PartialEq, Eq)]
struct LearnedRing {
    standing: Vec<Rat>,
    standing_scale: Rat,
    passive: ExactRatMatrix,
    passive_scale: Rat,
    contrast: NormalLaw,
    slices: Vec<(Vec<Rat>, Vec<Rat>)>,
    slice_scale: Rat,
    source: Option<NormalLaw>,
    transport: Rat,
    pairs: Vec<PairPort>,
    pair_scale: Rat,
    receiving: Option<NormalLaw>,
    tree: Option<TreeStanding>,
    population: Option<PortReading>,
    /// The resonator's declared gains (`None` once released).
    resonator: Option<Vec<Rat>>,
    resonator_scales: Vec<Rat>,
}

/// [definition; agent-inferred, October 4; the reception carry §9] **A contact's learned material**:
/// its channel factors and their statistics (its boost and surface are declared).
#[derive(Clone, Debug, PartialEq, Eq)]
struct LearnedContact {
    storage: ExactRatMatrix,
    stiffness: ExactRatMatrix,
    dissipation: ExactRatMatrix,
    scales: [Rat; 3],
}

fn same_shape(a: &ExactRatMatrix, b: &ExactRatMatrix) -> bool {
    (a.rows(), a.columns()) == (b.rows(), b.columns())
}

fn same_law_shape(a: &NormalLaw, b: &NormalLaw) -> bool {
    same_shape(&a.map, &b.map) && a.gram.len() == b.gram.len()
}

fn widths(family: &[Vec<Rat>]) -> Vec<usize> {
    family.iter().map(Vec::len).collect()
}

fn same_pair_shape(a: &PairPort, b: &PairPort) -> bool {
    widths(a.outputs()) == widths(b.outputs())
        && widths(a.current_reads()) == widths(b.current_reads())
        && widths(a.earlier_reads()) == widths(b.earlier_reads())
}

fn zero_family(family: &[Vec<Rat>]) -> Vec<Vec<Rat>> {
    family.iter().map(|x| vec![Rat::zero(); x.len()]).collect()
}

impl LearnedRing {
    fn of(material: &RingMaterial) -> Self {
        Self {
            standing: material.standing.clone(),
            standing_scale: material.standing_scale.clone(),
            passive: material.passive.clone(),
            passive_scale: material.passive_scale.clone(),
            contrast: material.contrast.clone(),
            slices: material.slices.clone(),
            slice_scale: material.slice_scale.clone(),
            source: material.source.clone(),
            transport: material.transport.clone(),
            pairs: material
                .pairs
                .iter()
                .map(|(_, pair)| pair.clone())
                .collect(),
            pair_scale: material.pair_scale.clone(),
            receiving: material.receiving.clone(),
            tree: material.tree.as_ref().map(Landmarks::standing),
            population: material.population.as_ref().map(PortPopulation::reading),
            resonator: material
                .resonator
                .as_ref()
                .map(|resonator| resonator.gains().clone()),
            resonator_scales: material.resonator_scales.clone(),
        }
    }

    /// **Place the learned material on a declared ring's material** (the transport aside, which
    /// [`Constitution::continued`] places on the restored lattice): refused where any part has
    /// another shape than the declared one, the receiving map another founding member, or the tree,
    /// the population or the resonator is present on one side only.
    fn place(&self, material: &mut RingMaterial) -> Result<(), HnnError> {
        let refuse = |what: &'static str| HnnError::ContinuingState { what };
        let mismatched = self.standing.len() != material.standing.len()
            || !same_shape(&self.passive, &material.passive)
            || !same_law_shape(&self.contrast, &material.contrast)
            || self.slices.len() != material.slices.len()
            || self
                .slices
                .iter()
                .zip(&material.slices)
                .any(|((u, v), (du, dv))| u.len() != du.len() || v.len() != dv.len())
            || self.pairs.len() != material.pairs.len()
            || self
                .pairs
                .iter()
                .zip(&material.pairs)
                .any(|(pair, (_, declared))| !same_pair_shape(pair, declared))
            || match (&self.source, &material.source) {
                (None, None) => false,
                (Some(saved), Some(declared)) => !same_law_shape(saved, declared),
                _ => true,
            }
            || match (&self.receiving, &material.receiving) {
                (None, None) => false,
                (Some(saved), Some(declared)) => {
                    !same_law_shape(saved, declared)
                        || saved.receiving_prior() != declared.receiving_prior()
                        || saved.phase.is_some() != declared.phase.is_some()
                        || saved.carrier() != declared.carrier()
                }
                _ => true,
            }
            || self.tree.is_some() != material.tree.is_some()
            || self.population.is_some() != material.population.is_some()
            || match (&self.resonator, &material.resonator) {
                (Some(gains), Some(law)) => gains.len() != law.gain_count(),
                (None, None) => false,
                _ => true,
            }
            || self.resonator_scales.len() != material.resonator_scales.len()
            || self
                .resonator_scales
                .iter()
                .any(|scale| scale.is_negative());
        if mismatched {
            return Err(refuse(
                "a ring's saved material off its declared shape or founding",
            ));
        }
        let tree = match (&self.tree, &material.tree) {
            (Some(standing), Some(tree)) => Some(
                tree.with_standing(standing)
                    .map_err(|_| refuse("a saved landmark tree off its declared law"))?,
            ),
            _ => None,
        };
        let population = match (&self.population, &material.population) {
            (Some(reading), Some(population)) => Some(
                population
                    .with_reading(reading)
                    .map_err(|_| refuse("a saved population off its declaration"))?,
            ),
            _ => None,
        };
        let resonator = match (&self.resonator, &material.resonator) {
            (Some(gains), Some(resonator)) => Some(resonator.with_gains(gains.clone())?),
            _ => None,
        };
        material.standing = self.standing.clone();
        material.standing_scale = self.standing_scale.clone();
        material.passive = self.passive.clone();
        material.passive_scale = self.passive_scale.clone();
        material.contrast = self.contrast.clone();
        material.slices = self.slices.clone();
        material.slice_scale = self.slice_scale.clone();
        material.source = self.source.clone();
        for ((_, pair), saved) in material.pairs.iter_mut().zip(&self.pairs) {
            *pair = saved.clone();
        }
        material.pair_scale = self.pair_scale.clone();
        material.receiving = self.receiving.clone();
        material.tree = tree;
        material.population = population;
        material.resonator = resonator;
        material.resonator_scales = self.resonator_scales.clone();
        Ok(())
    }
}

impl LearnedContact {
    fn of(material: &ContactMaterial) -> Self {
        Self {
            storage: material.storage.clone(),
            stiffness: material.stiffness.clone(),
            dissipation: material.dissipation.clone(),
            scales: material.scales.clone(),
        }
    }

    fn place(&self, material: &mut ContactMaterial) -> Result<(), HnnError> {
        if !same_shape(&self.storage, &material.storage)
            || !same_shape(&self.stiffness, &material.stiffness)
            || !same_shape(&self.dissipation, &material.dissipation)
        {
            return Err(HnnError::ContinuingState {
                what: "a contact's saved channel off its declared shape",
            });
        }
        material.storage = self.storage.clone();
        material.stiffness = self.stiffness.clone();
        material.dissipation = self.dissipation.clone();
        material.scales = self.scales.clone();
        Ok(())
    }
}

impl RingMaterial {
    /// **The ring's learned material at its canonical founding** (the identity's blank): every
    /// learned value zero, no source law and the unit modulus, the receiving law founded under its
    /// declared member, the tree and the population at their founding, the resonator at unit gains.
    /// The declared material is left as it is.
    fn blank(&mut self) {
        let zero = Rat::zero();
        self.standing = vec![zero.clone(); self.standing.len()];
        self.standing_scale = zero.clone();
        self.passive = self.passive.scaled(&zero);
        self.passive_scale = zero.clone();
        self.contrast = NormalLaw::with_prior(self.contrast.map.scaled(&zero));
        self.slices = self
            .slices
            .iter()
            .map(|(u, v)| (vec![zero.clone(); u.len()], vec![zero.clone(); v.len()]))
            .collect();
        self.slice_scale = zero.clone();
        self.source = None;
        self.transport = Rat::one();
        for (_, pair) in &mut self.pairs {
            if let Ok(blank) = PairPort::new(
                zero_family(pair.outputs()),
                zero_family(pair.current_reads()),
                zero_family(pair.earlier_reads()),
            ) {
                *pair = blank;
            }
        }
        self.pair_scale = zero.clone();
        // A moved prior or a grown pair leaves the identity, the founding member stays in it.
        if let Some(law) = &self.receiving {
            let prior = law.receiving_prior().unwrap_or(0);
            self.receiving = Some(NormalLaw::with_receiving_prior(
                law.map.scaled(&zero),
                prior,
            ));
        }
        self.tree = self.tree.as_ref().map(Landmarks::founding);
        self.population = self.population.as_ref().map(PortPopulation::founding);
        self.resonator = self.resonator.as_ref().and_then(|resonator| {
            resonator
                .with_gains(vec![Rat::one(); resonator.gain_count()])
                .ok()
        });
        self.resonator_scales.fill(zero.clone());
    }
}

impl ContactMaterial {
    /// The contact's learned material at its canonical founding: its factors and statistics zero.
    fn blank(&mut self) {
        let zero = Rat::zero();
        self.storage = self.storage.scaled(&zero);
        self.stiffness = self.stiffness.scaled(&zero);
        self.dissipation = self.dissipation.scaled(&zero);
        self.scales = std::array::from_fn(|_| zero.clone());
    }
}

/// [definition; agent-inferred, October 3] **A text's residue**: its bytes read as one base-256
/// integer, reduced modulo the Mersenne prime `p = 2^127 − 1`. Two texts of the same length that
/// differ in one byte by `δ` at place `k` differ by `δ·256^k`, and `p` is prime and larger than
/// `|δ| < 256` and coprime to 256, so their residues differ: every single-byte change is caught
/// exactly. A length change is caught by carrying the length beside it. The modulus is the largest
/// prime below the ring words' `2^128` (`ℤ/2^128`), so the residue fits one word.
pub fn text_residue(text: &str) -> u128 {
    let p: u128 = (1 << 127) - 1;
    let mut residue: u128 = 0;
    for &byte in text.as_bytes() {
        for _ in 0..8 {
            residue <<= 1;
            if residue >= p {
                residue -= p;
            }
        }
        residue += u128::from(byte);
        if residue >= p {
            residue -= p;
        }
    }
    residue
}

impl Constitution {
    /// **The complete continuing state** ([`ContinuingState`]) headed by ring `g`'s source port:
    /// refused off a source ring, and complete wherever the constitution has moved.
    pub fn continuing_state(&self, ring: usize) -> Result<ContinuingState, HnnError> {
        if self.rings.iter().filter_map(|r| r.receiving.as_ref()).any(|law|
            law.carrier() == crate::hnn::receiving::ReceivingCarrier::SourceObserver)
        {
            return Err(HnnError::Unadmitted {
                reason: "the source observer's producing view and save/restore square are not admitted",
            });
        }
        if self
            .rings
            .get(ring)
            .and_then(|material| material.source.as_ref())
            .is_none()
        {
            return Err(HnnError::MissingSourcePort { ring });
        }
        Ok(ContinuingState {
            ring,
            rings: self.rings.iter().map(LearnedRing::of).collect(),
            contacts: self.contacts.iter().map(LearnedContact::of).collect(),
            lattices: self.lattices.clone(),
            carries: self.carries.clone(),
            clocks: self.clocks.clone(),
            released: self.released.clone(),
            commit: self.commit,
            storage_product: self.storage_product.clone(),
            material: self.material_identity(),
            carry: None,
            passage: None,
        })
    }

    /// [definition; agent-inferred, October 3, completed October 4] **The identity of the declared
    /// material a continuing state continues**: the residue ([`text_residue`]) of this
    /// constitution's exact written form (its derived `Debug`, every value exact) with everything a
    /// continuing state carries set to its canonical founding ([`RingMaterial::blank`]): every
    /// learned value zero, no source law and the unit modulus, each receiving law founded under its
    /// declared member, the trees and populations at their founding, the resonators at unit gains,
    /// no lattice, remainder or clock, commit zero and storage product one. The released loci stay
    /// in it: [`Constitution::continued`] releases the opening's before it reads the identity. Any
    /// move leaves it unchanged, so a state and the declared opening it continues share it, and a
    /// state written against another declared material (another field, declaration or founding
    /// member) is refused. This layout fingerprint remains the current identity. The sole legacy
    /// exception in `continued` reconstructs the pre-receiving-release fingerprint of the SAME
    /// canonical material and admits only saved Exact laws with no release declaration.
    pub fn material_identity(&self) -> u128 {
        text_residue(&format!("{:?}", self.identity_material()))
    }

    fn identity_material(&self) -> Self {
        let mut material = self.clone();
        for ring in &mut material.rings {
            ring.blank();
        }
        for contact in &mut material.contacts {
            contact.blank();
        }
        material.lattices.clear();
        material.carries.clear();
        material.clocks.clear();
        material.commit = 0;
        material.storage_product = Rat::one();
        material
    }

    /// The precise layout delta from bc08348's opening identity is one empty
    /// `NormalLaw::receiving_release` field. It is NOT declared material. Recreate
    /// only that historical fingerprint, from this opening's complete canonical
    /// material, with structural/count checks. No saved value or identity is
    /// rewritten, and no other old layout is accepted by this compatibility law.
    fn pre_receiving_release_material_identity(&self) -> Option<u128> {
        let material = self.identity_material();
        let mut expected = 0usize;
        for ring in &material.rings {
            for law in std::iter::once(&ring.contrast)
                .chain(ring.source.iter())
                .chain(ring.receiving.iter())
            {
                if law.receiving_release.is_some() {
                    return None;
                }
                expected = expected.checked_add(1)?;
            }
        }
        let text = format!("{material:?}");
        const INSERTED: &str = ", receiving_release: None, carrier: ";
        if text.matches("NormalLaw {").count() != expected
            || text.matches(INSERTED).count() != expected
        {
            return None;
        }
        let legacy = text.replace(INSERTED, ", carrier: ");
        // A future field/layout change must not broaden this one-field adapter.
        if legacy.contains("receiving_release:") {
            return None;
        }
        Some(text_residue(&legacy))
    }

    /// Whether this constitution declares a locus (its ring or contact exists).
    fn declares(&self, locus: &Locus) -> bool {
        match *locus {
            Locus::Element(g)
            | Locus::Junction(g)
            | Locus::SourcePort(g)
            | Locus::Standing(g)
            | Locus::Resonator(g)
            | Locus::ReceivingMap(g) => g < self.rings.len(),
            Locus::Channel(a) | Locus::Conductance(a) => a < self.contacts.len(),
        }
    }

    /// **The constitution continued from a checkpoint** ([`ContinuingState`]): this constitution,
    /// which must be a declared opening (no locus moved, none released, no factor remainder:
    /// refused, typed, otherwise), with the state's released loci released, its identity checked
    /// against the state's, and the state's learned material, lattices, remainders, clocks, commit
    /// and storage product placed on it, every part of its declared shape and every entry on its
    /// locus's lattice.
    pub fn continued(mut self, state: &ContinuingState) -> Result<Self, HnnError> {
        let refuse = |what: &'static str| HnnError::ContinuingState { what };
        if self
            .rings
            .get(state.ring)
            .and_then(|material| material.source.as_ref())
            .is_none()
        {
            return Err(HnnError::MissingSourcePort { ring: state.ring });
        }
        if !self.clocks.is_empty()
            || !self.released.is_empty()
            || self.carries.values().any(|carry| !carry.0.is_empty())
        {
            return Err(refuse(
                "the constitution it is restored onto is not the declared opening",
            ));
        }
        if self.rings.len() != state.rings.len() || self.contacts.len() != state.contacts.len() {
            return Err(refuse(
                "the state continues another opening's material (its rings or contacts)",
            ));
        }
        if !state
            .released
            .iter()
            .chain(state.clocks.keys())
            .chain(state.carries.keys().map(|(locus, _)| locus))
            .all(|locus| self.declares(locus))
            || !state.lattices.keys().eq(self.lattices.keys())
        {
            return Err(refuse(
                "the state continues another opening's material (its loci)",
            ));
        }
        self.release(&state.released)?;
        let exact_legacy = state.rings.iter().all(|ring| {
            std::iter::once(&ring.contrast)
                .chain(ring.source.iter())
                .chain(ring.receiving.iter())
                .all(|law| law.receiving_release.is_none())
        });
        let compatible = self.material_identity() == state.material
            || (exact_legacy
                && self.pre_receiving_release_material_identity() == Some(state.material));
        if !compatible {
            return Err(refuse("the state continues another opening's material"));
        }
        for (material, saved) in self.rings.iter_mut().zip(&state.rings) {
            saved.place(material)?;
        }
        for (material, saved) in self.contacts.iter_mut().zip(&state.contacts) {
            saved.place(material)?;
        }
        self.lattices = state.lattices.clone();
        for (g, saved) in state.rings.iter().enumerate() {
            if self.rings[g].source.is_some() {
                self = self.transported(g, saved.transport.clone())?;
            } else if !saved.transport.is_one() {
                return Err(refuse("a transport modulus off a source ring"));
            }
        }
        for ((locus, carrier), carry) in &state.carries {
            if let Carrier::Resonator(family) | Carrier::ResonatorScale(family) = carrier {
                let Locus::Resonator(ring) = locus else {
                    return Err(refuse("a resonator remainder outside its locus"));
                };
                if *family >= self.rings[*ring].resonator_scales.len()
                    || carry.0.keys().any(|entry| *entry != 0)
                    || self.released.contains(locus)
                {
                    return Err(refuse("a remainder outside its declared resonator family"));
                }
            }
        }
        self.carries = state.carries.clone();
        self.clocks = state.clocks.clone();
        self.commit = state.commit;
        self.storage_product = state.storage_product.clone();
        // Normal-law parsing knows shape/mesh; the complete continuation also
        // binds each bound to its actual restored locus clock before exposure.
        for ring in 0..self.rings.len() {
            if self.rings[ring].receiving.as_ref().is_some_and(|law|law.receiving_release.is_some()) {
                self.receiving_map_release(ring)?;
            }
        }
        if !self.on_lattice() {
            return Err(refuse("the state's material off its loci's lattices"));
        }
        Ok(self)
    }
}

/// A locus as text: its kind and index.
fn write_locus(locus: &Locus) -> String {
    let (kind, index) = match *locus {
        Locus::Element(g) => ("element", g),
        Locus::Junction(g) => ("junction", g),
        Locus::Channel(a) => ("channel", a),
        Locus::Conductance(a) => ("conductance", a),
        Locus::SourcePort(g) => ("source", g),
        Locus::Standing(g) => ("standing", g),
        Locus::Resonator(g) => ("resonator", g),
        Locus::ReceivingMap(g) => ("receiving", g),
    };
    format!("{kind} {index}")
}

/// A locus read from its kind and index ([`write_locus`]).
fn read_locus(kind: &str, index: &str) -> Result<Locus, HnnError> {
    let index: usize = index.parse().map_err(|_| HnnError::ContinuingState {
        what: "a locus's index",
    })?;
    Ok(match kind {
        "element" => Locus::Element(index),
        "junction" => Locus::Junction(index),
        "channel" => Locus::Channel(index),
        "conductance" => Locus::Conductance(index),
        "source" => Locus::SourcePort(index),
        "standing" => Locus::Standing(index),
        "resonator" => Locus::Resonator(index),
        "receiving" => Locus::ReceivingMap(index),
        _ => return refuse("a locus's kind"),
    })
}

/// A carrier as its words.
fn write_carrier(carrier: &Carrier) -> String {
    match *carrier {
        Carrier::Map => "map".into(),
        Carrier::Gram => "gram".into(),
        Carrier::Passive => "passive".into(),
        Carrier::PassiveScale => "passive-scale".into(),
        Carrier::Slices => "slices".into(),
        Carrier::SliceScale => "slice-scale".into(),
        Carrier::Standing => "standing".into(),
        Carrier::StandingScale => "standing-scale".into(),
        Carrier::Resonator(i) => format!("resonator {i}"),
        Carrier::ResonatorScale(i) => format!("resonator-scale {i}"),
        Carrier::Pair { offset, family } => format!("pair {offset} {family}"),
        Carrier::PairScale => "pair-scale".into(),
        Carrier::Factor(i) => format!("factor {i}"),
        Carrier::FactorScale(i) => format!("factor-scale {i}"),
    }
}

/// A carrier read from its words ([`write_carrier`]).
fn read_carrier(words: &[&str]) -> Result<Carrier, HnnError> {
    let index = |word: &str| -> Result<usize, HnnError> {
        word.parse().map_err(|_| HnnError::ContinuingState {
            what: "a carrier's index",
        })
    };
    Ok(match words {
        ["map"] => Carrier::Map,
        ["gram"] => Carrier::Gram,
        ["passive"] => Carrier::Passive,
        ["passive-scale"] => Carrier::PassiveScale,
        ["slices"] => Carrier::Slices,
        ["slice-scale"] => Carrier::SliceScale,
        ["standing"] => Carrier::Standing,
        ["standing-scale"] => Carrier::StandingScale,
        ["resonator", i] => Carrier::Resonator(index(i)?),
        ["resonator-scale", i] => Carrier::ResonatorScale(index(i)?),
        ["pair", offset, family] => Carrier::Pair {
            offset: index(offset)?,
            family: index(family)?,
        },
        ["pair-scale"] => Carrier::PairScale,
        ["factor", i] => Carrier::Factor(index(i)?),
        ["factor-scale", i] => Carrier::FactorScale(index(i)?),
        _ => return refuse("a carrier"),
    })
}

/// Exact values on one line.
fn write_values<'v>(s: &mut String, values: impl Iterator<Item = &'v Rat>) {
    *s += &values
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join(" ");
    s.push('\n');
}

/// One keyed line of exact values: `key v₀ v₁ …`.
fn write_keyed<'v>(s: &mut String, key: &str, values: impl Iterator<Item = &'v Rat>) {
    *s += key;
    for value in values {
        *s += &format!(" {value}");
    }
    s.push('\n');
}

/// A matrix with its head `key rows cols` and its rows.
fn write_matrix(s: &mut String, key: &str, map: &ExactRatMatrix) {
    *s += &format!("{key} {} {}\n", map.rows(), map.columns());
    write_rows(s, map);
}

/// A matrix read from its head `key rows cols` and its rows ([`write_matrix`]).
fn read_matrix(
    lines: &mut std::str::Lines<'_>,
    key: &str,
    what: &'static str,
) -> Result<ExactRatMatrix, HnnError> {
    let shape = head(next(lines, what)?, key, what)?;
    read_rows(lines, &shape, what)
}

/// A normal law with its map head `key rows cols`, or `key none`.
fn write_optional_law(s: &mut String, key: &str, law: Option<&NormalLaw>) {
    match law {
        Some(law) => {
            write_matrix(s, key, &law.map);
            write_law(s, law);
        }
        None => *s += &format!("{key} none\n"),
    }
}

/// A normal law read from its map head, or none ([`write_optional_law`]).
fn read_optional_law(
    lines: &mut std::str::Lines<'_>,
    key: &str,
    what: &'static str,
) -> Result<Option<NormalLaw>, HnnError> {
    let shape = head(next(lines, what)?, key, what)?;
    if shape.first().map(String::as_str) == Some("none") {
        return Ok(None);
    }
    let map = read_rows(lines, &shape, what)?;
    Ok(Some(read_law(lines, map)?))
}

/// Exact values of a keyed line, `count` of them ([`write_keyed`]).
fn read_keyed(
    line: &str,
    key: &str,
    count: usize,
    what: &'static str,
) -> Result<Vec<Rat>, HnnError> {
    let values = rats(
        line.strip_prefix(key)
            .ok_or(HnnError::ContinuingState { what })?,
        what,
    )?;
    if values.len() != count {
        return refuse(what);
    }
    Ok(values)
}

impl LearnedRing {
    /// The ring's learned material as text ([`ContinuingState::to_text`]); its source law is
    /// written `source state` on the state's own ring (the text's head carries it).
    fn write(&self, s: &mut String, head: bool) {
        *s += &format!("standing {}\n", self.standing.len());
        write_values(s, self.standing.iter());
        write_keyed(s, "standing-scale", [&self.standing_scale].into_iter());
        write_matrix(s, "passive", &self.passive);
        write_keyed(s, "passive-scale", [&self.passive_scale].into_iter());
        write_matrix(s, "contrast", &self.contrast.map);
        write_law(s, &self.contrast);
        *s += &format!("slices {}\n", self.slices.len());
        for (u, v) in &self.slices {
            write_values(s, u.iter());
            write_values(s, v.iter());
        }
        write_keyed(s, "slice-scale", [&self.slice_scale].into_iter());
        if head {
            *s += "source state\n";
        } else {
            write_optional_law(s, "source", self.source.as_ref());
        }
        write_keyed(s, "transport", [&self.transport].into_iter());
        *s += &format!("pairs {}\n", self.pairs.len());
        for pair in &self.pairs {
            for family in [pair.outputs(), pair.current_reads(), pair.earlier_reads()] {
                *s += &format!("family {}\n", family.len());
                for x in family {
                    write_values(s, x.iter());
                }
            }
        }
        write_keyed(s, "pair-scale", [&self.pair_scale].into_iter());
        write_optional_law(s, "receiving", self.receiving.as_ref());
        match &self.tree {
            Some(tree) => tree.write(s),
            None => *s += "tree none\n",
        }
        match &self.population {
            Some(population) => population.write(s),
            None => *s += "population none\n",
        }
        match &self.resonator {
            Some(gains) => write_keyed(s, "resonator", gains.iter()),
            None => *s += "resonator none\n",
        }
        write_keyed(s, "resonator-scales", self.resonator_scales.iter());
    }

    /// The ring's learned material read from its text ([`LearnedRing::write`]), the head's source
    /// law placed where the text writes `source state`.
    fn read(
        lines: &mut std::str::Lines<'_>,
        head_law: &NormalLaw,
        is_head: bool,
    ) -> Result<Self, HnnError> {
        let n = number(
            head(
                next(lines, "a ring's standing")?,
                "standing",
                "a ring's standing",
            )?
            .first(),
            "a ring's standing",
        )?;
        let standing = rats(next(lines, "a ring's standing")?, "a ring's standing")?;
        if standing.len() != n {
            return refuse("a ring's standing");
        }
        let scalar = |lines: &mut std::str::Lines<'_>,
                      key: &str,
                      what: &'static str|
         -> Result<Rat, HnnError> {
            Ok(read_keyed(next(lines, what)?, key, 1, what)?.remove(0))
        };
        let standing_scale = scalar(lines, "standing-scale", "a ring's standing scale")?;
        let passive = read_matrix(lines, "passive", "a ring's passive map")?;
        let passive_scale = scalar(lines, "passive-scale", "a ring's passive scale")?;
        let contrast_map = read_matrix(lines, "contrast", "a ring's contrast")?;
        let contrast = read_law(lines, contrast_map)?;
        if contrast.phase.is_some() {
            return refuse("a contrast law (it carries no phase statistics)");
        }
        let count = number(
            head(next(lines, "a ring's slices")?, "slices", "a ring's slices")?.first(),
            "a ring's slices",
        )?;
        let mut slices = Vec::with_capacity(count);
        for _ in 0..count {
            let u = rats(next(lines, "a slice")?, "a slice")?;
            let v = rats(next(lines, "a slice")?, "a slice")?;
            slices.push((u, v));
        }
        let slice_scale = scalar(lines, "slice-scale", "a ring's slice scale")?;
        let source = if is_head {
            if next(lines, "the head's source")? != "source state" {
                return refuse("the head's source (written `source state`)");
            }
            Some(head_law.clone())
        } else {
            read_optional_law(lines, "source", "a ring's source law")?
        };
        if let Some(law) = &source {
            if law.located.is_some() || law.phase.is_some() || law.chart.scale != 0 {
                return refuse(
                    "a source law (founded at the unit prior, with no located pair or phase statistics)",
                );
            }
        }
        let transport = scalar(lines, "transport", "a ring's transport modulus")?;
        let count = number(
            head(next(lines, "a ring's pairs")?, "pairs", "a ring's pairs")?.first(),
            "a ring's pairs",
        )?;
        let mut pairs = Vec::with_capacity(count);
        for _ in 0..count {
            let mut families = Vec::with_capacity(3);
            for _ in 0..3 {
                let m = number(
                    head(next(lines, "a pair's family")?, "family", "a pair's family")?.first(),
                    "a pair's family",
                )?;
                families.push(
                    (0..m)
                        .map(|_| rats(next(lines, "a pair's member")?, "a pair's member"))
                        .collect::<Result<Vec<_>, _>>()?,
                );
            }
            let earlier = families.pop().expect("three families");
            let current = families.pop().expect("three families");
            let outputs = families.pop().expect("three families");
            pairs.push(PairPort::new(outputs, current, earlier)?);
        }
        let pair_scale = scalar(lines, "pair-scale", "a ring's pair scale")?;
        let receiving = read_optional_law(lines, "receiving", "a ring's receiving law")?;
        let tree = if lines.clone().next() == Some("tree none") {
            lines.next();
            None
        } else {
            Some(TreeStanding::read(lines).map_err(|what| HnnError::ContinuingState { what })?)
        };
        let population = if lines.clone().next() == Some("population none") {
            lines.next();
            None
        } else {
            Some(PortReading::read(lines).map_err(|what| HnnError::ContinuingState { what })?)
        };
        let line = next(lines, "a ring's resonator")?;
        let resonator = if line == "resonator none" {
            None
        } else {
            let count = line.split_whitespace().count().saturating_sub(1);
            if !matches!(count, 4 | 5) {
                return refuse("a ring's declared resonator gain family (four or five)");
            }
            Some(read_keyed(
                line,
                "resonator",
                count,
                "a ring's resonator gains",
            )?)
        };
        let line = next(lines, "a ring's resonator scales")?;
        let count = line.split_whitespace().count().saturating_sub(1);
        // Released material keeps its declared family count; placement checks it against the
        // opening. An undeclared resonator has no gain scales.
        if !matches!(count, 0 | 4 | 5)
            || resonator.as_ref().is_some_and(|gains| gains.len() != count)
        {
            return refuse("a ring's scales off its declared resonator gain family");
        }
        let scales = read_keyed(line, "resonator-scales", count, "a ring's resonator scales")?;
        Ok(Self {
            standing,
            standing_scale,
            passive,
            passive_scale,
            contrast,
            slices,
            slice_scale,
            source,
            transport,
            pairs,
            pair_scale,
            receiving,
            tree,
            population,
            resonator,
            resonator_scales: scales,
        })
    }
}

impl ContinuingState {
    /// The source ring whose port heads the state.
    pub fn ring(&self) -> usize {
        self.ring
    }

    /// The head's source law (the constructors admit a state only on a source ring).
    fn head_law(&self) -> &NormalLaw {
        self.rings[self.ring]
            .source
            .as_ref()
            .expect("a continuing state is headed by a source ring")
    }

    /// `E`.
    pub fn port(&self) -> &ExactRatMatrix {
        &self.head_law().map
    }

    /// `ρ`.
    pub fn transport(&self) -> &Rat {
        &self.rings[self.ring].transport
    }

    /// The source port's deposit clock.
    pub fn clock(&self) -> u64 {
        self.clocks
            .get(&Locus::SourcePort(self.ring))
            .copied()
            .unwrap_or(0)
    }

    /// [definition; agent-inferred, October 3; the reception carry §2.4] The reception's carried
    /// end, `None` at rest.
    pub fn carry(&self) -> Option<&ReceptionCarry> {
        self.carry.as_ref()
    }

    /// The state with the reception's carried end beside it (`None` at rest), written inside the
    /// state's check.
    pub fn with_carry(self, carry: Option<ReceptionCarry>) -> Self {
        Self { carry, ..self }
    }

    /// The resident's passage, as its owner wrote it; `None` for a constitution's state alone.
    pub fn passage(&self) -> Option<&str> {
        self.passage.as_deref()
    }

    /// The state with the resident's passage beside it, written inside the state's check.
    pub fn with_passage(self, passage: Option<String>) -> Self {
        Self { passage, ..self }
    }

    /// **The state as text**, every value exact (the type's header): `E rows cols`, the rows,
    /// `rho ρ`, then `state g` and the head's source law's parts ([`write_law`]); `rings n contacts
    /// k`, each ring as `ring h` with its learned material ([`LearnedRing::write`]), each contact as
    /// `contact a` with its factors and `scales`; `lattices n` with `locus exponent` lines; `carries
    /// n` with `locus carrier count` heads and their `index value` lines; `clocks n` with `locus
    /// clock` lines; `released n` with a locus a line; the reception's carried end where one is
    /// carried ([`ReceptionCarry::write`], absent at rest); `passage n` with the resident's
    /// passage in its `n` lines, where one is carried
    /// ([`crate::hnn::reference::Resident::continuing_state`]); `commit c`, `storage-product p`,
    /// `material m` (the identity of the declared material it continues), `check n r` (the byte
    /// length and residue of every line before it, [`text_residue`]), `end`.
    pub fn to_text(&self) -> String {
        let law = self.head_law();
        let mut s = String::new();
        write_matrix(&mut s, "E", &law.map);
        s += &format!("rho {}\n", self.transport());
        s += &format!("state {}\n", self.ring);
        write_law(&mut s, law);
        s += &format!(
            "rings {} contacts {}\n",
            self.rings.len(),
            self.contacts.len()
        );
        for (h, ring) in self.rings.iter().enumerate() {
            s += &format!("ring {h}\n");
            ring.write(&mut s, h == self.ring);
        }
        for (a, contact) in self.contacts.iter().enumerate() {
            s += &format!("contact {a}\n");
            write_matrix(&mut s, "storage", &contact.storage);
            write_matrix(&mut s, "stiffness", &contact.stiffness);
            write_matrix(&mut s, "dissipation", &contact.dissipation);
            write_keyed(&mut s, "scales", contact.scales.iter());
        }
        s += &format!("lattices {}\n", self.lattices.len());
        for (locus, lattice) in &self.lattices {
            s += &format!("{} {}\n", write_locus(locus), lattice.exponent);
        }
        s += &format!("carries {}\n", self.carries.len());
        for ((locus, carrier), carry) in &self.carries {
            s += &format!(
                "{} {} {}\n",
                write_locus(locus),
                write_carrier(carrier),
                carry.0.len()
            );
            for (index, value) in &carry.0 {
                s += &format!("{index} {value}\n");
            }
        }
        s += &format!("clocks {}\n", self.clocks.len());
        for (locus, clock) in &self.clocks {
            s += &format!("{} {clock}\n", write_locus(locus));
        }
        s += &format!("released {}\n", self.released.len());
        for locus in &self.released {
            s += &format!("{}\n", write_locus(locus));
        }
        if let Some(carry) = &self.carry {
            carry.write(&mut s);
        }
        if let Some(passage) = &self.passage {
            s += &format!("passage {}\n", passage.lines().count());
            s += passage;
        }
        s += &format!("commit {}\n", self.commit);
        s += &format!("storage-product {}\n", self.storage_product);
        s += &format!("material {}\n", self.material);
        s += &format!("check {} {}\n", s.len(), text_residue(&s));
        s += "end\n";
        s
    }

    /// [definition; agent-inferred, October 3] **A state's text stamped with a declared opening's
    /// identity**: its lines through `storage-product`, then `material` (the opening's
    /// [`Constitution::material_identity`]), `check` and `end`, as [`ContinuingState::to_text`]
    /// writes them. Only what follows `storage-product` may be replaced: `end` alone (a state
    /// written before the identity) or an earlier stamp (a state written under an earlier layout);
    /// anything else is refused. The stamp authenticates nothing by itself: its caller has
    /// authenticated the text's bytes (the notebook's manifest of earlier states), and
    /// [`ContinuingState::from_text`] then reads the stamped text whole.
    pub fn stamped(text: &str, opening: &Constitution) -> Result<String, HnnError> {
        let refuse = |what: &'static str| HnnError::ContinuingState { what };
        let at = text
            .find("\nstorage-product ")
            .ok_or(refuse("the storage-product line"))?
            + 1;
        let through = text[at..]
            .find('\n')
            .map(|end| at + end + 1)
            .ok_or(refuse("the storage-product line"))?;
        let (body, rest) = text.split_at(through);
        let stamp = |line: &str| {
            line == "end" || line.starts_with("material ") || line.starts_with("check ")
        };
        if !rest.lines().all(stamp) || rest.lines().last() != Some("end") {
            return Err(refuse(
                "the stamp (only `end` or an earlier stamp follows the storage product)",
            ));
        }
        let mut s = body.to_string();
        s += &format!("material {}\n", opening.material_identity());
        s += &format!("check {} {}\n", s.len(), text_residue(&s));
        s += "end\n";
        Ok(s)
    }

    /// **The state read back from its text** ([`ContinuingState::to_text`]); refused, typed, on any
    /// line out of its form (a remount of `E` and `ρ` alone has no `state` line and is refused here:
    /// it is partial).
    pub fn from_text(text: &str) -> Result<Self, HnnError> {
        // The check covers every byte before its own line: a damaged state is refused whole.
        let at = text.rfind("\ncheck ").ok_or(HnnError::ContinuingState {
            what: "the check line",
        })?;
        let body = &text[..at + 1];
        // The check is verified before any line is read, so no value (a scale's `2^k` among them)
        // is formed from damaged text.
        let check: Vec<&str> = text[at + 1..]
            .lines()
            .next()
            .map(|line| line.split_whitespace().skip(1).collect())
            .unwrap_or_default();
        if check.len() != 2
            || check[0].parse::<usize>().ok() != Some(body.len())
            || check[1].parse::<u128>().ok() != Some(text_residue(body))
        {
            return refuse("the check (the state is damaged)");
        }
        let mut lines = text.lines();
        let map = read_matrix(&mut lines, "E", "the port's head")?;
        let rho = head(next(&mut lines, "the modulus")?, "rho", "the modulus")?;
        let transport =
            rho.first()
                .and_then(|x| x.parse::<Rat>().ok())
                .ok_or(HnnError::ContinuingState {
                    what: "the modulus",
                })?;
        let ring = number(
            head(
                next(&mut lines, "the state line (a partial remount has none)")?,
                "state",
                "the state line",
            )?
            .first(),
            "the state's ring",
        )?;
        let law = read_law(&mut lines, map)?;
        let counts = head(
            next(&mut lines, "the rings' head")?,
            "rings",
            "the rings' head",
        )?;
        if counts.get(1).map(String::as_str) != Some("contacts") || counts.len() != 3 {
            return refuse("the rings' head");
        }
        let (count, contacts) = (
            number(counts.first(), "the rings' count")?,
            number(counts.get(2), "the contacts' count")?,
        );
        if ring >= count {
            return refuse("the state's ring among the rings");
        }
        let mut rings = Vec::with_capacity(count);
        for h in 0..count {
            if number(
                head(next(&mut lines, "a ring's head")?, "ring", "a ring's head")?.first(),
                "a ring's head",
            )? != h
            {
                return refuse("a ring's head (in order)");
            }
            rings.push(LearnedRing::read(&mut lines, &law, h == ring)?);
        }
        if rings[ring].transport != transport {
            return refuse("the head's modulus against its ring's");
        }
        let mut learned = Vec::with_capacity(contacts);
        for a in 0..contacts {
            if number(
                head(
                    next(&mut lines, "a contact's head")?,
                    "contact",
                    "a contact's head",
                )?
                .first(),
                "a contact's head",
            )? != a
            {
                return refuse("a contact's head (in order)");
            }
            let storage = read_matrix(&mut lines, "storage", "a contact's storage")?;
            let stiffness = read_matrix(&mut lines, "stiffness", "a contact's stiffness")?;
            let dissipation = read_matrix(&mut lines, "dissipation", "a contact's dissipation")?;
            let scales = read_keyed(
                next(&mut lines, "a contact's scales")?,
                "scales",
                3,
                "a contact's scales",
            )?;
            learned.push(LearnedContact {
                storage,
                stiffness,
                dissipation,
                scales: std::array::from_fn(|i| scales[i].clone()),
            });
        }
        let count = number(
            head(
                next(&mut lines, "the lattices")?,
                "lattices",
                "the lattices",
            )?
            .first(),
            "the lattices",
        )?;
        let mut lattices = BTreeMap::new();
        for _ in 0..count {
            let words: Vec<&str> = next(&mut lines, "a lattice")?.split_whitespace().collect();
            let [kind, index, exponent] = words[..] else {
                return refuse("a lattice");
            };
            let exponent: u32 = exponent.parse().map_err(|_| HnnError::ContinuingState {
                what: "a lattice's exponent",
            })?;
            lattices.insert(read_locus(kind, index)?, Lattice::new(exponent));
        }
        let count = number(
            head(next(&mut lines, "the carries")?, "carries", "the carries")?.first(),
            "the carries",
        )?;
        let mut carries = Carries::new();
        for _ in 0..count {
            let words: Vec<&str> = next(&mut lines, "a carry's head")?
                .split_whitespace()
                .collect();
            if words.len() < 4 {
                return refuse("a carry's head");
            }
            let locus = read_locus(words[0], words[1])?;
            let carrier = read_carrier(&words[2..words.len() - 1])?;
            let entries = number(Some(&words[words.len() - 1].to_string()), "a carry's count")?;
            let mut carry = BTreeMap::new();
            for _ in 0..entries {
                let pair: Vec<&str> = next(&mut lines, "a carried remainder")?
                    .split_whitespace()
                    .collect();
                let [index, value] = pair[..] else {
                    return refuse("a carried remainder");
                };
                let index: usize = index.parse().map_err(|_| HnnError::ContinuingState {
                    what: "a remainder's index",
                })?;
                let value: Rat = value.parse().map_err(|_| HnnError::ContinuingState {
                    what: "a remainder's value",
                })?;
                if value.is_zero() {
                    return refuse("a zero remainder (never stored)");
                }
                carry.insert(index, value);
            }
            carries.insert((locus, carrier), Carry(carry));
        }
        let count = number(
            head(next(&mut lines, "the clocks")?, "clocks", "the clocks")?.first(),
            "the clocks",
        )?;
        let mut clocks = BTreeMap::new();
        for _ in 0..count {
            let words: Vec<&str> = next(&mut lines, "a clock")?.split_whitespace().collect();
            let [kind, index, clock] = words[..] else {
                return refuse("a clock");
            };
            let clock: u64 = clock
                .parse()
                .map_err(|_| HnnError::ContinuingState { what: "a clock" })?;
            clocks.insert(read_locus(kind, index)?, clock);
        }
        let count = number(
            head(
                next(&mut lines, "the released loci")?,
                "released",
                "the released loci",
            )?
            .first(),
            "the released loci",
        )?;
        let mut released = BTreeSet::new();
        for _ in 0..count {
            let words: Vec<&str> = next(&mut lines, "a released locus")?
                .split_whitespace()
                .collect();
            let [kind, index] = words[..] else {
                return refuse("a released locus");
            };
            released.insert(read_locus(kind, index)?);
        }
        // The reception's carried end, where one is carried; a state at rest goes on to its commit.
        let mut line = next(&mut lines, "the commit")?;
        let carry = if line.starts_with("carry ") {
            let carry = ReceptionCarry::read(line, &mut |what| next(&mut lines, what))?;
            line = next(&mut lines, "the commit")?;
            Some(carry)
        } else {
            None
        };
        // The resident's passage, where one was written: its lines whole, read on the field by
        // its consumer.
        let passage = if line.starts_with("passage ") {
            let count = number(head(line, "passage", "the passage")?.first(), "the passage")?;
            let mut passage = String::new();
            for _ in 0..count {
                passage += next(&mut lines, "a passage line")?;
                passage.push('\n');
            }
            line = next(&mut lines, "the commit")?;
            Some(passage)
        } else {
            None
        };
        let commit: u64 = head(line, "commit", "the commit")?
            .first()
            .and_then(|c| c.parse().ok())
            .ok_or(HnnError::ContinuingState { what: "the commit" })?;
        let mut scalar = |key: &str, what: &'static str| -> Result<String, HnnError> {
            head(next(&mut lines, what)?, key, what)?
                .into_iter()
                .next()
                .ok_or(HnnError::ContinuingState { what })
        };
        let storage_product: Rat = scalar("storage-product", "the storage product")?
            .parse()
            .map_err(|_| HnnError::ContinuingState {
                what: "the storage product",
            })?;
        let material: u128 = scalar("material", "the material identity")?
            .parse()
            .map_err(|_| HnnError::ContinuingState {
                what: "the material identity",
            })?;
        head(
            next(&mut lines, "the check line")?,
            "check",
            "the check line",
        )?;
        if next(&mut lines, "the end")?.trim() != "end" {
            return refuse("the end");
        }
        Ok(Self {
            ring,
            rings,
            contacts: learned,
            lattices,
            carries,
            clocks,
            released,
            commit,
            storage_product,
            material,
            carry,
            passage,
        })
    }
}

/// A continuing state's text refused with its reason.
fn refuse<T>(what: &'static str) -> Result<T, HnnError> {
    Err(HnnError::ContinuingState { what })
}

/// The text's next line, refused at its end.
fn next<'t>(lines: &mut std::str::Lines<'t>, what: &'static str) -> Result<&'t str, HnnError> {
    lines.next().ok_or(HnnError::ContinuingState { what })
}

/// A line's words after its key, refused when the key differs.
fn head(line: &str, key: &str, what: &'static str) -> Result<Vec<String>, HnnError> {
    let mut words = line.split_whitespace();
    if words.next() != Some(key) {
        return refuse(what);
    }
    Ok(words.map(str::to_string).collect())
}

/// A word read as a count.
fn number(word: Option<&String>, what: &'static str) -> Result<usize, HnnError> {
    word.and_then(|w| w.parse().ok())
        .ok_or(HnnError::ContinuingState { what })
}

/// A line read as exact values.
fn rats(line: &str, what: &'static str) -> Result<Vec<Rat>, HnnError> {
    line.split_whitespace()
        .map(|x| {
            x.parse::<Rat>()
                .map_err(|_| HnnError::ContinuingState { what })
        })
        .collect()
}

/// A matrix's rows, one line each.
fn write_rows(s: &mut String, map: &ExactRatMatrix) {
    for i in 0..map.rows() {
        let row: Vec<String> = (0..map.columns())
            .map(|j| map.get(i, j).expect("in range").to_string())
            .collect();
        *s += &row.join(" ");
        s.push('\n');
    }
}

/// A matrix of the head's shape read from its rows.
fn read_rows(
    lines: &mut std::str::Lines<'_>,
    shape: &[String],
    what: &'static str,
) -> Result<ExactRatMatrix, HnnError> {
    let (rows, columns) = (number(shape.first(), what)?, number(shape.get(1), what)?);
    let mut values = Vec::with_capacity(rows);
    for _ in 0..rows {
        let row = rats(next(lines, "a map row")?, "a map row")?;
        if row.len() != columns {
            return refuse("a map row's width");
        }
        values.push(row);
    }
    Ok(ExactRatMatrix::shaped(rows, columns, values)?)
}

/// **A normal law's parts as text** ([`ContinuingState::to_text`]), its map written by its caller:
/// `gram n` with its rows, `chart L_s δ k`, `support s` with the support, `block` with the chart's
/// integer coordinates, `map-carry c` and `gram-carry c` each with `index value` lines,
/// `located from A₀ A₁ S` or `located none`, and `phase none` or the phase statistics
/// ([`write_phase`]).
fn write_law(s: &mut String, law: &NormalLaw) {
    coarsening::write_map_codec(s, law.map_codec);
    release::write(s, law.receiving_release.as_ref());
    let join = |values: &mut dyn Iterator<Item = String>| values.collect::<Vec<_>>().join(" ");
    *s += &format!("gram {}\n", law.gram.len());
    for row in &law.gram {
        *s += &join(&mut row.iter().map(ToString::to_string));
        s.push('\n');
    }
    let chart = &law.chart;
    *s += &format!(
        "chart {} {} {}\n",
        chart.exponent, chart.certificate, chart.scale
    );
    *s += &format!("support {}\n", chart.support.len());
    *s += &join(&mut chart.support.iter().map(ToString::to_string));
    s.push('\n');
    *s += "block\n";
    *s += &join(&mut chart.block.iter().map(ToString::to_string));
    s.push('\n');
    for (name, carry) in [
        ("map-carry", &law.map_carry),
        ("gram-carry", &law.gram_carry),
    ] {
        *s += &format!("{name} {}\n", carry.0.len());
        for (index, value) in &carry.0 {
            *s += &format!("{index} {value}\n");
        }
    }
    match &law.located {
        Some(pair) => {
            *s += &format!(
                "located {} {} {} {} {} {} {}\n",
                pair.from, pair.a0, pair.a1, pair.s, pair.slack[0], pair.slack[1], pair.slack[2]
            )
        }
        None => *s += "located none\n",
    }
    match &law.phase {
        Some(phase) => write_phase(s, phase),
        None => *s += "phase none\n",
    }
    match &law.symmetry {
        Some(symmetry) => {
            *s += &format!(
                "symmetry {} {} {}\n",
                symmetry.rows().len(),
                symmetry.columns().len(),
                symmetry.pairs().len()
            );
            *s += &join(&mut symmetry.rows().iter().map(ToString::to_string));
            s.push('\n');
            *s += &join(&mut symmetry.columns().iter().map(|column| {
                column.map_or_else(|| "-".to_owned(), |partner| partner.to_string())
            }));
            s.push('\n');
            *s += &join(&mut symmetry.pairs().iter().map(|(leader, _)| leader.to_string()));
            s.push('\n');
        }
        None => *s += "symmetry none\n",
    }
}

/// [definition; agent-inferred, October 8] **The phase statistics as text**, every value exact and
/// nothing rounded (a checkpoint restores them whole; the readings were never kept):
/// `phase K n N R` (classes, features, cells, reached classes), the `K` seconds `s_c` as one line,
/// then per reached class (ascending) `class c`, its Gram `S_c` as `n` rows of `n` and its moment
/// `m_c` as one line of `n`. An unreached class's Gram and moment are the exact zero and are not
/// written ([`PhaseStatistics`]). The reason they are written whole: they are nonzero from the
/// first receiving deposit on, so a save that refused nonzero statistics could never be written
/// again, and one that dropped them would restore another constitution (`continued` is the saved
/// one, `ContinuingState`).
fn write_phase(s: &mut String, phase: &PhaseStatistics) {
    let reached: Vec<usize> = phase.reached().collect();
    *s += &format!(
        "phase {} {} {} {}\n",
        phase.classes(),
        phase.features(),
        phase.cells(),
        reached.len()
    );
    write_values(s, (0..phase.classes()).map(|class| phase.second(class)));
    for class in reached {
        *s += &format!("class {class}\n");
        for row in phase.gram(class).iter() {
            write_values(s, row.iter());
        }
        write_values(s, phase.moment(class).iter());
    }
}

/// **The phase statistics read from their text** ([`write_phase`]) beside the map of their law, or
/// none. Refused where the declared classes and features are not the map's own (`m/2` classes of
/// `n` features, so nothing is allocated off the shape the map declared) or any line is off its
/// form.
fn read_phase(
    lines: &mut std::str::Lines<'_>,
    map: &ExactRatMatrix,
) -> Result<Option<PhaseStatistics>, HnnError> {
    let words = head(
        next(lines, "the phase statistics")?,
        "phase",
        "the phase statistics",
    )?;
    let [classes, features, cells, held] = match words.as_slice() {
        [none] if none == "none" => return Ok(None),
        [classes, features, cells, held] => [classes, features, cells, held],
        _ => return refuse("the phase statistics"),
    };
    let (classes, features, held) = (
        number(Some(classes), "the phase statistics' classes")?,
        number(Some(features), "the phase statistics' features")?,
        number(Some(held), "the phase statistics' reached classes")?,
    );
    let cells = cells
        .parse::<Rat>()
        .map_err(|_| HnnError::ContinuingState {
            what: "the phase statistics' cells",
        })?;
    if classes != map.rows() / 2 || features != map.columns() || held > classes {
        return refuse("the phase statistics against the receiving map's classes and features");
    }
    let seconds = rats(next(lines, "the phase seconds")?, "the phase seconds")?;
    if seconds.len() != classes {
        return refuse("the phase seconds' width");
    }
    let mut reached = Vec::with_capacity(held);
    for _ in 0..held {
        let words = head(next(lines, "a phase class")?, "class", "a phase class")?;
        let [class] = words.as_slice() else {
            return refuse("a phase class");
        };
        let class = number(Some(class), "a phase class")?;
        let mut gram = Vec::with_capacity(features);
        for _ in 0..features {
            let row = rats(next(lines, "a phase Gram row")?, "a phase Gram row")?;
            if row.len() != features {
                return refuse("a phase Gram row's width");
            }
            gram.push(row);
        }
        let moment = rats(next(lines, "a phase moment")?, "a phase moment")?;
        if moment.len() != features {
            return refuse("a phase moment's width");
        }
        reached.push((class, gram, moment));
    }
    PhaseStatistics::from_reached(classes, features, reached, seconds, cells)
        .map(Some)
        .map_err(|_| HnnError::ContinuingState {
            what: "the phase statistics off their form",
        })
}

/// **A normal law read from its parts** ([`write_law`]) beside its map. Refused where the chart's
/// support is not exactly the Gram's rows that leave the scale's prior `2^k I`, or its lattice is
/// coarser than its scale.
fn read_law(lines: &mut std::str::Lines<'_>, map: ExactRatMatrix) -> Result<NormalLaw, HnnError> {
    let map_codec = coarsening::read_map_codec(lines, &map)?;
    let receiving_release = release::read(lines)?;
    let n = number(
        head(next(lines, "the Gram's head")?, "gram", "the Gram's head")?.first(),
        "the Gram's width",
    )?;
    let mut gram = Vec::with_capacity(n);
    for _ in 0..n {
        let row = rats(next(lines, "a Gram row")?, "a Gram row")?;
        if row.len() != n {
            return refuse("a Gram row's width");
        }
        gram.push(row);
    }
    let chart_head = head(
        next(lines, "the chart's head")?,
        "chart",
        "the chart's head",
    )?;
    let exponent =
        u32::try_from(number(chart_head.first(), "the chart's exponent")?).map_err(|_| {
            HnnError::ContinuingState {
                what: "the chart's exponent",
            }
        })?;
    let certificate = chart_head
        .get(1)
        .and_then(|x| x.parse::<Rat>().ok())
        .ok_or(HnnError::ContinuingState {
            what: "the chart's certificate",
        })?;
    let scale = u32::try_from(number(chart_head.get(2), "the chart's scale")?).map_err(|_| {
        HnnError::ContinuingState {
            what: "the chart's scale",
        }
    })?;
    let k = number(
        head(
            next(lines, "the support's head")?,
            "support",
            "the support's head",
        )?
        .first(),
        "the support's size",
    )?;
    let support: Vec<usize> = next(lines, "the support")?
        .split_whitespace()
        .map(|x| {
            x.parse().map_err(|_| HnnError::ContinuingState {
                what: "the support",
            })
        })
        .collect::<Result<_, _>>()?;
    if support.len() != k {
        return refuse("the support's size");
    }
    head(
        next(lines, "the block's head")?,
        "block",
        "the block's head",
    )?;
    let block: Vec<BigInt> = next(lines, "the block")?
        .split_whitespace()
        .map(|x| {
            x.parse()
                .map_err(|_| HnnError::ContinuingState { what: "the block" })
        })
        .collect::<Result<_, _>>()?;
    if block.len() != k * k {
        return refuse("the block's size");
    }
    let mut carries = Vec::with_capacity(2);
    for key in ["map-carry", "gram-carry"] {
        let count = number(
            head(next(lines, "a carry's head")?, key, "a carry's head")?.first(),
            "a carry's count",
        )?;
        let mut carry = BTreeMap::new();
        for _ in 0..count {
            let line = next(lines, "a carried remainder")?;
            let mut words = line.split_whitespace();
            let index: usize =
                words
                    .next()
                    .and_then(|w| w.parse().ok())
                    .ok_or(HnnError::ContinuingState {
                        what: "a remainder's index",
                    })?;
            let value: Rat =
                words
                    .next()
                    .and_then(|w| w.parse().ok())
                    .ok_or(HnnError::ContinuingState {
                        what: "a remainder's value",
                    })?;
            if value.is_zero() {
                return refuse("a zero remainder (never stored)");
            }
            carry.insert(index, value);
        }
        carries.push(Carry(carry));
    }
    let located = match head(
        next(lines, "the located pair")?,
        "located",
        "the located pair",
    )?
    .as_slice()
    {
        [none] if none == "none" => None,
        // The carried pair with its slacks (October 12); a pair saved without them is refused.
        [from, a0, a1, s, e0, e1, es] => {
            let exact = |x: &String| {
                x.parse::<Rat>().map_err(|_| HnnError::ContinuingState {
                    what: "the located pair",
                })
            };
            let slack = [exact(e0)?, exact(e1)?, exact(es)?];
            if slack.iter().any(Signed::is_negative) {
                return refuse("the located pair's slacks are not negative");
            }
            Some(LocatedPrior {
                from: from.parse().map_err(|_| HnnError::ContinuingState {
                    what: "the located pair's founding",
                })?,
                a0: exact(a0)?,
                a1: exact(a1)?,
                s: exact(s)?,
                slack,
            })
        }
        _ => return refuse("the located pair"),
    };
    let phase = read_phase(lines, &map)?;
    let symmetry = read_symmetry(lines, &map)?;
    // The scale founds the Gram off its support, the support is exactly the rows that leave
    // `2^k I` (as `GramBlock::of` reads it), and the scale bounds the chart's lattice from below.
    // A lawful prior never passes the carrier's residual shift (a move there holds), so no larger
    // `2^k` is formed.
    if scale > RESIDUAL_SHIFT || exponent < scale {
        return refuse("the chart's scale against its Gram and lattice");
    }
    let prior = Rat::from_integer(BigInt::one() << scale as usize);
    let left: Vec<usize> = (0..n)
        .filter(|&i| {
            gram[i]
                .iter()
                .enumerate()
                .any(|(j, x)| if i == j { *x != prior } else { !x.is_zero() })
        })
        .collect();
    if left != support {
        return refuse("the chart's scale against its Gram and lattice");
    }
    let gram_carry = carries.pop().expect("two carries");
    let map_carry = carries.pop().expect("two carries");
    let law = NormalLaw {
        map,
        map_codec,
        receiving_release,
        carrier: crate::hnn::receiving::ReceivingCarrier::Anchor,
        gram,
        chart: SolvedChart {
            exponent,
            scale,
            support,
            block,
            certificate,
        },
        map_carry,
        gram_carry,
        located,
        phase,
        symmetry,
    };
    coarsening::admit_restored_map_codec(&law)?;
    if let Some(state)=&law.receiving_release {state.admit(&law)?;}
    // A saved paired law is admitted whole against its symmetry, never repaired.
    if let Some(symmetry) = &law.symmetry
        && law.admits_symmetry(symmetry).is_err()
    {
        return refuse("a saved paired law off its symmetry");
    }
    Ok(law)
}

/// **A paired port's symmetry read back** ([`write_law`]): `symmetry none`, or `symmetry m n p`
/// with the lift's `m` gather rows on one line, the `n` columns' partners (`-` outside the family)
/// on the next, and the `p` pairs' leaders on the third. Refused off its form, off the map's shape,
/// or unless it is lawful ([`PortSymmetry::from_parts`]); the whole law is admitted against it after
/// it is read ([`NormalLaw::admits_symmetry`]).
fn read_symmetry(
    lines: &mut std::str::Lines<'_>,
    map: &ExactRatMatrix,
) -> Result<Option<PortSymmetry>, HnnError> {
    let shape = head(next(lines, "the symmetry")?, "symmetry", "the symmetry")?;
    if let [none] = shape.as_slice()
        && none == "none"
    {
        return Ok(None);
    }
    let [rows, columns, count] = shape.as_slice() else {
        return refuse("the symmetry");
    };
    let size = |x: &String| {
        x.parse::<usize>().map_err(|_| HnnError::ContinuingState {
            what: "the symmetry's shape",
        })
    };
    let (rows, columns, count) = (size(rows)?, size(columns)?, size(count)?);
    if (rows, columns) != (map.rows(), map.columns()) {
        return refuse("the symmetry's shape against its map");
    }
    let lifted: Vec<usize> = next(lines, "the symmetry's rows")?
        .split_whitespace()
        .map(|x| {
            x.parse().map_err(|_| HnnError::ContinuingState {
                what: "the symmetry's rows",
            })
        })
        .collect::<Result<_, _>>()?;
    let partners: Vec<Option<usize>> = next(lines, "the symmetry's columns")?
        .split_whitespace()
        .map(|x| {
            if x == "-" {
                Ok(None)
            } else {
                x.parse().map(Some).map_err(|_| HnnError::ContinuingState {
                    what: "the symmetry's columns",
                })
            }
        })
        .collect::<Result<_, _>>()?;
    let leaders: Vec<usize> = next(lines, "the symmetry's leaders")?
        .split_whitespace()
        .map(|x| {
            x.parse().map_err(|_| HnnError::ContinuingState {
                what: "the symmetry's leaders",
            })
        })
        .collect::<Result<_, _>>()?;
    if lifted.len() != rows || partners.len() != columns || leaders.len() != count {
        return refuse("the symmetry's shape against its map");
    }
    let symmetry =
        PortSymmetry::from_parts(lifted, partners, &leaders).ok_or(HnnError::ContinuingState {
            what: "the symmetry (an involution of the rows, a fixed-point-free involution of the family and its pairs)",
        })?;
    Ok(Some(symmetry))
}

impl ConstitutionRead for Constitution {
    fn receiving_carrier(&self, ring: usize) -> crate::hnn::receiving::ReceivingCarrier {
        self.receiving_law(ring).map_or(crate::hnn::receiving::ReceivingCarrier::Anchor, NormalLaw::carrier)
    }
    fn standing(&self, ring: usize) -> &[Rat] {
        &self.rings[ring].standing
    }
    fn contact_stiffness_signature(&self, contact: usize) -> Option<&[bool]> {
        self.contacts[contact]
            .boost
            .as_ref()
            .map(|boost| boost.signature.as_slice())
    }
    fn contact_surface_storage(&self, contact: usize) -> Option<&Rat> {
        self.contacts[contact].surface.as_ref()
    }
    fn ring_resonator(&self, ring: usize) -> Option<&ResonatorMaterial> {
        self.rings[ring].resonator.as_ref()
    }
    fn passive_factor(&self, ring: usize) -> &ExactRatMatrix {
        &self.rings[ring].passive
    }
    fn contrast_port(&self, ring: usize) -> &ExactRatMatrix {
        self.rings[ring].contrast.map()
    }
    fn slices(&self, ring: usize) -> &[(Vec<Rat>, Vec<Rat>)] {
        &self.rings[ring].slices
    }
    fn source_port(&self, ring: usize) -> Option<&ExactRatMatrix> {
        self.rings[ring].source.as_ref().map(NormalLaw::map)
    }
    fn source_symmetry(&self, ring: usize) -> Option<&PortSymmetry> {
        self.rings
            .get(ring)
            .and_then(|material| material.source.as_ref())
            .and_then(NormalLaw::symmetry)
    }
    fn transport(&self, ring: usize) -> Rat {
        self.rings[ring].transport.clone()
    }
    fn pair_port(&self, ring: usize, offset: usize) -> Option<&PairPort> {
        self.rings[ring]
            .pairs
            .iter()
            .find(|(declared, _)| *declared == offset)
            .map(|(_, pair)| pair)
    }
    fn contact_storage(&self, contact: usize) -> &ExactRatMatrix {
        &self.contacts[contact].storage
    }
    fn contact_stiffness(&self, contact: usize) -> &ExactRatMatrix {
        &self.contacts[contact].stiffness
    }
    fn contact_dissipation(&self, contact: usize) -> &ExactRatMatrix {
        &self.contacts[contact].dissipation
    }
    fn receiving_map(&self, ring: usize) -> Option<&ExactRatMatrix> {
        self.rings[ring].receiving.as_ref().map(NormalLaw::map)
    }
    fn landmarks(&self, ring: usize) -> Option<&Landmarks> {
        self.rings[ring].tree.as_ref()
    }
    fn population(&self, ring: usize) -> Option<&PortPopulation> {
        self.rings[ring].population.as_ref()
    }
}

#[cfg(test)]
#[path = "constitution/response_arithmetic_tests.rs"]
mod response_arithmetic_tests;
