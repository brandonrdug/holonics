# HOLONICS / ATHENA WHOLE-MACHINE UNIFICATION BLUEPRINT (AGENT CONTEXT ATLAS)

> **Purpose:** Dense, zero-fluff canonical reference for future sessions/agents synthesizing the full mathematical foundation (`lean/Holonics` 445 files + `lean/HolonicsResearch` 1,662 files = 786,753 LoC; `docs/ELEMENTARY_OBJECTS.md`; `docs/atlas/*.tsv` 4,571 rows; `research/*.md`), the standing C23/NVPTX implementation (`src/` 61 files + `programs/athena.c` = 38,950 LoC), Stage 18 empirical receipts (`2026-12-25`), the complete invariant/dial ledger, and the Stages 19–22 whole-machine architectural reconstruction roadmap.
> **Machine Laws (Non-Negotiable):** Zero floats, zero RNG/seeds, zero address hashes, exact integer/radix/bit-plane arithmetic (`size_t`, `span`, `Count`, `Ratio`, `Quota`, `unsigned _BitInt`), strict conservation of the $W = 2^{32}$ wave, CPU/NVPTX parity, zero disciplinary walls, dynamic degrees of freedom (no hand-set power-of-2 structural dials).

---

## 0. STAGE 18 EMPIRICAL RECEIPTS (COLAB T4 HIGH-MEM, STRICTLY PUBLIC ZERO-OVERLAP STREAMS)

Dataset: `aligned_p1.bin` (`33,554,432` B, sha256 `ac67e42a...`, 768 intact 16-record lesson slots + external public text), `null_p1.bin` (`33,554,432` B, sha256 `99989491...`, matched byte/word/quartet-continuation marginals), `common_p2.bin` (`16,777,216` B, sha256 `181918d7...`, purely external delayed retention), `confirm_panel.tsv` (104 disjoint rows), `specificity_panel.tsv` (60 suffix-fixed matched/same-source/cross-source triplets across 5 domains), `exchange.tsv` (64 contexts / 256 rows), `exchange_novel.tsv` (64 contexts using 16 verified 0-corpus-occurrence spellings). Zero exclusion hits, zero invalid UTF-8, `make check-card` 8/8 PASS, `probe_s18` `368/368` bytes `0` mismatches.

### 0.1 Stage 18.1 (`cut_of` newline/rest rescue) + Stage 18.2 (`CF_TAG_CONT_OOP`)
- **Binder cut fixed:** Stage 17 `binder: space ( ) , . ; [ ]` (0 `\n`, 0 `*` rests) -> Stage 18 `binder: \n* space ( ) , .* ; [ ]` (`agreed by its last two cuts`).
- **General compression leap from `cut_of` alone (same `B0_pooled` bridge):**
  - Confirm `hear_bpb`: `2.124 -> 1.9538` (`-170.2 mb/B`), `flow_bpb`: `2.176 -> 2.0558` (`-120.2 mb/B`), `arc_bpb`: `2.1662 -> 2.0672` (`-99.0 mb/B`).
  - Prompt specificity: `arc_same_adv`: `+98.44 -> +153.04 mb/B`, `arc_cross_adv`: `+161.61 -> +295.38 mb/B`.
- **Exchange & delayed retention (`p1` = 32 MiB, `p2` = +16 MiB pure external zero-lesson retention):**

| Arm | Free `op`/64 | Free `joint_word`/64 | Free `joint_period`/64 (`near`/`far`) | `flow/op` (wins/32) | `arc/op` (wins/32) | `arc/partner` (wins/32) | `arc/stop` (wins/32) |
|---|---:|---:|---:|---:|---:|---:|---:|
| Stage 17 `aligned_p1` | 0 | 0 | 0 (0/0) | `0.000` (0w/32t) | `-0.016` (16w/16l) | `+50.26` (30w/2l) | `+3.18` (29w/3l) |
| Stage 18 `aligned_p1` | **48** | **48** | **28** (13/15) | **`+31.35` (32/32)** | **`+43.84` (32/32)** | **`+35.26` (32/32)** | **`+9.94` (32/32)** |
| Stage 18 `null_p1` | 0 | 0 | 0 (0/0) | `-0.003` (0w/16t/16l) | `-0.006` (0w/16t/16l) | `+35.46` (32/32) | `+9.94` (32/32) |
| Stage 18 `aligned_p1` **NOVEL** (0-occ) | **60** | **60** | **38** (18/20) | — | — | — | — |
| Stage 18 `null_p1` **NOVEL** (0-occ) | 0 | 0 | 0 (0/0) | — | — | — | — |
| Stage 18 `aligned_p2` (+16 MiB ext) | **52** | **52** | **30** (16/14) | **`+33.60` (32/32)** | **`+47.81` (32/32)** | **`+35.59` (32/32)** | **`+10.41` (32/32)** |
| Stage 18 `null_p2` (+16 MiB ext) | 32 (fixed `paid`) | 32 | 28 (14/14, 0 quartets) | `-0.003` (0w/16t/16l) | `-0.006` (0w/16t/16l) | `+35.55` (32/32) | `+10.39` (32/32) |

- **Remaining free-stop gap diagnosed (`joint_word=60` vs `joint_period=38`):** `sep_end_kind()` (`src/holarchy/causal.c:124-128`) collapses ALL rest symbols (`'.'` and `'\n'`) into one bin `CF_END_REST`, so `CausalFaces` splits stop credit between `'.'` (~60%) and `'\n'` (~40%). On `exchange.tsv`, corpus names (`Faye Wong`, `Jude`) also pull `Simplex` L0/L1 against `'.'`. Fix slated in Stage 19.B (track exact rest-symbol identity or sub-bin beside `CF_END_REST`).

### 0.2 Stage 18.B 6-Arm `FaceBridge` Factorial & Provenance Microscope (Same `st_aligned_p1`)
- **Microscope (`604` boundaries, `483` witnessed words):** `BRIDGE_MASS_SHARE`: `ord_adm=66.71%`, `str_adm=5.45%`, `ord_rej=0.58%`, **`str_rej=20.74%`**, `rem=6.52%`. `WITNESSED_WORD_HITS`: `ord_only=204`, `str_only=51`, `both=45`, `neither=183`. `NEXT_AFTER_BOTH_AGREE`: `ord_only=18`, `str_only=7`, `both=8`, `neither=9`.
- **Susceptibility gate ablation (Stage 17 baseline):** removing `holarchy.c:1654-1662` shifted confirm `arc` by `-0.155 mb/B` (`2.16616 -> 2.16600`, +1 splice) — confirming it is a brittle near-no-op dial slated for removal under Stage 20 unified boundary law.

| Bridge Arm | Confirm `arc_bpb` | `wiki` `arc_bpb` | Non-web splices (rows/hits) | Echo pairs | `spec_same_adv_mb` | `spec_cross_adv_mb` | `spec` `arc_matched` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `B0_pooled` (Stage 17) | `2.06723` | `1.51446` | 5 / 7 (all 10/14) | 58 | `+153.04` | `+295.38` | `2.04475` |
| `B1_ord_only` | `2.15517` | `1.92710` | **3 / 3** (all 5/12) | **52** | `+122.60` | `+262.32` | `2.09567` |
| `B2_prov_sep` | `2.05913` | `1.47023` | **3 / 4** (all 7/11) | **52** | `+152.98` | `+293.55` | `2.04186` |
| `B3_no_echo` | `2.05908` | `1.47130` | 5 / 6 (all 7/14) | 62 | `+152.55` | `+293.01` | `2.04312` |
| `B4_inh_1u` (pure inh) | `2.11184` | `1.68102` | 4 / 4 (all 6/10) | 101 | `+137.77` | `+294.07` | `2.07235` |
| **`B5_half_1u` (`one_bit`)** | **`2.05509`** | **`1.44169`** | **3 / 6** (all 7/13) | 76 | **`+154.62`** | **`+296.44`** | **`2.04062`** |

- **Empirical Confirmation of `TransferPrice.lean`:** Pure inheritance (`B4`) over-commits (`+52.7 mb/B` loss, `101` echoes); exact 1-bit fresh renewal (`B5_half_1u`) wins confirmation compression (`-12.15 mb/B` vs `B0`), `wiki` (`-72.8 mb/B`), within-source specificity (`+154.62`), cross-source specificity (`+296.44`), non-web splice rows (`5 -> 3`), and holds `aligned_p1_B5` exchange `32/32` byte-identical. Shipped as the production `FaceBridge` law in `src/holarchy/bridge.c`.
- **Two additional real defects caught & repaired during Stage 18 gating:**
  1. `compact_cont_acts()` (`src/holarchy/causal.c:630-678`): replaced cutoff-stepping overshoot (which wiped tied top-hit action keys to 0 under tight budgets) with $O(N \log H)$ exact quantile boundary fill.
  2. `lents_meet()` / `lents_credit()` (`src/simplex/simplex.c:1960-2062`): ordered exposure-priced shares (`l->priced`, already priced against full lower flow including `L1` lendings) ahead of unpriced `L1` passage-word lendings, eliminating the ~12% `"the"` wave-steal that caused both `check_phase14` and the `"the ..."` misses on `exchange.tsv` / `exchange_novel.tsv`.

---

## 1. THE FOUR UNIVERSAL ALGEBRAIC LAWS (ZERO DISCIPLINARY WALLS)

The cemented Holon object (`docs/ELEMENTARY_OBJECTS.md`, `lean/Holonics/Framework/HolonObject.lean`):
`H = (K, d_A; Π; 𝒟; 𝓔; G; π)` with `d/dτ E_Θ = −dissipation + port_power + active_power + ⟨∂_Θ E, Θ̇⟩`.
Every specialist organ in `src/` is a chart of **four universal laws** certified in `lean/`:

### LAW I — Longitudinal Transport & Single-Law Boundary Duality
- **Dirac Port Conservation:** `(f, e) ∈ 𝒟 = 𝒟^⊥`, `⟨e, f⟩ = 0`, shared ports cancel under interconnection (`Holon/Dirac.{power_eq_zero,interconnect_isDirac,interconnect_power}`, `Holarchy/Join.joinD_isDirac`).
- **Bijective Clamped/Free Crossing:** ONE wave distribution `Q` tiling $W = 2^{32}$ drives both clamped hearing (`crossPush`) and free writing (`crossPop`) with `pop(push(x)) = x`, zero self-credit on free proposals, and external-only seal authority (`HNN/BoundaryDuality.{pop_push_exact,push_pop_exact,split_law_breaks_duality,durations_violates_iia,free_zero_self_credit}`, `HNN/Stage9CProofs.{external_seal_blocks_self_and_peer,reject_verdict_zero_hearing_replay,canonSort_reverse_invariant}`, `HNN/Stage11CProofs.{heavy_ground_threshold_exact,close_set_emits_only_winner_commits}`).
- **Doob $h$-Transform Telescoping & Ballistic Chords:** Upper boundary potential `H(p) = E_P[L|p]` acts via `Q(x|p) = P(x|p)H(px)/H(p)`, canceling interior potentials along chords `∏ Q_i = (∏ P_i)H_k/H_0` (`HNN/PathWitness`, `HNN/Age0DoobTelescope`, `Aeon/Production/AdaptiveBandwidthCascade.ballistic_chord_telescopes`, `Aeon/Production/TransferPrice.{path_mass,one_bit,tilt_normalized}`).
- **Carried-Radix Apportionment:** `< 1` cell discrepancy (`HNN/Apportion`, `HNN/NestedPhase`, `HNN/PreservedPhase`).

### LAW II — Transverse Quotient, Cosets & Flock Consensus
- **Action-Sufficient Standing Quotient:** `h ~ h'` iff next-crossing laws agree under every admitted future intervention `ker E ⊆ ⋂ ker(ρ_R T_w)`, `D E = ρ`, `E T_a = U_a E` (`Foundation/Standing/Law`, `Foundation/ActionDescent`, `HNN/ReturnQuotient.{preservation,reweight}`, `HNN/QuotientIrreversibility.{lumpable_iff_obsEq,irreversible_merge}`, `HNN/MyhillDyck`, `HNN/PrefixSupport`).
- **Projective Radix/Bit-Plane Towers & DtN Elimination:** Mixed-radix towers are fiber bundles of clocks (`Foundation/PadicTower`, `Foundation/CarryTower.toZModPow_streamEquivPadic`, `Coupling/CartographicRealizability.HolarchicFiltration.frame_relativity_of_warp_weft`: good role-chart `q` vs bad chart `q^m`); interior nodes eliminate to boundary Schur operators `Λ_DN` in any order (`Objects/Membrane.solves_boundary_is_dtn`, `Holon/DtNTubeTower.staged_elimination`).
- **Conservative Ambiguity Projection:** `L(H) ≤ mass(H) ≤ U(H)`, `L(H) + U(Hᶜ) = ∑ w_i`, linear projection onto shared actors/roles (`HNN/ContinuationEvidence.{bounds,projection,complement,actor_before_origin}`, `HNN/Stage10Proofs.closed_iff_pair_support`, `HNN/Stage11EProofs`).
- **Precision-Weighted Flock Consensus & Commutative Odds:** Organs fuse via vocation compromise `x* = ∑ k_i a_i / ∑ k_i` (`Δf₁/Δf₂ = k₂/k₁`), minimizing Pythagorean mutual loss `∑ π_a D_KL(p_a ‖ q) = JSD_π(p) + D_KL(p̄ ‖ q)` (`Aeon/Production/GenerativeFlock.{flock_mutual_loss_pythagorean,flock_consensus_minimizes_loss,vocation_compromise_optimum,vocation_sacrifice_ratio}`, `HNN/MultiplicativeOdds.mulOdds_comm`, `HNN/Phase14ScalingProofs.ebUpper_preserves_veto`).

### LAW III — Loop Curvature, Holonomy & Non-Closure Comma
- **Covariant Curvature & Discrete Stokes–Hodge Split:** `d_A² = hol − 1` (`Holon/Complex.{block_cell_curvature,block_flat_closed}`, `Holon/LoopCurvature`, `Transport/CellHolonomy`). Every current splits uniquely into exact (gradient) ⊕ coexact (production) ⊕ harmonic (winding/dormant cycle storing latent mass `dark_interior_cycle_silent_yet_massive`, `Aeon/Production/HodgeTime.timeSplit_unique`, `HNN/FaceCurrents.{orientation,dissipation}`).
- **Phase/Carry Cocycle & Non-Splitting Comma:** Modular wrap is a nontrivial 2-cocycle (`Geometry/PhaseCarry.carry_cocycle`, `Compression/FacesOnCycles.carry_not_coboundary`). Incommensurate ratios (`Mathematics/Comma.three_pow_ne_two_pow`) yield torsion-free non-splitting extensions (`HNN/QuotientHolonomy.{torsion_free,comma_not_splits,holonomy_invariant}`) and unimodular `SL(2,ℤ)`/`PSL(2,ℤ)` Farey shears (`Geometry/Farey`, `Geometry/ModularFreeProduct`, `Geometry/Motion`: unique `G`-metric `turn + boost` split).
- **Antisymmetric Path-Area & Chiral 3-Cycles:** Order lives in Lévy area `A = ∑_{s<t} x_s ∧ x_t` (`HNN/OrderedContact`, `HNN/MultiModalDiffusion.two_turn_order_separates_swap`) and 3-cycle exchange residuals `R_{ij} = T_{ijo} − B_{io}` invisible to symmetric swaps (`HNN/ExchangeWitness.{blind_swaps,complete}`).

### LAW IV — Renewal, Constitutive Impedance & *Solve et Coagula* Lifecycle
- **Dynamical Zeta & Two-Clock Susceptibility:** `-S'(β)/β = C(β)/β² = I(β) = Var_β(E) = ∂_β² ln Z(β)` (`Aeon/Production/ZetaConstitutiveBounds`), multi-excursion renewal curvature `[K/(1−K)]σ² + [K/(1−K)²]μ²` (`Aeon/Production/ReturnScales.renewal_curvature`), proportional peak at `x tanh x = 1` (`log_scale`), freeze wall `I(β) ≤ min(p_max, 2(1−p_max))∑(E_c−Ē)²` (`freeze_wall_upper_bound`), double crossover (`HNN/DiscreteTwoClock`).
- **Impedance-Matched `√I_t` Bandwidth Dilation:** Rescaling `(ε,μ) ↦ (r_t ε, r_t μ)` preserves `Z = √(μ/ε)` (`T_pow = 1`, zero reflection) while dilating step speed `c ↦ c/r_t`; allocating compute `r_t* ∝ √I_t` beats uniform lockstep by `(1/2B)∑(√I_a − √I_b)²` (`ZetaConstitutiveBounds.scale_medium_keeps_impedance_dilates_speed`, `AdaptiveBandwidthCascade.{sqrt_susceptibility_attains_bound,dilation_preserves_impedance_everywhere}`).
- **Prospective *Solve* (Fission) vs *Coagula* (Fusion/Dissolution):** Laminar recoil `D_KL(p ‖ m) = hidden(p,m,1) > 0`; specialist fission earned iff `JSD_w + D(m ‖ q) − ∑ w_a D(p_a ‖ s_a) > F` (`TransferPrice.earned_iff`, `AdaptiveBandwidthCascade.hub_fission_recovers_jsd`). Semelparity (`s=0`) beats iteroparity under compounding (`α ≥ 1`) while iteroparity survives diminishing returns (`GenerativeFlock.{semelparity_dominates_of_compounding,dissolution_surplus_iff}`). Stokes-conserving cascades terminate in `≤ ⌊Φ(s_0)/δ⌋` steps (`AdaptiveBandwidthCascade.{local_redistribution_conserves_charge,cascade_length_le_div}`).

---

## 2. THE DEC 7–9 RECOMPOSITION FRACTURE & STANDING C23 AUDIT

On Dec 7–9 (`c71522b04` -> `1172c5647`), C23 achieved exact-integer speed and GPU parity, **but replaced the interconnected morphodynamic circuit with a 1D vertical suffix tree (`src/simplex`) surrounded by an archipelago of 11 sidecar organs**. That single architectural split explains why Athena maxes out specialist algebraic benchmarks (`832/832` arithmetic, `32/32` exchange contrasts, `146/156` brackets, `69.9%` speech cones) yet fractures on open cross-structure composition.

### 2.1 Critical Architectural Fractures (Verified File:Line Map)
1. **Three Incompatible Wave Laws:**
   - **(i) Bulk multi-place hearing** (`athena_hear_places` -> `moment.card.c`): **6 of 7 live knowers NEVER speak** (`class`, `opens`, `causal`, `registers`, `rings`, `gate` are `inert_*` or return `false` in `*_says_at`). Their `lent_tubes[SIMPLEX_TOLD+k]` stay frozen at prior inertia `K=65536`! Even `"steps"` disables lexical tries (`ring.c:4747`), unseen-label `shape()` (`4364`), alternate frames (`4437`), and caps kept tries to `log2(heard)` (`4617`).
   - **(ii) Single-place hearing** (`athena_hear` -> CPU `holarchy_hear`): knowers tell `lv[0].m`, `run_ends` cuts instantaneously (vs 1-byte lag in bulk `holarchy.c:1167,1171`).
   - **(iii) Writing** (`athena_say` -> CPU `saying_step` -> `resolve()` `simplex.c:4121-4166`): bolts on **10 write-only stages** (`durations`, `release_text`, `condition_text`, `local`, `future`, `spelling`, `bridge`, `depart`, `settle_entry`, `guard_closed`) that NEVER run or earn credit during hearing — directly violating `BoundaryDuality.pop_push_exact`.
   - **Bug in `run_talk()` (`programs/athena.c:378-384`):** never calls `holarchy_ask(true)`, so interactive talk silently disables `Crossing`, `Locale`, `hold_duration`, `hold_complete`, and susceptibility gating!
2. **Zero Transverse Coset Geometry in `Simplex`:**
   - `Simplex` walks strictly vertically down literal suffix chains. `Fusion` (`b747cbd2f`) and `Kinds` (`d44798f71`) were cut Dec 13–14; `simplex_lend_escape` (`simplex.c:1909`) has **0 callers**; `Registers.class_of/cedges` (`holarchy.h:326-328`) is **dormant**. Rare words, synonymous operators (`gave`/`handed`), and renamed code identifiers share zero interior geometry.
3. **Organ Archipelago & Opacity:**
   - **Sequential override hacks instead of Flock consensus:** `CausalFaces` forcibly mutates `reg->reach[here].apart = true` (`causal.c:4272,4292,4408`) to gag both `Registers` and `"class"` (`athena.c:73`).
   - **`Membrane` half-wired & modality-violating:** Attached exclusively inside `Rings` (`athena.c:98`); hardcodes ASCII `sym <= ' '` and `'\n'` (`membrane.c:806,808,900-901`) instead of reading `Holarchy.cut0`/`Registers.rest`; trains `words[]` and uncompacted CPU `Simplex seq` (`membrane.c:363,1036`), **yet NEVER calls `membrane_tilt_words`, `membrane_query_words`, or `m->seq` anywhere in `Athena`!**
   - **`Steps` inline-equation blindness (`ring.c:2997,3017`):** Requires `> ceil(log2(heard))` strictly consecutive stretches (31 lines in a row at 1 GiB!) each `<= 30` bytes — blind to inline prose/code math or interleaved records (`paired_lessons.py`).
   - **`Field` (`src/simplex/field.{h,c,card.c}`) 100% lab-only:** Snapshots bare `Simplex` only; zero awareness of `Stretch`, `Lent`, knowers, `Hold/Locale`, `Bridge`, or `resolve()` stages 2–10.
4. **Verified Correctness, ABI, GPU & Persistence Defects:**
   - **`src/card/kernel.h:24` vs `src/card/card.c:146`:** `extern word card_lane, card_lanes;` (4B) vs `size_t card_lane, card_lanes;` (8B) — C23 strict-ABI UB.
   - **`src/holarchy/causal.c:800-831` (`io_place_cf`):** Omits active multi-op flock (`cont_n_ops`, `cont_ops[]`, `cont_op_w[]`, `cont_op_dest[]`, etc.) -> reload mid-continuation aborts to `CF_CONT_IDLE`.
   - **`src/athena/athena.c:219,369`:** `lend_most`, `stretch_most`, `hold.window`, `hold.whole` NOT saved and NOT set in `athena_bound()` -> reset to `0` (unbounded) on reload + single-place hear!
   - **`src/athena/athena.c:365`:** `athena_io` refuses load if `m.places != a->made.places`, permanently locking checkpoints to one concurrency.
   - **Dual CUDA contexts on Device 0 (`athena.c:42`, `card.c:131`):** `a->eye` opens a 2nd full context on GPU 0 (~300–500 MiB wasted VRAM + context switching) instead of a 2nd `CUstream`.
   - **Dead/underused GPU kernels:** `hold.card.c` dead in Athena (`hold.c:701` requires `n_regions <= 1 && crew_size < 2`); `simplex_write_on` bypassed on `lv[0]` (`simplex.c:4171`); `planes.card.c` lab-only; host CPU serial commits (`Registers`, `CausalFaces`, `Steps`, `Lendings`) bottleneck 16,384-lane GPU moments.
   - **Destructive wipes & missing compactions:** `Registers` wipes `unit_n`/`edges`/`reach` on every power-of-2 doubling (`holarchy.c:2464`); `Rings` period adoption wipes 100% of `Membrane` and `Hearing` (`membrane.c:842`, `hearing.c:120`); `128 MiB` segments trigger global `holarchy_partition` + `steps_separate` + `causal_partition` amnesia; `Membrane.seq` and `Rings.figure` have **no compaction at all**; `steps_compact` only fires when `Simplex` overflows (`athena.c:295`).
   - **Host `K = 65536` tube inertia (`simplex.c:1477,1754,1834,1977,2023,2331`):** Reuses Q16 scale as a 65,536-event prior pseudo-count stiffness, paralyzing online tube adaptation in sparse/early regimes.

---

## 3. COMPLETE INVARIANT / LAW / ARTIFICIAL-DIAL LEDGER (`[A]` / `[B]` / `[C]`)

### Class `[A]` — True Machine/Representation Invariants (KEEP)
- `SPAN_PLACES = 64` (`number.h:19`), `CF_BYTES = 256` (`causal.h:41`), `wave = 2^32` (`simplex.c:1248`), `HOLD_FRACTION = 16` (`hold.h:236`), `RING_PLACES = 61` (`2^61-1` Mersenne prime, `ring.h:462`), `RING_ONE_BAND = 1ULL<<63` (`ring.h:703`), `CONTACT_ONE = 65535` (`transport.h:38`), `transport_chart` min `t >= 4` (`transport.c:60`), `CUDA warp_size = 32` / `PROCESSORS = 16` (`card.c:63`), `Reviews` 17-bit Q16 grid (`exposure.h:26`), 32-bit product overflow guards (`hold.c:808`), `CF_HUB_OFFSET = 32` namespace offset (`causal.h:80`).

### Class `[B]` — Derived Mathematical Laws (KEEP)
- Fibonacci `room_past()` growth (`number.c:327`), ski-rental `c->spin` (`cores.c:94`), SM block halving (`card.c:431`), $\Theta(\sqrt{d})$ GPU edge-tail merge (`moment.card.c:1075`), BIC/MDL `hold` chi-squared `> log2(N)` & 2-part split cost (`hold.c:124,198`), `Warrant` $2\log_2 t$ universal start-time code (`exposure.c:62`), `Evidence` `preserve()`/`witness()` halving renewal (`transport.h:99`), `Hearing` $O(\log t)$ audit thinning (`hearing.c:159`), `TransferPrice` 1-bit renewal (`bridge.c`), `FaceBridge` 2/3 open-addressing load (`bridge.c:65`), `Membrane` $2^k$ amortized Gram refresh (`membrane.c:253`), `Steps` `carried - missed > log2(n)` (`ring.c:4749`).

### Class `[C]` — Artificial Hand-Set Dials & Rigid Ceilings (REPLACE DYNAMICALLY)

| Dial / Ceiling | File:Line | Current Value | Dynamic Replacement Law |
|---|---|---|---|
| `hers.places` & `athena_io` places lock | `programs/athena.c:55`, `athena.c:365` | `16384` (power of 2) | **Elastic `RuntimeCap` $L^*$:** derived from `card_processors`, `card_resident`, `card_spare`, `crew_size`, self-tuned by `gpu_ns` vs `host_ns`; checkpoint concurrency-agnostic (`athena-state-b`). |
| `hers.levels` | `programs/athena.c:55` | `2` | **Dynamic Holarchy Depth:** spawn level $k+1$ iff coset-routed level-$k$ MDL surplus exceeds description length + active vocab exceeds $\log_2(\text{heard})^2$. |
| `hers.kinds`, `hers.first` | `programs/athena.c:55` | `8`, `0` (raw bytes 0..7) | Discover periodic/sensory bands automatically via `Rings` period-MDL over symbol subsets (zero reserved byte range). |
| `ROOM_GIB=12`, `VERTEX_OCTETS=512`, `HOST_GIB=16`, `deep_of(places)` | `programs/athena.c:64-78,213` | `12 GiB`, `25.2M` vtx, `231` depth | Query live `cuMemGetInfo` + `/proc/meminfo` / cgroup; compute exact bytes/vertex & `deep_most` from active `MomentOps` layout. |
| `each = P^2/2` (128 MiB) + `'\n'` scan | `programs/athena.c:222,245` | `128 MiB` destructive cut | Per-lane natural episode retirement (`simplex_moment_retire`); non-destructive checkpointing decoupled from place cuts. |
| `used = bulk / deep^2`, `lend_most`, `stretch_most`, `hold.window`, `athena_bound` shifts (`budget/32`, `block/2`) | `athena.c:219,228,449-455` | Fixed bit-shifts of vertex budget | **Single Cross-Organ *Solve et Coagula* MDL Memory Economy:** allocate VRAM/RAM across ALL organs by marginal bits-saved-per-byte under live device headroom; decouple `Hold` archive from `lanes * window`. |
| `K = 65536` tube prior inertia | `simplex.c:1477,1754,1977` | 65,536 pseudo-counts | Jeffreys/KT exact Dirichlet(1/2,1/2) count-1 prior (Q16 scale for precision only, not stiffness!). |
| `SIMPLEX_TOLD = 32` | `simplex.h:530` | 32 slots | Separate dynamically grown `lent_tubes[]` and `told_tubes[]`. |
| `EPOCH_PLACES = 8` (256 moments) | `simplex.h:77` | 256 moments | Scale epoch quantum to measured episode/return-period median. |
| `durations()` + `hi_mu=4/hi_it=8` + `support()` `[0.5,2.0]` + `f^2` | `simplex.c:4121`, `holarchy.c:1659`, `athena.c:80` | Ad-hoc write-only warps | Single calibrated Flock-consensus boundary law (`GenerativeFlock` + `MultiplicativeOdds`) unified across hear & write. |
| `run_ends` `1/2` certainty halving | `holarchy.c:1172` | 1-bit drop | Branching-entropy MDL cut $\Delta H > \Delta L_{\text{unit}}$ (or coset boundary). |
| `4, 16, 64` geometric stretch/lending ladder | `holarchy.c:146,1224` | Fixed 4× powers | Adaptive hazard-rate / return-time-histogram timescales. |
| `Registers` doubling wipe, `c >= sqrt(N)` hub, `50%` veto, `EDGE_BORN_MASK=4095` | `holarchy.c:2228,2448-2467,2973` | Power-of-2 wipes & cutoffs | Streaming MDL boundary updates (zero wipe); classify glue vs carrier by bilateral conditional entropy $H(L|u)+H(R|u)$; exact `Warrant` veto; generation-stamped dirty flags. |
| `Hold` power-of-2 growth & span ladder, `max = min(span, n)` | `hold.c:696,789,815` | Powers of 2 | Online surprise-triggered split/merge on natural episode durations; stop solely on MDL surplus `<= 0`. |
| `CausalFaces` `CF_MAX_OPEN=24`, `CF_MAX_CONT_AGE=7`, `CF_DELAY_BINS=5`, `CF_MAX_OPENER=4/QUERY=3`, `CF_MIN_OBS=4`, `CF_CONT_SLOTS=8`, `passage_cap=2048`, `16,8,4,1` weights, `> 2*sec_hit` / `> 1/2` cliffs, `256c>=N` / `c^3>=N` | `causal.h:42-75`, `causal.c:1105,1281,1522,2461,3765` | 15+ rigid small-array caps & hard abstention cliffs | Dynamic hazard-evicted open-face pool; variable-order gapped `Runs`; continuous Beta/Dirichlet shrinkage (no `n=4` cliff); prequential Bayesian model averaging over tiers/lags (replacing `16,8,4,1`); soft calibrated posteriors (no `2×` or `1/2` silent drops); coset-backed operator/carrier classification. |
| `Steps` `run->clean > bound` & `n <= bound`, `STEPS_GRID=256`, `limit=log2(heard)`, `1<<32` code tilt | `ring.c:2997,3017,4617,4758` | 31 consecutive `=` lines `<=30` B! | Remove consecutive-run & length gates; admit any clause-bounded `(rest,reveal)` stretch via `Registers.rest`; inverted `(reveal,mark)` try index; calibrate ALL tries through `returns[]` posterior odds. |
| `Rings` 2-band `fine`, `zone_step=P>>3`, `centred` `places^2` founding, `Hearing` `50%` coverage | `ring.c:72,417,578`, `hearing.c:211,269` | Hardcoded bands & empirical dials | MDL-adaptive Gray-tree expansion; empirical centroid variance for `consistent()`; continuous soft `unsupported` to `Warrant`; NML figure-founding penalty + figure merge compaction. |
| `Membrane` `256` protos, `2048` words, `32` tok, `64` ep, `admit_thr=0.5`, ASCII `<= ' '`/`'\n'`, `[0.5,2.0]` tilt, `1,0.5,0.5,0.25,0.5` weights | `membrane.c:8-12,63,397,485,806,900` | Fixed caps, ASCII hardcode, 5 magic weights | MDL-grown prototype lattice + shared lv1 unit vocabulary under global memory budget; consume `Holarchy.cut0`/`Registers.rest` (zero ASCII hardcode); DTW/CTC soft cone; online mirror-descent calibrated log-odds. |
| `Field` `AH_CAP=32`, 8 sparse power-of-2 caps, `SHAPE_FIELDS=8` | `field.c:95,129,941`, `number.h:93` | Fixed sparse caps | Dynamic per-lane hub scratch; exact work check `sum(active_deg) < n_ports/2`; schema-sized `Records`. |

---

## 4. MASTER RECONSTRUCTION ROADMAP (STAGES 19 → 22)

Designed for **local RTX 4080 Super (`sm_89`, 80 SMs, 16 GiB VRAM) + R9 7900X (12C/24T, 64 MB L3)** as primary lab, with Colab (`T4`/`L4`) for strictly-public parallel checks. **Every new component obeys the zero-hand-set-power-of-2 rule:** cardinalities (anchors, cosets, concurrency $L^*$, Holarchy depth, episode lengths) are derived dynamically from hardware queries or MDL surplus.

### STAGE 19 — Non-Averaging Morphodynamic Cartography + Integrity Hardening
**Goal:** Eliminate blindness from scalar `bpb` AND seal every verified correctness/ABI/persistence bug before touching the core runtime.
- **19.A — Morphodynamic Cartography (`src/athena/carto.{h,c}`, ~40 KiB RAM, 0 extra PCIe bytes):**
  1. **Stratified Bit-Mobility Waveform (`MobilityStrat`):** Computed directly from existing `L->h` (`H_FLOW`, `H_LO`, `H_BEST`, `H_MOST`) and ANS remainder stack flux $\Delta B^{\text{ANS}}_t$. Never averages across regimes: partitions every domain × horizon cell into `LAMINAR` ($f > W/2$, $<1$ b), `STRUCTURAL` ($1..4$ b), and `COMMIT_FORK` ($\ge 4$ b or high $I_t$), plus laminar/burst run-length histograms and **standing-wave phase-lock MI** against `CUT_SEP`/rest/turn-carry distances.
  2. **12-Organ Kirchhoff Current/Loudness & 66-Pair Comma/Friction Tensor (`CommaTensor`):** Optional read-only `stage_traced` tap in `resolve()` (`NULL` in hot runs). Exact Kirchhoff loudness $L_a = \frac{1}{2}\sum_p |d_{\text{post}}[p] - d_{\text{pre}}[p]| \in [0, W]$, pairwise **Current-Opposition Friction** $F_{ab} = \sum_p (\min(J_a^{\uparrow}, J_b^{\downarrow}) + \min(J_a^{\downarrow}, J_b^{\uparrow}))$, TV comma, and realized boundary Pythagorean JSD comma $\kappa_{ab}(y)$ (`GenerativeFlock`).
  3. **Metabolic Yield & PCIe Packet Profile (`MetabolicProfile`):** Add `htod_bytes`/`dtoh_bytes` counters to `src/card/card.c:334-381`; report Q16 bits saved per vertex/edge born, per µs, and per PCIe byte, plus pre/post-compaction sawtooth tax.
  - *Acceptance:* `0` byte-parity drift when cartography is enabled; runs on RTX 4080 Super to map live organ eddies on `confirm_panel`, `specificity_panel`, and `exchange`.
- **19.B — Surgical Integrity & Plumbing Fixes:**
  - Fix `src/card/kernel.h:24` (`word` -> `size_t` matching `card.c:146`).
  - Fix `src/holarchy/causal.c:800-831` (`io_place_cf` serialize full active multi-op flock -> add mid-continuation save/resume parity test).
  - Fix `src/holarchy/causal.c:124-128` (`CF_END_REST` sub-symbol tracking so `'.'` vs `'\n'` stops stop splitting 60/40 on `exchange.tsv`, targeting `>55/64` free `joint_period`!).
  - Fix `src/athena/athena.c:219,369` (persist/recompute `lend_most`/`stretch_most`/`hold.window`) and `programs/athena.c:378-384` (`run_talk` builds `Crossing`/`Locale` index cleanly).
  - Merge dual CUDA contexts (`a->eye` -> 2nd `CUstream` on `a->card`, saving ~400 MiB VRAM).
  - Calibrate `Simplex` tube prior inertia (`K=65536` pseudo-count stiffness -> exact count-1 Dirichlet/KT prior in Q16 scale, gated against `reference/SIMPLEX.txt` / confirmation compression).

### STAGE 20 — Elastic Dynamic Fiber/Place Runtime & Unified Single-Law Wave
**Goal:** Kill hand-set `places = 16384`, kill 128 MiB destructive shard-chopping, and unify the 3 incompatible wave laws (`athena_hear_places`, `athena_hear`, `athena_say`) + `Field` into ONE GPU-resident morphodynamic runtime.
- **20.A — Dynamic `RuntimeCap` + Elastic `FiberPool` (`src/athena/fiber_pool.{h,c}`):**
  - Derive elastic concurrency $L^*$ dynamically from `card_processors`, `card_resident`, `card_spare`, `crew_size` (zero power-of-2 requirement; self-tuned every epoch by `gpu_ns` vs `host_ns`: on 4080 Super + 7900X lands at ~`2,560–3,840`, saving ~900 MiB `at_lanes` VRAM, fitting 64 MB L3, raising `deep_most` `231 -> 374+`, and giving 4–8× longer continuous episode memory!).
  - Add 15-line GPU kernel **`simplex_moment_retire`** (`moment.card.c`) + host per-lane retirement (`hold_retire_place`, `causal_place_retire`, `steps_place_retire`, `holarchy_lane_retire`): when ANY lane reaches its natural episode end, ONLY that lane retires and binds the next unbroken episode — zero global stalls, zero mid-chapter slicing!
  - Warp-cohort grouping (32 lanes/warp sharing `(modality, horizon)`) to eliminate SIMT divergence in `moment.card.c`.
  - Concurrency-agnostic checkpoint (`athena-state-b`): portable across RTX 4080 Super, Colab L4/T4, and CPU stand-in.
  - Streaming chunked GPU compaction (`compact_laid` after `lanes_retire`) expanding 4080 Super safe ceiling from `25.2M` to `34–38M` vertices.
- **20.B — Unified Single-Law Mixed-Mode Field & Flock Port Consensus:**
  - Fuse `Field`'s 4 modes (`OBSERVE`, `NAVIGATE`, `PROBE`, `PROPOSE`) directly onto live `Laid` GPU memory (`mode_d[L_max]` gating write kernels + in-place `field_fiber_pick_laid`, eliminating `field_snap_freeze` copy/re-upload!). Interactive `athena talk` runs live on lane 0 with zero teardown.
  - **One Commutative Flock Port Law (`GenerativeFlock` + `MultiplicativeOdds` + `BoundaryDuality`):** Replace sequential registration-order `simplex_tell` + 10 write-only `resolve()` hacks (`durations`, `hi_mu/hi_it`, `apart` gagging) with ONE precision-weighted boundary fusion interface active in BOTH hearing and writing so all 7+ organs earn live prequential credit on identical `clamped`/`free` crossing math!
  - **Global *Solve et Coagula* Memory Economy:** Replace 5 hardcoded organ caps (`budget`, `max_laws`, `max_vocab`, `MEM_DEFAULT_*`, uncompacted `Membrane.seq`/`Rings.figure`) with one unified RSS/VRAM watermark evicting lowest marginal bits-saved-per-byte across every organ.

### STAGE 21 — Transverse Functional Coset Highway, Full Cross-Modal Membrane & Unbounded Algebraic Organs
**Goal:** Bridge the #1 missing geometric axis from the Dec 9 recomposition so `Simplex`, `CausalFaces`, `Registers`, `Bridge`, and `Membrane` generalize across *functional equivalence classes* instead of isolated literal spellings.
- **21.A — Exact Bit-Plane `CosetAtlas` (`src/hold/coset.{h,c,card.c}`):**
  - **Orthogonal to vertical `Simplex` (zero destructive vertex fusion).** Uses `src/planes/` bit-sliced arithmetic on CPU/GPU (`planes.card.c` activated!).
  - **Zero hand-set coset or anchor caps:** Anchor bit-vector width and MDL divisive decision-tree depth grow/prune strictly whenever bilateral flank MDL surplus $> 0$ under the global memory budget (singleton anchors protect structural glue).
  - Bilateral + return-period + cross-modal (`modal_any`) signature with deterministic zero-shot online coset assignment for unseen synonyms, operators, and code identifiers.
  - **Wiring (100% $2^{32}$ wave-conserving):**
    1. `Simplex L1`: parallel `quotient_m` injects via **`simplex_lend_escape` + new GPU `J_ESCAPE`** (strictly after exact vertical contexts, strictly before stretches/ground — zero interference with memorized lexical contexts!).
    2. `FaceBridge`: 3rd provenance channel + unseen-word `coset_locale` Empirical Bayes backoff.
    3. `CausalFaces`: `CF_TAG_COSET_OP` middle tier between exact `op_id` and `CF_TAG_BIN_ANY` (unseen verb `handed` inherits `gave`'s relational law immediately!), replacing hardcoded `16,8,4,1` & `2×`/`1/2` abstention cliffs with prequential BMA + soft posteriors.
    4. `Registers`: activate dormant `r->class_of` / `cedges` / `ctally` (`holarchy.h:326-328`) with snapshot-safe `unit_coset`.
    5. `Membrane`: `MembraneCoset` fallback + export sensory `modal_any` co-occurrence back into `CosetAtlas`.
- **21.B — Close the Cross-Modal `Membrane` Loop & Unblind `Steps` / Holarchy Depth:**
  - Strip hardcoded ASCII `<= ' '` / `'\n'` from `membrane.c` (consume `Holarchy.cut0`/`Registers.rest`); wire `membrane_tilt_words` & `Membrane.seq` into the unified Flock port so sensory streams drive symbolic generation symmetrically.
  - Remove `Steps` consecutive-run (`> log2(heard)`) and `<= bound`-byte gates (`ring.c:2997,3017`) using `Registers.rest` clause boundaries + inverted `(reveal,mark)` try index; extend `Steps` toward multiplicative/log-pitch lattices (`QuotientHolonomy`/`Farey`) for general products and rates.
  - Remove `hers.levels = 2` hard cap: allow Level $k+1$ birth whenever coset-routed Level-$k$ units yield positive MDL compression surplus.

### STAGE 22 — Friction-Driven Active Curriculum Ecology & Closed-Loop Autonomous Play
**Goal:** Replace passive uniform byte dumping with an active *Solve et Coagula* metabolic loop on local RTX 4080 Super + R9 7900X.
- Natural unbroken episode indexing (complete source files, book chapters, proofs, multi-turn dialogues, full audio/visual utterances) with deterministic golden-stride replay (`fib_coprime`, zero RNG).
- Contrastive minimal-pair & paraphrase enrichment episodes (varied verbs/nouns/variable names in matched frames) designed specifically to saturate `CosetAtlas` and `CausalFaces` in tens of megabytes instead of gigabytes.
- Exact integer friction-plasticity packet routing via `simplex_deal` (Bresenham/sigma-delta herding weighted by `MobilityStrat` non-laminar mobility × `CommaTensor` inter-organ friction × `Warrant` plasticity yield — pure noise gets zero plasticity bonus; floor prevents forgetting).
- Laminar host fast-path (`H_FLOW > W - W/16` & `CUT_WORD` skips deep trie lookups in `Registers`/`CausalFaces`, cutting host CPU time ~45–60% with zero exactness loss).
- Closed-loop `PROPOSE` + `field_seal(PROV_EXTERNAL, VERDICT_ACCEPT)` interactive training episodes running natively alongside background ingestion on `FiberPool`.

---

## 5. STANDING VERIFICATION INVARIANTS FOR EVERY STAGE
1. **Bit-exact gates:** `make CARD_ARCH=sm_89 check-card` (local 4080 Super) / `sm_75` (Colab T4), full ASan/UBSan `make check`, `tools/test_transport.py`, `python3 tools/size_check.py` (`library_literals`, `library_fixed_words`, `library_signed_types` = `0` over).
2. **Non-averaged cartography gate (from Stage 19 onward):** Every change judged jointly on stratified `MobilityStrat` (laminar / structural / commit-fork), `CommaTensor` inter-organ friction reduction, prompt-exchange within-source specificity, zero-occurrence relational transfer (`exchange_novel`), cross-modal transfer, and metabolic yield per byte/µs — NEVER scalar `bpb` alone.
3. **Strict privacy boundary:** Public datasets ONLY on Colab; private curricula (`dialogue`, `acts`, `harness`, `cv5_4g`) stay strictly on local RTX 4080 Super + R9 7900X.
