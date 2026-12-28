# Holonics Lean-to-C23 & Organ-Wiring Obligation Registry

Machine-checked by `tools/obligation_check.py` (function-level BFS rooted at `programs/athena.c` and `programs/panel.c`).

Statuses: `WIRED_LIVE` (production-reachable & causally active), `MULTIMODAL_LIVE` (production-reachable on sensory runs), `INSTRUMENTED` (offline zero-float audit), `LAB_ONLY` (test-program only), `DORMANT_OR_WRITE_ONLY` (unlaunched, write-only, or prod-banned), `SCHEDULED_S40` (Stage 40 promotion), `NON_ISOMORPHIC_PRUNED` (explicitly pruned metaphor).

## 1. Lean-to-C23 Mathematical Obligations

<!-- OBLIGATION_LEAN_START -->
| id | status | lean_file | lean_theorem | c_file | c_symbol | test_symbol |
|---|---|---|---|---|---|---|
| L01_BOUNDARY_DUALITY | WIRED_LIVE | lean/HolonicsResearch/HNN/BoundaryDuality.lean | split_law_breaks_duality | src/simplex/simplex.c | born_readout | check_stage34 |
| L02_HODGE_RECEIVER | INSTRUMENTED | lean/Holonics/Foundation/HodgeReceiver.lean | hodge_decomposition | src/athena/geom_audit.c | geom_hodge_analyze | check_stage34 |
| L03_HODGE_TIME | INSTRUMENTED | lean/Holonics/Aeon/Production/HodgeTime.lean | hollowTriangle_winding_not_boundary_determined | src/athena/geom_audit.c | geom_hodge_analyze | check_stage34 |
| L04_DISCRETE_HODGE | INSTRUMENTED | lean/HolonicsResearch/HNN/DiscreteHodge.lean | hodge_orthogonality | src/athena/geom_audit.c | geom_hodge_analyze | check_stage34 |
| L05_FACE_CURRENTS | INSTRUMENTED | lean/HolonicsResearch/HNN/FaceCurrents.lean | dissipation | src/athena/geom_audit.c | geom_hodge_analyze | check_stage34 |
| L06_DTN_MEMBRANE | INSTRUMENTED | lean/Holonics/Objects/Membrane.lean | series_path_dtn | src/athena/geom_audit.c | geom_dtn_analyze | check_stage34 |
| L07_DTN_TUBE_TOWER | INSTRUMENTED | lean/HolonicsResearch/Holon/DtNTubeTower.lean | neck_rank | src/athena/geom_audit.c | geom_dtn_analyze | check_stage34 |
| L08_FACES_ON_CYCLES | INSTRUMENTED | lean/HolonicsResearch/Compression/FacesOnCycles.lean | square_zero_iff_separable | src/athena/geom_audit.c | geom_kunneth_matrix | check_stage34 |
| L09_CHART_SUBMODULARITY | INSTRUMENTED | lean/HolonicsResearch/HNN/ChartSubmodularity.lean | three_lines_frustration_witness | src/athena/carto.c | frust3_triples | check_stage34 |
| L10_ZETA_TRACES | INSTRUMENTED | lean/Holonics/Aeon/Production/Zeta.lean | transferDet_derivative | src/athena/geom_audit.c | geom_zeta_matrix | check_stage34 |
| L11_RETURN_SCALES | INSTRUMENTED | lean/HolonicsResearch/Aeon/Production/ReturnScales.lean | renewal_curvature | src/athena/geom_audit.c | geom_zeta_returns | check_stage34 |
| L12_ZETA_SUSCEPTIBILITY | WIRED_LIVE | lean/HolonicsResearch/Aeon/Production/ZetaConstitutiveBounds.lean | canonical_quadruple_identity | src/simplex/simplex.c | simplex_wave_susceptibility | check_stage40 |
| L13_FAREY_UNIMODULAR | INSTRUMENTED | lean/HolonicsResearch/Geometry/Farey.lean | theMediantConditionIsUnimodularity | src/athena/geom_audit.c | geom_farey_convergent | check_stage34 |
| L14_PHASE_CARRY | INSTRUMENTED | lean/Holonics/Geometry/PhaseCarry.lean | carry_cocycle | src/athena/geom_audit.c | carry_noncoboundary_cert | check_stage34 |
| L15_PLACE_LEDGER_NATURAL | INSTRUMENTED | lean/HolonicsResearch/Geometry/PlaceLedger.lean | height | src/athena/geom_audit.c | mean_arch_lg_q16 | check_stage34 |
| L16_EXCHANGE_CHIRAL3 | INSTRUMENTED | lean/HolonicsResearch/HNN/ExchangeWitness.lean | blind_swaps | tools/stage34_hard_eval.py | chiral_3cycle | check_stage34 |
| L17_FIBERED_RESONANCE | WIRED_LIVE | lean/HolonicsResearch/HNN/FiberedResonance.lean | doobTrie_harmonic | src/holarchy/resonance.c | resonance_apply | check_stage35 |
| L18_GENERATIVE_FLOCK | WIRED_LIVE | lean/HolonicsResearch/Aeon/Production/GenerativeFlock.lean | vocation_compromise_optimum | src/holarchy/resonance.c | resonance_vocation_compromise | check_stage35 |
| L19_CONTINUATION_EVIDENCE | WIRED_LIVE | lean/HolonicsResearch/HNN/ContinuationEvidence.lean | guard_iff | src/holarchy/resonance.c | op_certified | check_stage35 |
| L20_WITHDRAWAL_RADIUS | WIRED_LIVE | lean/HolonicsResearch/HNN/WithdrawalRadius.lean | radius | src/holarchy/resonance.c | resonance_withdrawal_radius | check_stage35 |
| L21_ADAPTIVE_BANDWIDTH | WIRED_LIVE | lean/HolonicsResearch/Aeon/Production/AdaptiveBandwidthCascade.lean | adaptive_strictly_beats_lockstep | src/athena/fiber_pool.c | athena_sqrt_allocation | check_stage36 |
| L22_PADIC_CARRY_TOWER | WIRED_LIVE | lean/HolonicsResearch/Foundation/CarryTower.lean | fibre_card | src/number/number.c | count_close | check_stage35 |
| L23_PRUNED_METAPHORS | NON_ISOMORPHIC_PRUNED | lean/HolonicsResearch/Geometry/PlaceLedger.lean | archFactor | - | - | - |
| L24_RETURN_QUOTIENT | WIRED_LIVE | lean/HolonicsResearch/HNN/ReturnQuotient.lean | preservation | src/simplex/simplex.c | simplex_compact | check_stage40 |
| L25_TRANSFER_PRICE | WIRED_LIVE | lean/HolonicsResearch/Aeon/Production/TransferPrice.lean | earned_iff | src/holarchy/holarchy.c | holarchy_transfer_price_earned | check_stage40 |
<!-- OBLIGATION_LEAN_END -->

## 2. Complete C23 Source Organ Registry (All `src/*/*.c`)

<!-- OBLIGATION_ORGANS_START -->
| c_file | status | role_or_stage |
|---|---|---|
| src/athena/athena.c | WIRED_LIVE | Lifecycle, streaming hooks, Membrane callbacks |
| src/athena/carto.c | INSTRUMENTED | Cartography v2 (`athena ask carto=`) |
| src/athena/fiber_pool.c | WIRED_LIVE | Fiber pool, `ContourCarrier`, `ObligationLedger`, `BoundaryFace` (`play`/`ecology` S40) |
| src/athena/geom_audit.c | INSTRUMENTED | Zero-float Hodge/DtN/Kunneth/Zeta/Adelic audit (`athena geom`) |
| src/card/card.c | WIRED_LIVE | CUDA Driver API, CPU stand-in, PCIe phase accounting |
| src/cores/cores.c | WIRED_LIVE | POSIX worker crew pool |
| src/holarchy/actions.c | DORMANT_OR_WRITE_ONLY | Lab operator composition (prod-banned) |
| src/holarchy/exposure.c | WIRED_LIVE | Adaptive exposure clocks & warrants (`Registers`) |
| src/holarchy/holarchy.c | WIRED_LIVE | Multi-level Holarchy, Registers, Lending, organic growth |
| src/holarchy/joint.c | SCHEDULED_E2 | Epoch 2 `CoupledJoint` Cayley action, positional move & bit-plane organ (Track T2) |
| src/holarchy/locale.c | WIRED_LIVE | Prompt-relative locale & `locale_veto_drive` (`Resonance.mu_unit`) |
| src/holarchy/pins.c | SCHEDULED_E2 | Epoch 2 `PinStack` Hodge/DtN closed-mode & mutual-loss circulation (Track T3) |
| src/holarchy/prerequisites.c | DORMANT_OR_WRITE_ONLY | Lab prerequisite discovery (prod-banned) |
| src/holarchy/recurrence.c | WIRED_LIVE | Dirichlet multi-lag recurrence (`Registers`) |
| src/holarchy/resonance.c | WIRED_LIVE | `FiberedResonance` (prompt-anchored macro-basin anti-poisoning, `doobTrie_harmonic`) |
| src/hold/columns.c | WIRED_LIVE | Shared ground column & absence bitfields |
| src/hold/coset.c | WIRED_LIVE | Divisive PMI CosetAtlas & CPU/GPU `J_ESCAPE` |
| src/hold/crossing.c | WIRED_LIVE | Address-priced ordered-contact retrieval (`hold_index`/`hold_duration`) |
| src/hold/hold.c | WIRED_LIVE | MDL sheet clustering & Markov transition table |
| src/hold/hold.card.c | WIRED_LIVE | NVPTX/CPU kernels for `Hold` (`hold_grow`) |
| src/hold/impedance.c | WIRED_LIVE | Leave-one-out structural junction walls (`Resonance`) |
| src/number/number.c | WIRED_LIVE | Exact arbitrary-precision arithmetic & `Records`/`Quota` |
| src/planes/planes.c | LAB_ONLY | Bit-plane carry-tower unit routines (`programs/numbers.c`) |
| src/planes/planes.card.c | LAB_ONLY | GPU bit-plane carry-tower kernels (`programs/numbers.c`) |
| src/ring/ring.c | WIRED_LIVE | `Steps` (`reg.any` rest filter + `bound^2` cap), `Counters`, `Rings` |
| src/ring/ring.card.c | MULTIMODAL_LIVE | NVPTX/CPU kernels for `Rings` (sensory turns `0..7`) |
| src/simplex/field.c | WIRED_LIVE | 4-mode `Field` & `PROV_EXTERNAL` seals (live in `athena play` via incremental `athena_play_holarchy`) |
| src/simplex/field.card.c | WIRED_LIVE | GPU-resident `Field` kernels (live in `athena play` via incremental `AthenaRolloutSnap`) |
| src/simplex/moment.card.c | WIRED_LIVE | Production GPU `Simplex` moment & compaction kernels |
| src/simplex/simplex.c | WIRED_LIVE | Core `Simplex` (`BoundaryDuality`, `simplex_wave_susceptibility`, `simplex_prune_unheard`) |
| src/simplex/simplex.card.c | DORMANT_OR_WRITE_ONLY | Loaded into VRAM, unlaunched in prod (`simplex_init` passes `NULL`) |
| src/transport/alignment.c | DORMANT_OR_WRITE_ONLY | Cross-clock delay registration written in `Membrane`, unread |
| src/transport/cohort.c | MULTIMODAL_LIVE | Retroactive cohort split inside `Membrane` |
| src/transport/comparison.c | MULTIMODAL_LIVE | Edge-covector `Comparisons`/`Sheets` (`Hearing`/`Membrane`) |
| src/transport/hearing.c | MULTIMODAL_LIVE | Sensory hearing peer (`Rings`) |
| src/transport/live.c | WIRED_LIVE | Pointed Levy-area `Live` (`RES_D_LIVE`, `live_boundary_face`) |
| src/transport/membrane.c | MULTIMODAL_LIVE | Symmetric cross-modal `Membrane` (`membrane_tilt_words`) |
| src/transport/recall.c | WIRED_LIVE | Paired-Doob `UnitAge` `Knower` (`athena-state-e`; `Recall` lab-only) |
| src/transport/relation.c | DORMANT_OR_WRITE_ONLY | Paired directions (write-only via `Alignment`, rare fallback) |
| src/transport/transport.c | MULTIMODAL_LIVE | Contact trails, Levy areas (`transport_root` live on text) |
| src/transport/transport.card.c | MULTIMODAL_LIVE | GPU contact Gram & `Comparisons` (`Hearing`/`Membrane`) |
<!-- OBLIGATION_ORGANS_END -->

## 3. Pruned Non-Isomorphic Metaphors
- **Riemann/Arakelov on quantized $W=2^{32}$:** `PlaceLedger` heights apply strictly to reduced transition ratios $c_{ij}/c_{ji}$.
- **`Simplex.Face` as 2-cell:** `Simplex.Face` is a suffix trie node; oriented 2-cells live in `src/athena/geom_audit.c`.
- **`transport/membrane.c` as DtN:** `membrane.c` is prototype-Gram cross-modal encoding; Schur/DtN lives in `geom_dtn_analyze()`.
- **Cosmology/vacuum forces:** Measured strictly via operational quantities (`harmonic_share`, `omission_odds`, `constit_Z`, `power_trans`).
