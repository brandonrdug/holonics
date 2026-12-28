# Holonics Lean-to-C23 & Organ-Wiring Obligation Registry

This file is machine-checked on every `make check` by `tools/obligation_check.py`.
No proved Lean 4 mathematical family and no C23 library source file under `src/` may remain untracked, silently unwired, or quietly violated.

Status vocabulary:
- `WIRED_LIVE` — Active in production `Athena`, backed by a Lean↔C conformance test.
- `INSTRUMENTED` — Computed in exact zero-float C23 instruments (`carto.c`, `geom_audit.c`, `panel.c`, `athena geom`), backed by a Lean↔C conformance test.
- `SCHEDULED_S35` — Explicitly scheduled for Stage 35 organ unification & Lean-faithful resonance refactor.
- `SCHEDULED_S36` — Explicitly scheduled for Stage 36 bandwidth unlock & `ContourCarrier` noise plasticity.
- `SCHEDULED_S37` — Explicitly scheduled for Stage 37 closed-loop continuous agency (`Field` + `ObligationLedger` + `BoundaryFace`).
- `NON_ISOMORPHIC_PRUNED` — Explicitly documented as an overstretched metaphor rather than a computational isomorphism (never claim as implemented).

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
| L12_ZETA_SUSCEPTIBILITY | INSTRUMENTED | lean/HolonicsResearch/Aeon/Production/ZetaConstitutiveBounds.lean | canonical_quadruple_identity | src/simplex/simplex.c | simplex_wave_susceptibility | check_stage34 |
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
<!-- OBLIGATION_LEAN_END -->

## 2. Complete C23 Source Organ Registry (Every `src/*/*.c` Accounted For)

<!-- OBLIGATION_ORGANS_START -->
| c_file | status | role_or_stage |
|---|---|---|
| src/athena/athena.c | WIRED_LIVE | Top-level Athena lifecycle, streaming hooks, learned Membrane boundary callbacks |
| src/athena/carto.c | INSTRUMENTED | Stage 34 v2 non-averaging cartography: 12 live organs (incl. Resonance A1..LIVE + Born), susceptibility, 3-chart frustration |
| src/athena/fiber_pool.c | WIRED_LIVE | Elastic GPU fiber pool, L21 adaptive allocation, `ContourCarrier`, `ObligationLedger`, `BoundaryFace`, and full-Holarchy `athena_play_holarchy` |
| src/athena/geom_audit.c | INSTRUMENTED | Stage 34 zero-float Hodge-Stokes, Schur/DtN, Kunneth, Renewal Zeta, Adelic/Farey & Contour-Inflection engine |
| src/card/card.c | WIRED_LIVE | CUDA Driver API & CPU stand-in + Stage 34 0-byte reconciled PCIe phase breakdown (`card_io_breakdown`) |
| src/cores/cores.c | WIRED_LIVE | POSIX worker crew pool (`B`-moment batching barrier reduction scheduled in Stage 36) |
| src/holarchy/actions.c | WIRED_LIVE | Typed operator action composition in `Holarchy` |
| src/holarchy/exposure.c | WIRED_LIVE | Exact integer adaptive exposure clocks & warrants |
| src/holarchy/holarchy.c | WIRED_LIVE | Multi-level hierarchy, Registers, Lending, organic level growth, GPU/CPU `J_ESCAPE`, live `on_unit` crossing clock hook |
| src/holarchy/locale.c | WIRED_LIVE | Prompt-relative locale evidence & Stage 35 live one-sided intra-word `locale_veto_drive` unified with `Resonance.mu_unit` |
| src/holarchy/prerequisites.c | WIRED_LIVE | Conditional prerequisite discovery in `Registers` |
| src/holarchy/recurrence.c | WIRED_LIVE | Dirichlet multi-lag recurrence law |
| src/holarchy/resonance.c | WIRED_LIVE | FiberedResonance unified bridge (Stage 35: negative-net LoC, leaf-bounded `doobTrie_harmonic`, `vocation_compromise_optimum`, `[L,U]` + `WithdrawalRadius`, empirical `tau_scat`, dynamic `M` & `rel_pool`, `live_trace().close`) |
| src/hold/columns.c | WIRED_LIVE | Shared ground column & absence bitfield accounting |
| src/hold/coset.c | WIRED_LIVE | Divisive PMI CosetAtlas & live CPU/GPU `J_ESCAPE` escape lending |
| src/hold/crossing.c | WIRED_LIVE | Address-priced ordered-contact retrieval & corroborated `hold_complete` fallback wired in `Resonance` |
| src/hold/hold.c | WIRED_LIVE | MDL divisive sheet clustering & Markov transition table `trans` |
| src/hold/hold.card.c | WIRED_LIVE | NVPTX/CPU stand-in kernels for `Hold` |
| src/hold/impedance.c | WIRED_LIVE | Leave-one-out directed structural junction walls `hold_interfaces`/`hold_wall`/`hold_phrase` wired in `Resonance` |
| src/number/number.c | WIRED_LIVE | Exact arbitrary-precision integer arithmetic & packed `Records` |
| src/planes/planes.c | WIRED_LIVE | Bit-plane place-value representation for `Steps` |
| src/planes/planes.card.c | INSTRUMENTED | GPU bit-plane carry-tower verified bit-for-bit over 262,144 lanes (`numbers card`); `Simplex` uses native 64-bit `Pack` words (`planes.h` inline in `crossing.c`) |
| src/ring/ring.c | WIRED_LIVE | `Steps` modular place-value algebra & `Rings` raster/turn vision |
| src/ring/ring.card.c | WIRED_LIVE | NVPTX/CPU stand-in kernels for `Rings` |
| src/simplex/field.c | WIRED_LIVE | 4-mode `Field` (`OBSERVE`/`NAVIGATE`/`PROBE`/`PROPOSE`) + `FieldProposalSet` causal barrier + `PROV_EXTERNAL` seals + `field_commit_with` wired onto full `Holarchy` (`athena_play_holarchy`) |
| src/simplex/field.card.c | WIRED_LIVE | GPU-resident `Field` dense `ext_drive` (`athena_play_holarchy`) & sparse CDF free selection (`athena_play_sparse_upper`) kernels wired live on RTX card & CPU stand-in |
| src/simplex/moment.card.c | WIRED_LIVE | GPU `Simplex` moment & compaction kernels (Stage 36: compact `S_LENT` unpack, 1-word packed `o->y` + `skip`, 2-word packed `o->heard`, zero-PCIe `told_n` clear, persistent `stay_laid` VRAM, inflection-weighted `leaf_bin`) |
| src/simplex/simplex.c | WIRED_LIVE | Core variable-order `Simplex` medium (Stage 34: exact `BoundaryDuality`, `simplex_wave_susceptibility`, PCIe tags) |
| src/simplex/simplex.card.c | WIRED_LIVE | GPU writing & sweep kernels for `Simplex` |
| src/transport/alignment.c | WIRED_LIVE | Cross-clock delay registration `Alignment` wired live inside `Membrane` (`membran3`) |
| src/transport/cohort.c | WIRED_LIVE | Retroactive population/cohort drift split `Cohorts` wired live inside `Membrane` (`membran3`) |
| src/transport/comparison.c | WIRED_LIVE | Directed edge-covector `Comparisons`/`Sheets` wired via `Rings` and `Membrane.cohorts` across modalities |
| src/transport/hearing.c | WIRED_LIVE | Turn-based sensory hearing peer wired to `Rings` |
| src/transport/live.c | WIRED_LIVE | Pointed Levy-area `Live` receptor (`live_trace().close` + `[L,U]`/`WithdrawalRadius` in `Resonance`, `live_boundary_face` wired into `ObligationLedger` + `BoundaryFace`) |
| src/transport/membrane.c | WIRED_LIVE | Symmetric cross-modal `Membrane` (`membrane_tilt_words` live in `Athena`, live `m->seq` query, arbitrary sensory grades, `Cohorts` + `Alignment`, `membran3`) |
| src/transport/recall.c | WIRED_LIVE | Crossing-clock dyadic lag-law `UnitAge` `Knower` wired live in `Athena` (`athena-state-e`, preserves GPU `deferred` overlap) |
| src/transport/relation.c | WIRED_LIVE | Paired-instrument invariant directions `Relation` wired live via `Alignment` in `Membrane` and `Crossing` in `Resonance` |
| src/transport/transport.c | WIRED_LIVE | Ordered contact trails, antisymmetric Levy areas, `Evidence`/`preserve` MDL law |
| src/transport/transport.card.c | WIRED_LIVE | GPU contact Gram (`transport_dot`) & `Comparisons` (`comparison_parts`/`sum`/`learn`) wired live inside `Membrane` (`membrane_attach_card`, `membrane_gram_refresh`) |
<!-- OBLIGATION_ORGANS_END -->

## 3. Explicitly Pruned Non-Isomorphic Metaphors
- **Literal Riemann Hypothesis / Arakelov heights / prime-factoring $W=2^{32}$ weights:** `PlaceLedger.lean` notes the coupling at the word "archimedean" is a name match; `geom_audit` applies `PlaceLedger` `(arch, fin)` heights **strictly** to natural reduced transition count ratios $c_{ij}/c_{ji}$, never to $W=2^{32}$-quantized probabilities.
- **Calling `Simplex.Face` a simplicial 2-face:** `Simplex.Face` is a binary suffix-extension trie node; true oriented 2-cells with $d_1 d_0 = 0$ live in `src/athena/geom_audit.c`.
- **Calling `transport/membrane.c` the `Objects/Membrane.lean` DtN operator:** `transport/membrane.c` is a prototype-Gram cross-modal encoder; the exact Schur/DtN boundary operator $\Lambda_{\text{DN}} = D - CA^{-1}B$ lives in `geom_dtn_analyze()`.
- **Literal cosmological dark matter / four physical forces / vacuum Maxwell $(\varepsilon, \mu)$:** Measured strictly via concrete operational quantities (`harmonic_share`, `omission_odds`, `constit_Z`, `power_trans`).
