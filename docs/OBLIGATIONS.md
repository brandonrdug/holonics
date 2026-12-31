# Holonics Lean-to-C23 & Organ-Wiring Registry

Checked by `tools/obligation_check.py` (BFS from `programs/{athena,panel}.c`). Statuses: `WIRED_LIVE`, `MULTIMODAL_LIVE`, `INSTRUMENTED`, `LAB_ONLY`, `DORMANT_OR_WRITE_ONLY`, `SCHEDULED_E2`, `NON_ISOMORPHIC_PRUNED`.

## 1. Lean-to-C23 Obligations

<!-- OBLIGATION_LEAN_START -->
| id | status | lean_file | lean_theorem | c_file | c_symbol | test_symbol |
|---|---|---|---|---|---|---|
| L01_BOUNDARY_DUALITY | WIRED_LIVE | lean/HolonicsResearch/HNN/BoundaryDuality.lean | split_law_breaks_duality | src/simplex/simplex.c | simplex_clamp | check_unified |
| L02_HODGE_RECEIVER | INSTRUMENTED | lean/Holonics/Foundation/HodgeReceiver.lean | hodge_decomposition | src/athena/geom_audit.c | geom_hodge_analyze | check_stage34 |
| L03_HODGE_TIME | INSTRUMENTED | lean/Holonics/Aeon/Production/HodgeTime.lean | hollowTriangle_winding_not_boundary_determined | src/athena/geom_audit.c | geom_hodge_analyze | check_stage34 |
| L04_DISCRETE_HODGE | INSTRUMENTED | lean/HolonicsResearch/HNN/DiscreteHodge.lean | hodge_orthogonality | src/athena/geom_audit.c | geom_hodge_analyze | check_stage34 |
| L05_FACE_CURRENTS | WIRED_LIVE | lean/HolonicsResearch/HNN/FaceCurrents.lean | dissipation | src/holarchy/pins.c | pin_circulate_select | check_epoch2 |
| L06_DTN_MEMBRANE | WIRED_LIVE | lean/Holonics/Objects/Membrane.lean | series_path_dtn | src/holarchy/holarchy.c | scope_table_step | check_stage34 |
| L07_DTN_TUBE_TOWER | WIRED_LIVE | lean/HolonicsResearch/Holon/DtNTubeTower.lean | neck_rank | src/holarchy/resonance.c | rel_frame_close_scope | check_stage34 |
| L08_FACES_ON_CYCLES | INSTRUMENTED | lean/HolonicsResearch/Compression/FacesOnCycles.lean | square_zero_iff_separable | src/athena/geom_audit.c | geom_kunneth_matrix | check_stage34 |
| L09_CHART_SUBMODULARITY | WIRED_LIVE | lean/HolonicsResearch/HNN/ChartSubmodularity.lean | three_lines_frustration_witness | src/holarchy/resonance.c | flock_marginal | check_epoch2 |
| L10_ZETA_TRACES | INSTRUMENTED | lean/Holonics/Aeon/Production/Zeta.lean | transferDet_derivative | src/athena/geom_audit.c | geom_zeta_matrix | check_stage34 |
| L11_RETURN_SCALES | WIRED_LIVE | lean/HolonicsResearch/Aeon/Production/ReturnScales.lean | renewal_curvature | src/holarchy/pins.c | smith_renewal_curve | check_v4 |
| L12_ZETA_SUSCEPTIBILITY | WIRED_LIVE | lean/HolonicsResearch/Aeon/Production/ZetaConstitutiveBounds.lean | canonical_quadruple_identity | src/simplex/simplex.c | simplex_wave_susceptibility | check_stage40 |
| L13_FAREY_UNIMODULAR | INSTRUMENTED | lean/HolonicsResearch/Geometry/Farey.lean | theMediantConditionIsUnimodularity | src/athena/geom_audit.c | geom_farey_convergent | check_stage34 |
| L14_PHASE_CARRY | WIRED_LIVE | lean/Holonics/Geometry/PhaseCarry.lean | carry_cocycle | src/holarchy/shape_chart.c | sh_format_int_chart | check_stage34 |
| L15_PLACE_LEDGER_NATURAL | INSTRUMENTED | lean/HolonicsResearch/Geometry/PlaceLedger.lean | height | src/athena/geom_audit.c | mean_arch_lg_q16 | check_stage34 |
| L16_EXCHANGE_CHIRAL3 | WIRED_LIVE | lean/HolonicsResearch/HNN/ExchangeWitness.lean | blind_swaps | src/holarchy/pins.c | pin_stack_observe | check_epoch2 |
| L17_FIBERED_RESONANCE | WIRED_LIVE | lean/HolonicsResearch/HNN/FiberedResonance.lean | doobTrie_harmonic | src/holarchy/resonance.c | resonance_apply | check_stage35 |
| L18_GENERATIVE_FLOCK | WIRED_LIVE | lean/HolonicsResearch/Aeon/Production/GenerativeFlock.lean | vocation_compromise_optimum | src/holarchy/resonance.c | resonance_vocation_compromise | check_stage35 |
| L19_CONTINUATION_EVIDENCE | WIRED_LIVE | lean/HolonicsResearch/HNN/ContinuationEvidence.lean | guard_iff | src/holarchy/resonance.c | op_certified | check_stage35 |
| L20_WITHDRAWAL_RADIUS | WIRED_LIVE | lean/HolonicsResearch/HNN/WithdrawalRadius.lean | radius | src/holarchy/resonance.c | resonance_withdrawal_radius | check_stage35 |
| L21_ADAPTIVE_BANDWIDTH | WIRED_LIVE | lean/HolonicsResearch/Aeon/Production/AdaptiveBandwidthCascade.lean | adaptive_strictly_beats_lockstep | src/athena/fiber_pool.c | athena_sqrt_allocation | check_stage36 |
| L22_PADIC_CARRY_TOWER | WIRED_LIVE | lean/HolonicsResearch/Foundation/CarryTower.lean | fibre_card | src/number/number.c | count_close | check_stage35 |
| L23_PRUNED_METAPHORS | NON_ISOMORPHIC_PRUNED | lean/HolonicsResearch/Geometry/PlaceLedger.lean | archFactor | - | - | - |
| L24_RETURN_QUOTIENT | WIRED_LIVE | lean/HolonicsResearch/HNN/ReturnQuotient.lean | preservation | src/simplex/simplex.c | simplex_compact | check_stage40 |
| L25_TRANSFER_PRICE | WIRED_LIVE | lean/HolonicsResearch/Aeon/Production/TransferPrice.lean | earned_iff | src/holarchy/holarchy.c | transfer_price_of | check_stage40 |
| L26_NORMAL_PHASES | WIRED_LIVE | lean/HolonicsResearch/HNN/NormalPhases.lean | normal_iff_defect | src/hold/coset.c | coset_assign_phase_online | check_epoch2 |
| L27_WINDOW_RADIX | INSTRUMENTED | lean/HolonicsResearch/HNN/WindowTest.lean | short_questions | src/athena/geom_audit.c | geom_audit_normal | check_epoch2 |
| L28_EFFECTIVE_TENSION | WIRED_LIVE | lean/HolonicsResearch/HNN/EffectiveTension.lean | tension_le_residual | src/athena/fiber_pool.c | athena_sqrt_allocation | check_epoch2 |
| L29_HANDED_MUTUAL_LOSS | WIRED_LIVE | lean/HolonicsResearch/HNN/HandedCycle.lean | three_state_cycle_has_a_hand | src/holarchy/pins.c | pin_circulate_select | check_epoch2 |
| L30_PLAY_ANSWERED_ACT | WIRED_LIVE | lean/HolonicsResearch/Foundation/Play.lean | joint_probe_reads_weave | src/athena/fiber_pool.c | athena_play_answered | check_epoch2 |
| L31_UNFOLDING_TABLE_CHAIN | WIRED_LIVE | lean/HolonicsResearch/Mathematics/Unfolding.lean | operand_lt | src/holarchy/shape_engine.c | shape_knower | check_epoch2 |
| L32_DYNAMIC_PRECISION | WIRED_LIVE | lean/HolonicsResearch/Foundation/DynamicPrecision.lean | ziv_orders_pair | src/number/chart.c | chart_ziv_order | - |
| L33_LOG_CHART_ENCLOSURE | WIRED_LIVE | lean/HolonicsResearch/HNN/LogChartEnclosure.lean | logAdd_tail_certificate | src/number/chart.c | chart_log2_add | - |
| L34_PARTFLAG_METRIC | INSTRUMENTED | lean/HolonicsResearch/HNN/PartitionFlagMetric.lean | chartDefect_eq_zero_of_isChart | src/athena/geom_audit.c | geom_partition_flag_analyze | - |
| L35_LIOUVILLE_PLACE | INSTRUMENTED | lean/HolonicsResearch/Geometry/LiouvillePlaceConservation.lean | height_eq_loc_add_hid | src/athena/geom_audit.c | geom_liouville_analyze | - |
| L36_INVERSION_CASCADE | WIRED_LIVE | lean/HolonicsResearch/Computation/InversionCascade.lean | additive_cascade_le_product | src/athena/athena.c | athena_say | - |
| L37_HN_FILTRATION | WIRED_LIVE | lean/HolonicsResearch/HNN/HarderNarasimhanFiltration.lean | maximizer_antitone_and_slope | src/simplex/simplex.c | simplex_compact | check_stage40 |
| L38_CONTINUOUS_CREDIT | WIRED_LIVE | lean/HolonicsResearch/HNN/ContinuousCredit.lean | cont_conservation | src/simplex/simplex.c | lents_credit | - |
| L39_SPARSE_CHORD_TOWER | WIRED_LIVE | lean/HolonicsResearch/Aeon/Production/SparseChordTower.lean | chord_wake_mismatch_bound | src/athena/fiber_pool.c | athena_hear_stream | check_epoch34 |
| L40_SMITH_CHART | WIRED_LIVE | lean/HolonicsResearch/Physics/SmithChart.lean | gaussian_smith_exact | src/holarchy/pins.c | smith_cayley_q32 | check_v4 |
| L41_COHERENT_TRANSPORT | WIRED_LIVE | lean/HolonicsResearch/Physics/CoherentTransport.lean | band_gap_escape_and_duality | src/holarchy/resonance.c | gc_mul_chart | check_v4 |
| L42_SMOOTH_TOWER_PRECISION | WIRED_LIVE | lean/HolonicsResearch/Physics/SmoothTowerPrecision.lean | encLog2AddTail_sound | src/number/chart.c | chart_log2_add | check_v4 |
| L43_BITSTREAM_EMERGENCE | WIRED_LIVE | lean/HolonicsResearch/Physics/BitStreamEmergence.lean | otp_zero_false_cells | src/planes/planes.c | planes_tower_scan | - |
| L44_ADELIC_DIFFUSION | WIRED_LIVE | lean/HolonicsResearch/Physics/AdelicDiffusion.lean | adelic_coupled_update_hid_zero | src/holarchy/resonance.c | adelic_couple_faces | check_v4 |
| L45_REGIME_CONFINEMENT | WIRED_LIVE | lean/HolonicsResearch/Physics/RegimeConfinement.lean | regime_confinement_unified_sound | src/holarchy/resonance.c | res_phase_superpose | check_v4 |
| L46_ADAPTIVE_CARRIER_CLOSURE | WIRED_LIVE | lean/HolonicsResearch/Physics/AdaptiveCarrierClosure.lean | adaptive_carrier_closure_unified_sound | src/holarchy/shape_law.c | sh_bp_predict_tilt | check_v4 |
<!-- OBLIGATION_LEAN_END -->

## 2. C23 Source Organ Registry

<!-- OBLIGATION_ORGANS_START -->
| c_file | status | role_or_stage |
|---|---|---|
| src/athena/athena.c | WIRED_LIVE | Lifecycle, streaming, Membrane hooks |
| src/athena/carto.c | INSTRUMENTED | Cartography v2 |
| src/athena/codec.c | WIRED_LIVE | Zero-ASCII `PortCodec`/`BoundaryCodec`/`CutSR` |
| src/athena/fiber_pool.c | WIRED_LIVE | FiberPool, chord, play |
| src/athena/geom_audit.c | INSTRUMENTED | Microscopy v3 (`athena geom`) |
| src/card/card.c | WIRED_LIVE | CUDA Driver, CPU stand-in |
| src/cores/cores.c | WIRED_LIVE | POSIX crew pool |
| src/holarchy/actions.c | WIRED_LIVE | Cayley (`ShapeEngine`) |
| src/holarchy/exposure.c | WIRED_LIVE | Clocks (`Registers`) |
| src/holarchy/holarchy.c | WIRED_LIVE | Holarchy, Lending |
| src/holarchy/pins.c | WIRED_LIVE | `PinStack`, Flock |
| src/holarchy/prerequisites.c | WIRED_LIVE | Guards (`ShapeEngine`) |
| src/holarchy/resonance.c | WIRED_LIVE | `FiberedResonance` |
| src/holarchy/shape_chart.c | WIRED_LIVE | `AlphaChart`,`field61` |
| src/holarchy/shape_engine.c | WIRED_LIVE | `ShapeEngine`,`CutSR` |
| src/holarchy/shape_law.c | WIRED_LIVE | `ShapeLaw`,DAG |
| src/hold/columns.c | WIRED_LIVE | Column/absence bitfields |
| src/hold/coset.c | WIRED_LIVE | Divisive PMI CosetAtlas |
| src/hold/crossing.c | WIRED_LIVE | Ordered-contact retrieval |
| src/hold/hold.c | WIRED_LIVE | MDL sheet clustering |
| src/hold/hold.card.c | WIRED_LIVE | NVPTX/CPU `Hold` kernels |
| src/hold/impedance.c | WIRED_LIVE | Junction walls (`Resonance`) |
| src/number/chart.c | WIRED_LIVE | Dyadic enclosures & Ziv cuts |
| src/number/number.c | WIRED_LIVE | Dynamic-width `Count` arithmetic, `Quota` |
| src/planes/planes.c | WIRED_LIVE | Bit-plane laws (`ShapeEngine`) |
| src/planes/planes.card.c | WIRED_LIVE | GPU bit-sliced dyadic-tower front-end (`planes_tower_scan_blocks`) |
| src/ring/counters.c | WIRED_LIVE | Paired-delimiter `Counters` |
| src/ring/ring.card.c | MULTIMODAL_LIVE | GPU `Rings` kernels |
| src/ring/rings.c | MULTIMODAL_LIVE | Sensory `Rings` (`PortCodec`) |
| src/ring/steps.c | WIRED_LIVE | Arithmetic `Steps` |
| src/simplex/moment.card.c | WIRED_LIVE | GPU `Simplex` moments |
| src/simplex/simplex.c | WIRED_LIVE | Core `Simplex`, `BoundaryDuality` |
| src/transport/alignment.c | MULTIMODAL_LIVE | Cross-clock align (`Membrane`) |
| src/transport/cohort.c | MULTIMODAL_LIVE | Cohort split (`Membrane`) |
| src/transport/comparison.c | MULTIMODAL_LIVE | Edge-covector `Comparisons` |
| src/transport/hearing.c | MULTIMODAL_LIVE | Sensory hearing (`Rings`) |
| src/transport/live.c | WIRED_LIVE | Pointed Levy-area `Live` |
| src/transport/membrane.c | MULTIMODAL_LIVE | Cross-modal `Membrane` |
| src/transport/recall.c | WIRED_LIVE | `UnitAge` `Knower` |
| src/transport/relation.c | WIRED_LIVE | Linear relation (`Shape`/`Align`) |
| src/transport/transport.c | MULTIMODAL_LIVE | Contacts, Levy areas |
| src/transport/transport.card.c | MULTIMODAL_LIVE | GPU contact Gram |
<!-- OBLIGATION_ORGANS_END -->

## 3. Pruned Metaphors
- **Arakelov on $W=2^{32}$:** `PlaceLedger` uses reduced $c_{ij}/c_{ji}$ only.
- **`Simplex.Face` as 2-cell:** suffix node; 2-cells live in `geom_audit.c`.
- **`membrane.c` as DtN:** cross-modal Gram; DtN lives in `geom_dtn_analyze()`.
- **Cosmology/vacuum:** measured strictly via `harmonic_share`, `omission_odds`, `Z`, `Tpow`.
