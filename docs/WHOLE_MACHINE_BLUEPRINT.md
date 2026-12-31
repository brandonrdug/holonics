# HOLONICS / ATHENA MASTER ARCHITECTURAL BLUEPRINT & LONG-TERM PLAN

> **Canonical Living Plan (Holonics v2 `ScaleHolon` Architectural Reset):** Single persistent roadmap for Athena (`C23` + `NVPTX` + `Lean 4`), maintained beside [docs/OBLIGATIONS.md](OBLIGATIONS.md).
> **Non-Negotiable Laws:** Zero neural nets, zero IEEE floats (dynamic bit-fields with carried remainders & Ziv outward dyadic enclosures in `src/number/{typed.h,chart.{h,c}}` — never `"zero-float exact"`), zero RNG/seeds, zero hash constants, zero bare literals `> 1` without `SIZES.tsv` accounting (zero unary dial smuggling), exact pulse conservation, exact `BoundaryDuality` (`clamped == free`), exact `CPU == GPU == ASan/UBSan/LSan == TSan` parity, and **zero detached scalar governors (`G_authored`)**.

---

## 0. HISTORICAL EPOCH SUMMARY (STAGE 40 → `legacy-e34`, ARCHIVED BASELINE)

Stages 40–41 and Epochs 2.0–3.4 (`legacy-e34 = dcd13b941`) built the typed zero-float spine (`src/number/{typed,chart}`), hardware-native GPU pipeline (`7.30 MiB/s` GPU-only on RTX 4080 Super), continuous credit (`ContinuousCredit.lean`), `SparseChordTower.lean`, Microscopy v3, and `PinStack`/`CoupledJoint` primitives, while revealing that incremental patching grew `library_lines` to `72,077` without fixing word salad, `17.6×` state bloat, or `77.3%` host CPU drag. Section VI below owns the active **Holonics v2 (`ScaleHolon`) Architectural Reset**.

---

## I. THE COMPLETE THEORETICAL SPINE

Every mechanism in Athena descends from one Holon object `H = (K, ∂_A; Π; 𝒟; 𝓔; G; π)` ([ELEMENTARY_OBJECTS.md](ELEMENTARY_OBJECTS.md), `Holonics/Framework/HolonObject.lean`) and three unified pillars.

### I.1 Refusal of "Reward": Tension, Mutual Loss, Preservation, Self-Abnegation & Answered-Act Play

Scalar "reward" is refused as a jurisdictional defect (`G_authored`, `HolonicCultivationCharts.ScalarObjective.no_complete_descent_of_separator`). Four physical/information laws replace it:

| Law | Mathematical Formulation | Lean Owners | Live Architectural Role |
|---|---|---|---|
| **Tension** | Unresolved contact Schur complement $S = T - B H^+ B^\top$ + absorbable news share $s = T/(T+P)$ | `HNN/EffectiveTension`, `HNN/TensionDose`, `HNN/PoolFaceKyFan` | **Tension founds the face that carries it** and drives compute share. As a law closes ($T \to 0$), share drops automatically to rest floor — the antithesis of reward hacking. |
| **Mutual Loss** | Two-reader Jeffreys comma $(p-q)(\log p-\log q)=D(p\|q)+D(q\|p)$ AND Pythagorean flock loss $\sum \pi_a D_{\text{KL}}(p_a\|q)=\operatorname{JSD}_\pi(p)+D_{\text{KL}}(\bar{p}\|q)=I(A;X)+D_{\text{KL}}$ | `HNN/HandedCycle`, `Aeon/Production/GenerativeFlock` | Aggregate organ sacrifice equals shared channel MI $I(A;X)$. Zero comma = dead echo; huge comma = splice; small nonzero comma = living helix. Vocation yields inversely to precision ($\Delta f_1/\Delta f_2 = k_2/k_1$). |
| **Preservation vs. Self-Abnegation (*Solve et Coagula*)** | Conservative pooling loss $\mathcal{H} = \sum p_i\log(p_i/q_i)-P\log(P/Q) \ge 0$ (`ReturnQuotient`, `TransferPrice.earned_iff`). Generative dual: $Y(s)=c(1-s)^\alpha/(1-\rho s)$ (`semelparity_dominates_of_compounding`: $s=0$ dominates for $\alpha\ge 1$). | `HNN/ReturnQuotient`, `Aeon/Production/{ReturnScales,TransferPrice,GenerativeFlock}` | Persistent algebraic/relational laws survive iteroparously; transient scaffolds (discharged frames, raw passages, saturated slots) dissolve completely ($s=0$) to fund successors (`dissolution_surplus_iff`). |
| **Answered-Act Play & Fun ($d\ln Z/dt$)** | (1) Draft $d \to$ concrete world consequence $w=W(d)$, deposit reads ONLY at $w$ given $d$ (`AnsweredAct`). (2) Balanced wiggle $(\pm s,\pm r)$ exposes cross-coupling $B$; Kapitza pump ($a^2\omega^2>2gl$) holds unstable balance; resting parts widen $\sigma$ (`Play`). (3) Loop-closure rate $d\ln Z/dt$ peaks at the learning frontier (`receipt.fun-is-the-rate-of-closure`). (4) Halt when reflection $\Gamma=(R-M)/(R+M)=0$ (`HolonicWorldReturnDeposit`). | `HNN/AnsweredAct`, `Foundation/Play`, `Computation/HolonicWorldReturnDeposit` | Replaces binary `judge` rejection sampling and fixed `horizon=16` beam. Misses return structured world state without corrupting stores; exploration follows positive $d\ln Z/dt$. |

### I.2 Normality, Multi-Radix Discrepancy, Dark Information & Transcendental / Incommensurable Clocks

1. **Chart-relative normality (`NormalPhases`, `WindowTest`, `Sliding`, `CausalMemory`, `docs/atlas/arithmetic.tsv:206,214`):**
   - Borel normality in radix $L$ $\iff$ flat letters + vanishing cut-current $(N C_N(aw)-C_N(a)C'_N(w))/N^2 \to 0$ (`normal_iff_defect`) $\iff$ zero limiting gain for every finite-memory causal feedback observer (`CausalMemory`) $\iff$ vanishing Weyl character resonance (`rh.normal-no-resonance`).
   - **Higher-order synergy wall (`NormalPhases.{all_pairs,two_normal_views,triple}`):** For normal $(a,b)\in G\times G$ and $c=a+b$, every voice and pair $(a,b),(a,c),(b,c)$ is 100% Borel-normal ($I_2=0$; single-cue prediction = exact $1/|G|$ chance), while the triple $(a,b,c)$ is strictly deterministic ($I_3=-\log_2|G|<0$).
   - **Radix-divisibility obstruction (`WindowTest.possible`):** A sliding finite-window map $A\to B$ preserves normality **iff $|B| \mid |A|$**; non-divisible codec shifts mechanically inject non-normal residue.
   - **Melodic phase-lock (`Sliding.Music`):** Normal melody $\to$ normal intervals, yet joint `(note, interval)` breaks normality at length 2.
2. **Dark Information (two measurable regimes):**
   - *Redundant Contour ($I_3 > 0$):* grammatical padding & deferred admissible passages (`prose` macro $+1.601\text{ b}$, nibbles $+0.107\text{ b}$) supplying context contour that fluent receivers compress away.
   - *Silent Interior Coupling ($I_3 < 0$ or $d_0^\top J = 0$):* closed interior currents carrying inertial mass with zero boundary divergence (`ZetaConstitutiveBounds.dark_interior_cycle_silent_yet_massive`) and multi-operand bindings invisible to pairwise marginals (ALU $-2.689\text{ b}$, `x86_bin` nibbles $-0.275\text{ b}$, `c23_src` lo-nibbles $-0.649\text{ b}$, `rel_entity_swap` holding $d_{\text{TV}}=0$ across 63 neutral bytes).
3. **Transcendentals, Commas & Non-Locking Open Composition (`radix.finite-carry-algebraic`, `Mathematics/Comma`, `Zeta/PeriodicChartLimit`, `holarchy.production-chain-closed-ring-two-rings`):**
   - A base $\beta$ has a finite local carry rule iff algebraic ($P(\beta)=0$); transcendentals ($e,\pi$) are chart constraints ($y'=y$, $\ker(\exp)=2\pi i\mathbb{Z}$), never finite-carry digits. Distinct primes have incommensurate log-clocks ($\log p/\log q \notin \mathbb{Q}$, $3^m\neq 2^k$).
   - **Law of Non-Locking Composition:** Open chain $\to$ nilpotent ($A^N=0$, fades to zero); single closed ring $\to$ periodic echo lock; **two non-commuting closed rings through one point $\to$ prime cycles without end** ($\det(1-uA)=\prod_\gamma(1-u^{\ell(\gamma)})$). Coherent open generation needs non-commuting coupled generators + incommensurable return clocks (natural code `13/8`, wiki `8/5`), NOT rational locks (`2/1`, `4/1`) patched by repetition penalties.

### I.3 Coupled Joints, Cayley Terrains & Recursive Unfolding (Code, Machine Code, Math, Prose)

Prose, C/Lean, x86-64/PTX machine code, arithmetic, audio, and vision are **boundary codecs** (`fd10fe83:03_CONDITIONING_AND_LEARNING.md:91`), never the internal ontology. Every I/O object is a **local coupled-joint Cayley terrain** (`Holon/Cayley`, `HNN/GroupKeys`, `Foundation/FiniteKey`, `Transport/SerialScrewChain`, `src/holarchy/actions.c`):

- **Moves vs. Meetings (`helical.move-is-identity-on-symbols`, `Mathematics/Unfolding.lean:25-31`):** Every reusable step factors into *(a) a chart-equivariant positional move* (commuting with symbol relabelling: register routing, permutation, role binding, carry shift) and *(b) a local meeting table* (bit-plane XOR, modular add-with-carry, group action). Factored cost is their sum; fused literal string cost is their product (`factored_le_fused`).
- **Recursive Thinking = Operand-Spending Unfolding + Closed-Mode Circulation (`Mathematics/Unfolding`, `Mathematics/TableChain`, `Foundation/Orchestration`):** Arithmetic, ISA execution, logic, and structured discourse are one subject: rewriting a meeting while preserving an invariant class (`cls_step`, `eval_step`). Termination is forced by **spending the operand/obligation** (`operand_lt`, `leaves_step`) or reaching **zero reflection** ($\Gamma=0$), never a hand-set step cap. A **pin** (`maxwell_calladine`) holds state steady across intervening steps; a **conductor** aligns parallel fibers coherently ($N^2$ vs $N$) under impedance matching ($Z_k = Z_{k+1} \implies T_{\text{pow}} = 1$).

---

## II. INFORMATION-THEORETIC CONTRAST: CONTEMPORARY ML VS. HOLONICS

We import **zero** neural nets, floats, static tokenizers, or scalar RL. We contrast mechanisms strictly in information theory (`HolonicArchitectureCharts`, `HolonicCultivationCharts`, `AttentionModeCompression`):

| Paradigm | Information-Theoretic Mechanism | Emergent Strengths / Pathologies | Stage 40 Athena Reality | Native Holonics Realization (Phases A–E) |
|---|---|---|---|---|
| **Tokenization** | Static authored BPE merge table | Smooths word entropy; destroys bit-plane/binary structure; non-divisible radix breaks normality (`WindowTest`) | `binder`/`cut0` assumes ASCII whitespace; dead on `x86_bin`, shreds digits/opcodes on `x86_asm`/`reg_isa`/`cayley_s4` | **Codec-agnostic multi-radix joint cuts:** bilateral branching-entropy + $I_3$ synergy + carry-period MDL across bit-planes, bytes, units, rings |
| **Pretraining (Dense SGD)** | Amortizes $k$-way synergy ($I_3<0$) into bilinear QKV subspaces over $10^{12}$–$10^{13}$ tokens | Composes unseen `(op, a, b)` smoothly; brute-force data cost, destructive interference, black-box floats | `Simplex` (1D literal trie) + `Hold`/`Resonance` (1D bag): strong on redundant streams (`1.573 b/B` text, `0.552 b/B` asm), **`0/24`** on $I_3<0$ coupled joints | **Factored Coupled-Joint Circuit:** `Simplex` + `CosetAtlas` + **live `actions.c` / `prerequisites.c` / `relation.c` / `planes.c` + multi-modulus `Steps`** |
| **SFT / LoRA** | Low-rank boundary overlay (`FactorizedLinearOverlay`) | Fast format steering; brittle memorization & calibration drift | `VerifiedRing` replays winners into passive `athena_hear` (broken by $R+1\times$ compounding replay) | **Idempotent Provenance-Indexed Consolidation:** exact `(act, world_answer)` storage with `TransferPrice` renewal |
| **RL / RLVR / Best-of-N** | Collapses world consequence $W(d)$ to 1-bit `rewardFace` (`ScalarObjective`) | Sharpens existing modes; causes entropy collapse, mode-locking, reward hacking; founds no new axes | Stage 40 recreated both: boolean pass/fail rejection sampling (`athena_play_holarchy`) + scalar `rew`/`pen`/`dup` (`beam_select_sym`) | **Answered-Act World Return + Tension/Mutual-Loss:** structured return $w=W(d)$ (`AnsweredAct`), `Play` wiggles, `EffectiveTension` face-founding, `TensionDose` / $d\ln Z/dt$ |
| **Test-Time CoT** | Externalizes working memory onto token tape to run serial folds | Solves multi-step math/code; imitates prose verbosity, unbounded linear drift (`held-variance-three-fates`) | Zero internal circulation; 16-byte greedy beam with leaky snap; prose decays to `d_TV=0` by `t=15..63` | **Closed-Mode Circulation + Operand-Spending Unfolding:** Hodge/DtN frame stack + `Field` `FiberMail` circulation + `Unfolding`/`TableChain` halting at $\Gamma=0$ |

---

## III. STAGE 41 MULTI-DOMAIN MICROSCOPY & MICROSCOPY v3 (`legacy-e34`)
Multi-radix receipts (`scratch/stage41_microscopy`, `geom_audit.c`, `carto.c`) established three regime invariants across `prose`, `c23_src`, `x86_asm`, `x86_bin`, `cayley_s4`, and pure ALU:
1. **Signed 3-way synergy $I_3$:** `prose` carries redundant contour ($I_3 > 0$: nibbles $+0.107\text{ b}$, macro $+1.601\text{ b}$), whereas `c23_src` ($-0.649\text{ b}$ lo-nib), `x86_asm` ($-0.452\text{ b}$), `x86_bin` ($-0.275\text{ b}$, near-normal bit-planes), `cayley_s4` ($-0.342\text{ b}$, `betti1=2`), and pure ALU ($-2.689\text{ b}$, flat pairs) carry negative synergistic coupling.
2. **Microscopy v3 in `geom_audit.c`/`carto.c`:** `GEOM_NORMAL` (multi-radix cut-current defect, lag MI, signed $I_3$), `GEOM_PERSIST` (counterfactual $d_{\text{TV}}(\tau)$), `GEOM_LOCK` (return entropy `ret_H`, `lock<=4`, Farey lag ratio), `GEOM_HODGE_SPARSE`, and `CARTO_FUN` ($\Delta\ln Z/\Delta t$, `frust3_triples`).

## IV–V. ARCHIVED EPOCH 2.0–3.4 MILESTONES (`legacy-e34 = dcd13b941`)
- **Lean (`2,126/2,126`, `0 sorry`, `0` custom axioms):** `ContinuingHolon`, `CrossingBlankets`, `ConstitutiveMedium`, `RelativeAxisCodec`, `InversionCascade`, `SubgroupChainHolonomy`, `AdelicDiagonal`, `ContinuousCredit`, `SparseChordTower`.
- **Retained Spine:** `src/number/{typed.h,chart.{h,c}}` (21/21 600-digit soundness), fused NVPTX moment kernels, continuous `lents_credit` (`RINGS.txt lv2 2:32 92.2%`, `pl4 100%`), `PinStack`, `CoupledJoint`, `alignment.c`, and Microscopy v3.
- **Frozen `legacy-e34` Baseline (`bench_truth`):** `32M` `1,949.5 MiB (60.9×)`, `37.6s`, `L2=0`, `36/64` splices, `0/12` ALU, `lock<=4 = 0.444–0.460`.

## VI. HOLONICS v2–v3 RESET & CIRCUITRY COARSE-GRAINING (`2026-12-30`)

### VI.1–VI.3 Holonics v2 `ScaleHolon` Reset (Phases 0–5 — DONE, `5201a17a3`)
Retired `durations()`/`release_text()` (`BoundaryDuality.durations_violates_iia`), archived `face_read.c`, unified `holon-state-1`, isolated `PortCodec` sensory runs (`0 pixel_ports`), added GPU `UpperWave` ring + `O(log r)` merge + `card_zero` + minimal-width packing + `trail_rest_sym` + `AnsweredAct` play:
- **Codebase & Speed:** `72,077 → 60,912` `library_lines` (`-11,165` LoC); `2.0 GiB` wall `8–9h → 14m 29s` (`2.36 MiB/s`, flat `5.1–5.5s` GPU/64M on RTX 4080 Super); `state` `60.9× → 0.986× (32M) → 0.518× (128M) → 0.381× (512M) → 0.249× (2048M)`.
- **Capabilities @ `2048M`:** `MNIST 479/500 (95.8%, 160/160 drawn)`, `synergy_24 24/24`, `chiral_3 24/24`, `AnsweredAct 30/30` oracle, `-443` to `-749 mb/B` held-out drops across all 6 domains — yet raw `2048M` dumps exposed word salad, macro-basin collapse on post-play reweigh, and broken `BoundaryDuality` (`30–55%` TV gap), triggering the v3 circuitry pivot below.

### VI.4 Holonics v3 Circuitry & Compositional Coarse-Graining (Stages A → B1 → B2 → B3 → C — DONE on `main`)
Replaced aggregate `bits/byte` metrics with the read-only `M1–M7` Circuitry Microscope across `4–16 MiB` (`mini_prose`, `mini_code`, `mini_mix4`) prior to any further `128M–2G` scaling:
- **Stage A (`e52b05ad2` — Exact `BoundaryDuality` & Clean X-Ray):** Deleted broken `say_buf` bypass (`say_vs_clamp_TV` `30.2–54.8% → 0.0%`), fixed `Counters` empty-stack guard & `build_macro_basins`/`res_macro_locked`, removed fake `L2/L3` depth-1 floors, pruned dead fields (`-274` LoC).
- **Stage B1 (`d2af84b54` — Live Quotient Fiber Lift & Zero-Self-Squaring Basins):** Strided `coset_m` across all `Hold` places (`forgets=false`), live `L1 → L2` surprise-threshold phrase coagulation, `p_coset_first`/`p_coset_prior` minimum-KL lift (`fiberLift_pythagorean`), single-chart basins (`gc_single_chart`), `idle_streak` anti-lock (`fork_res` `-94` to `-106 mb/fork`).
- **Stage B2 (`919e6d7bf` — Recursive DtN Schur Scope Stack):** Added `simplex_visit_seq`, `Counters` `delim_role`, and interior-eliminated `scope_m` (`K + letter` portals: `DtNTubeTower.staged_elimination` + `Holon/Restriction.kron_exact`) with age-0 virtual close (`mini_code` `-11 mb/fork`, `c_loop alpha` `-27 mb`, `-622 mb` on `for (...) {`).
- **Stage B3 (`c8012876e` — Unified Active-Scope Open-Class Slot Binding: Moves × Meetings):** `ResSlot` binds rare & unseen (`cnt == 0`) open-class identifiers/entities with online coset, left-anchor coset, scope depth, hits, and recency; open-class Pitman-Yor mass (`coset_members >= CHAR_BIT` minus closed members) gated strictly after closed-class moves (`after_move`); fixed `gc_dropout` abstention zeroing, mid-word `has_qcos` wipe, Age-0 channel reset, and repeat-byte anti-lock (`sym == prev_sym`).
- **Stage C Verified Receipts (`c8012876e`, `library_lines=60898/60912`, `SIZE_CHECK over=0`, `OBLIGATION_CHECK ok=1`, `CONVERSIONS=83`, `TEST_TYPED_CHART ok`, CPU==GPU `sm_89`==ASan/UBSan/LSan==TSan bit-exact):**
  - `M7` `fork_res_mb`: `mini_prose` `3535 → 3375` (`-120` vs `raw-l0`, `no-slots +55`), `mini_code` `3446 → 3178` (`-295` vs `raw-l0`; `no-coset +160`, `no-slots +109`, `no-basin +36`, `no-scope +6`), `mini_mix4` `3505 → 3215` (`-335` vs `raw-l0`; `no-coset +108`, `no-slots +77`, `no-basin +25`).
  - `M2` 100%-unseen-variable alpha invariance: `mini_code py_fn` `orig=2467 / alpha=2477` (`10 mb`), `mini_mix4 c_loop` `orig=3048 / alpha=3052` (`4 mb`).
  - `M6` persistence: `natural_var_swap` `0 → 56/22/14‰`, `natural_role_swap` `21 → 262‰`, `within_prose_topic` `60 → 195‰`, `scope_open_vs_closed(t63)` `725‰`.
  - `truth_v3_stageC` (`mini_multimodal` `32M`): `10.09s (3.171 MiB/s)`, `30.94 MiB (0.967×)`, `0 pixel_ports`, `MNIST 450/500 (160/160 drawn)`, `synergy_24 24/24`, `chiral_3 24/24`, `compute_ab 5/5`, `AnsweredAct 30/30` oracle, `prose_splices 0/8`.
  - **Honest Remaining Limits:** `L2` depth `>= 2` remains `0‰` on `4–16 MiB` (`L2` coagulates `4.2K–5.7K` real phrases, but phrase-of-phrase transitions stay sparse at `4–16M`); raw `β=1` `say` at `4–16M` still fragments under `~3.0 b/B` small-corpus entropy; `beam4` is `5/5` balanced (`mini_mix4`) / `4/4` (`mini_prose`) and on-topic, yet still loops prompt nouns over 160B and splices on `mini_mix4` Python (`~400 KiB` Python share in 10-language mix).

### VI.5 Holonics v4 & v5 Coherence Unification (`v5.1 → v5.4` — COMPLETE on `main`)
Unified the entire Lean 4 (`2,131/2,131` built & rooted, `0 sorry`, `0` custom axioms) + C23/NVPTX organism (`42/42` organs live/multimodal/instrumented, `0` `LAB_ONLY`/`DORMANT`, `library_lines = 60,739`, `library_literals = 25`, `CONVERSIONS = 78`) across four falsifiable phases before unfreezing `128M–2G` scaling:
- **Phase `v5.1` (`c40a63bc3` — Gauge-Covariant Transport & Band-Gap Confinement):** Added `CoherentTransport.lean` (`L41`), deleted ASCII bit-shift `is_bin_edge_byte` and `a < b` opener polarity, replaced additive/`isqrt` resonance mixing with multiplicative `gcLogScore` (`gc_mul_chart`) + `ban_certified` (`BoundaryDuality` `0.0%` TV), enabled live `defer_shape=false` `ShapeEngine`, and achieved bit-exact $S_{256}$ gauge equivariance (`run(σ(x)) ≡ σ(run(x))`, `1.000/1.000`, `0` diffs across `sigma_1_printable`, `sigma_2_raw_high`, `sigma_full_s256`).
- **Phase `v5.2` (`e38dbb872` — Smooth Tower, Dynamic Precision & Dynamic Horizons):** Added `SmoothTowerPrecision.lean` (`L42`), wired `chart64_log2_add_tail` + Ziv cold widening (`chart_ziv_log2_cmp`), retired fixed semantic caps (`REL_MAX_SLOTS`, `SCOPE_MAX_FRAMES`, `SH_PLACE_BUF`, `res_max_ep_len`, `MEM_*_MAX`, `COSET_MAX_CKNN`) with portable little-endian IO, replaced clamped `[0.5, 2.25]`/`4×` Membrane caps with unclamped precision-weighted vocation, and calibrated exact PRH normalized `CKNNA` (`894` true vs `429` cyclic-shift foil).
- **Phase `v5.3` (`fb4bda39e` — Modality-Blind GPU Dyadic-Tower Front-End):** Added `BitStreamEmergence.lean` (`L43`), promoted `src/planes/planes.card.c` (`LAB_ONLY → WIRED_LIVE`) as a single bit-sliced GPU+host front-end (`w*, δ[], φ_arch_vs_2adic, I_3, ΔH_t, unicity`) passing `12/12` blind 6-modality gates (1-bit CA Rule 90/110, 16-bit PCM audio, 2D video rasters, raw ELF, `sigma1`/Vigenère/LFSR, prose/code, 6-regime blind stream) with strictly `0` OTP false cells and `13/13` bit-exact `CPU == GPU sm_89` parity; fixed host `ShapeEngine` `select_bind_sym`/`shape_weigh` bottlenecks (`32 MiB` throughput `0.46 → 2.34–2.53 MiB/s`).
- **Phase `v5.4` (Dual-Face Archimedean $\times$ $I$-adic Complex Unification):** Added `AdelicDiffusion.lean` (`L44`, `adelic_coupled_update_hid_zero`, `decoupled_split_faces_hid_pos`, `adelic_smith_passivity`, `adelic_otp_neutral`), folded `Rings`/`Membrane` (`|·|_∞`) and `Simplex`/`Planes`/`Scope`/`Counters` (`|·|_p`) onto ONE coupled multiplicative `gc_mul_chart` + `SmithChart`/`MILL_ARCH_MEMBRANE` complex (`adelic_couple_faces`), deleted detached `"membrane"` knower and `rings_in_order`'s `membrane = NULL` label-bridge hack (`rings_hear_arch_cell` + `membrane_couple_label` + `athena_is_arch_sym`), and replaced the last `a < b` greedy order in `counters.c` with descending MDL surplus (`-61` net LoC, `2.534 MiB/s`).

---

## VII. STANDING GOVERNANCE & ANTI-DRIFT PROTOCOL

1. **Diagnose before patching:** Inspect `GEOM_NORMAL/PERSIST/LOCK` and `carto` before adding any rule; never add write-only heuristics for a missing elementary relation.
2. **Zero scalar governors (`G_authored`):** Every selection/learning law must express strictly **tension**, **mutual loss**, **preservation/self-abnegation**, or **world-returned paired comparison** — never external `rew` or `bonus`.
3. **Zero unary dial smuggling:** No `(size_t)1 << (1+1+...)` constants masquerading as structural laws; sizes come from hardware queries, MDL surplus, or exact representation invariants.
4. **Honest `WIRED_LIVE` bar:** A Lean obligation is `WIRED_LIVE` iff its live C/PTX symbol causally alters hearing, writing, compaction, growth, or scheduling on production `athena` (CPU *and* GPU).
5. **Single living source of truth:** Update this file (`docs/WHOLE_MACHINE_BLUEPRINT.md`) and [docs/OBLIGATIONS.md](OBLIGATIONS.md) in the same commit on every phase completion.
