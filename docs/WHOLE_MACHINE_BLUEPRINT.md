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

## III. STAGE 41 MULTI-DOMAIN MICROSCOPY RECEIPTS & MICROSCOPY v3

Receipts from `scratch/stage41_microscopy/{run_microscopy.py,traffic_xray.c}` and `scratch/stage38_unified/out_2048m/{geom.tsv,carto_confirm.tsv}`:

### III.1 Multi-Radix Normality, Weyl Resonance & 3-Way Synergy ($I_3$) Across Six Domains

| Stream ($64\text{ KiB}$) | Byte $H_1/8$ | Weyl Res. | Lag 1 / 4 / 16 MI (b) | Nibble $I_3(1,2)$ | Nibble $I_3(2,4)$ | Lo-Nib $I_3(1,2)$ | Structural Diagnosis |
|---|---:|---:|---:|---:|---:|---:|---|
| **`prose`** | `4.648` | `0.7752` | `1.089 / 0.232 / 0.101` | **`+0.1071`** | **`+0.0564`** | `-0.4364` | High marginal non-normality, rapid decay, **positive redundant $I_3$** (macro `+1.601 b` at 2 GiB) |
| **`c23_src`** | `4.920` | `0.6565` | `1.583 / 0.571 / 0.145` | `-0.0995` | `-0.2090` | **`-0.6485`** | Strong negative synergy in low nibbles (operators + syntax) |
| **`x86_asm`** | `4.964` | `0.6522` | `2.374 / 1.358 / 0.597` | `-0.2266` | `-0.2561` | `-0.4520` | Persistent lag MI across instruction widths + strong synergy |
| **`x86_bin`** (`.text`) | **`6.276`** | **`0.4351`** | `2.243 / 1.193 / 0.697` | **`-0.2749`** | **`-0.2406`** | `-0.2634` | Near-normal bit-planes (`0.798–0.992`), **deep opcode/ModRM/operand synergy** |
| **`cayley_s4`** | `3.713` | `0.8888` | `1.902 / 1.003 / 1.009` | `-0.1675` | **`-0.3423`** | `+0.0071` | Non-monotonic lag MI (`lag4→lag8: 1.003→1.365`), punches **`betti1=2`** into Coset graph |
| **Pure ALU** `r0+r1 mod 16` | `4.000/4` | — | Pair MI $\approx 0$ | — | — | **`-2.6887 b`** (triple) | Exact `NormalPhases.lean` witness: marginals/pairs flat, triple strictly locked |

### III.2 Live Athena Prototype Dissection & `2.0 GiB` Open-Chain / Mode-Locking Audit

| State | Held `b/B` (`raw→res`) | Organ Reality | Generalization / Geometry Receipt |
|---|---|---|---|
| **`st_x86_bin`** (`256 KiB`) | `3.784 → 3.785` | `binder`: **0 seps**; `Hold`: **0 classes**; `Resonance`: **1 sheet (dead)**; `Steps/Counters/Rings`: **0** | `CosetAtlas` finds `24` leaves (`surplus=84M Q16`), `COSET i3_mb=-160`, `rev_brk=1253/1255`, `ultramet_viol=433/560` |
| **`st_x86_asm`** (`425 KiB`) | **`0.684 → 0.552`** | `Hold`: `7` classes (`-132 mb/B` Resonance lift); **BUG:** `binder` marks digits `1* 2* 6* 7* 8* 9*` as rests! | `L0→L1 Tpow=978`, `L1→L2 Tpow=773`, `COSET rev_brk=791/791` (`100%` directed) |
| **`st_reg_isa`** (`279 KiB`) | — | **BUG:** `binder` marks `B E O P R U` as seps, `0` rests, `Steps=0` tries | Held-out unseen `ADD`/`XOR`: **`0/24`**; 2-op direct/trace: **`0/24`** |
| **`st_cayley_s4`** (`172 KiB`) | — | **BUG:** `binder` shreds state digits `0 1 2 3` into seps, `0` rests | **`GEOM_HODGE COSET betti1=2`**; held-out 1-move **`0/24`** exact (`4/24` prefix); 2-move direct/trace **`0/24`** |
| **`st_s38_unified`** (`2.0 GiB`) | `1.573 b/B` (`confirm`) | `PERSIST prose_domain_swap`: `raw 327→0` (`t=15`), `res 393→16→29` (`t=63..95`); `code_lang_swap`: `raw 463→0` (`t=15`), `res 467→7` (`t=95`) | `GEOM_CONSTIT`: `L0→L3 Tpow=999/921/900`, **`L3→L4=240` (76% reflection wall!)**. Return mode-lock `lock<=4`: natural `0.02–0.19` (`NAT_code=13/8`, `NAT_wiki=8/5`, `ret_H=5.24–6.05 b`) vs emitted `ALL_RAW=0.37` (`2/1`), `ALL_BEAM4=0.31` (`ret_H=4.43 b`) |

### III.3 Microscopy v3 Specification (IEEE-Float-Free Dynamic-Precision C23 Additions to `geom_audit.c` & `carto.c`)
1. **`GEOM_NORMAL` (`NormalPhases` + `WindowTest`):** Multi-radix (bit-planes, nibbles, bytes, L1 units, Cosets) uniformity deficit, integer cut-current defect, lag-$\tau$ MI, and signed 3-way $I_3$ separating redundant contour ($I_3>0$) from synergistic coupled joints ($I_3<0$).
2. **`GEOM_PERSIST`:** Counterfactual prompt-swap $d_{\text{TV}}(\tau)$ at $\tau \in \{0,1,3,7,15,31,63,127\}$ for `L0`, `Holarchy`, and `Resonance`.
3. **`GEOM_LOCK`:** Unit return-period entropy `ret_H`, `lock<=4`, and Farey ratio of dominant lags distinguishing rational echo locks from quasiperiodic traffic.
4. **`GEOM_HODGE_SPARSE`:** Thresholded/sparse Hodge (no blind 3-clique filling on dense cliques) so real $\beta_1>0$ holes and `harm_pm>0` currents appear cleanly.
5. **`CARTO_FUN`:** Per-slice loop-closure rate $\Delta \ln Z / \Delta t$, live ANS push/pop counts (fixing `ans_push=0, ans_pop=0`), and `frust3_triples`.

---

## IV–V. ARCHIVED EPOCH 2.0–3.4 MILESTONES (FROZEN AT TAG `legacy-e34 = dcd13b941`)

- **Formal Mathematical Unification (`2,126/2,126` Lean modules, `0 sorry`, `0` custom axioms):** `ContinuingHolon`, `CrossingBlankets`, `ConstitutiveMedium`, `RelativeAxisCodec`, `InversionCascade`, `SubgroupChainHolonomy`, `AdelicDiagonal`, `ContinuousCredit` (`32` thms), `SparseChordTower` (`34` thms joining 7 formal owners).
- **Retained Engineering Foundations:** Typed zero-float C23 spine (`src/number/{typed.h,chart.{h,c}}`, 21/21 600-digit outward soundness), fused SM-scaled NVPTX GPU moment kernels (`7.30 MiB/s` GPU-only on RTX 4080 Super), continuous `lents_credit` (`RINGS.txt lv2 2:32 54.8% → 92.2%`, `pl4 100.0%`), live `PinStack` (`24/24` chiral 3-cycle), `CoupledJoint` factored moves/ALU/bit-plane laws, `alignment.c` exact $\mathbb{Q}$-rank (`7/7` cross-clock LibriSpeech, `69.7%` chapter-disjoint), and Microscopy v3 (`GEOM_NORMAL/PERSIST/LOCK/HODGE_SPARSE/PARTFLAG/LIOUVILLE`).
- **Frozen `legacy-e34` Baseline (`bench_truth` `4–32 MiB` Gate 0):** `mini_prose` (`4 MiB`) `442.9 MiB` (`110.7×`), `mini_mix4` (`16 MiB`) `1,150.3 MiB` (`71.9×`, `L2=0`), `mini_multimodal` (`32 MiB`) `1,949.5 MiB` (`60.9×`, `37.6s = 0.85 MiB/s`, `L2=0`, `36/64` prose panel splices, `0/12` ALU, `lock<=4 = 0.444–0.460`). Full historical logs preserved at git tag `legacy-e34`.

---

## VI. HOLONICS v2 (`ScaleHolon`) ARCHITECTURAL RESET MASTER PLAN (`2026-12-30`, Post-`legacy-e34`)

> **Baseline Tag:** `legacy-e34` (`dcd13b941`). Brandon approved a full, clean architectural reset: (1) drop `athena-state-6..e` backward compatibility in favor of one `holon-state-1` format, (2) derive and retire `durations()`/`release_text()` directly from `BoundaryDuality.lean` (`durations_violates_iia`), (3) archive `programs/face_read.c` (`5,530 L`) to a legacy target and promote a fast `4–32 MiB` Truth Suite (`< 10s`) with raw generation dumps and live ablation deltas as the primary merge gate, and (4) execute deletion-first Phases `0 → 5` directly on clean branches off `main`.

### VI.1 Autopsy Summary & Why the Additive Loop Ended (`legacy-e34 = dcd13b941`)
1. **Signal vs. bloat:** `L1_LENT` (`+235 mb/B`) and `RES_A1_UPPER` (`+169..+215 mb/B`) carried ~95% of lift while `Registers` (`722 MB`), `Steps` (`138–314 MB`), and `figures` (`4,144 MB` RAM, `49.6s`/64 MiB) dominated cost.
2. **Coherence & `L2` roots:** `panel.c` bypassed `live_pins` with non-zero training `remainder`; `resonance.c` reset `up_w_low >= 50%` at word boundaries; raw MNIST/Libri bytes entered text `L0`; `L2 = 0` due to `deep_most = 87` and high-fanout fee; `CoupledJoint` `bind_settled` latched prematurely on prose.
3. **`durations()` retirement:** Machine-refuted by `BoundaryDuality.durations_violates_iia`; retired alongside `release_text()`/`simplex.card.c` in favor of unified `β = 1` `BoundaryDuality` (`clamped == free`).

### VI.2 Target Architecture (`< 1.0×` State, High-Throughput GPU, Unified `ScaleHolon`)
1. **`PortCodec` Isolation:** Symbolic (`BoundaryCutter`), Binary/Fixed-Radix (`CoupledJoint`), and Sensory (`Rings` + `Membrane` joined strictly at `L1/L2`, `0` pixel bytes in text `L0`).
2. **Recursive `ScaleHolon` (`L0..L3`):** `ReturnQuotient` condensation + `semelparity` retirement so `L2`/`L3` grow natively on `4–32 MiB`; whole-unit/chord emission under non-resetting `PathWitness` basin wave and `PinStack` echo escape (`G_authored = 0`).
3. **GPU-Resident Wave-Ring & Minimal-Width Packing:** Batched `UpperWave` ring buffer, `O(log r)` GPU face/edge merge, `card_zero`, zero-transfer retired unlay, concurrent `L0 Phase 2 || L1` and `L1 GPU || Hold`.

### VI.3 Strict 5-Phase Execution Plan & Iron `4–32 MiB` Gate Rule
**Iron Rule:** Zero runs `> 32 MiB` until Phases 1–4 pass every `4–32 MiB` Truth Suite check in `< 10s`; zero net-positive LoC patches; freeze speculative Lean additions until C23 realizes `ScaleHolon`, `ReturnQuotient`, and `PathWitness` end-to-end.
- **Phase 0 (Baseline & Truth Suite — DONE):** Tagged `legacy-e34` (`dcd13b941`), built strictly-public `4–32 MiB` Truth Suite (`mini_prose 4M`, `mini_code 4M`, `mini_mix4 16M`, `mini_synergy 4M`, `mini_multimodal 32M`) + `bench_truth.py`, recorded `truth_legacy-e34.json` (`1,949.5 MiB = 60.9×` on `32M`, `37.6s`, `L2=0`, `36/64` splices, `0/12` ALU).
- **Phase 1 (`PortCodec` & Monolith Deletion — DONE, merged `8bdf2cb6f`, `-10,954` LoC):** Archived `face_read.c`, unified `holon-state-1`, deleted `durations()`/`release_text()`/`simplex.card.c`, split `ring.c` → `{rings,counters,steps}.c`, added `PortCodec` boundary isolation (`0` MNIST bytes in text `L0`), crushed MNIST figures `50.7×`, fixed `CoupledJoint` `bind_settled`.
- **Phase 2 (Unified `ScaleHolon` + Sublinear State Economy + Non-Resetting Emission — DONE, merged onto `main`, net `-125` LoC below P1 ceiling, `SIZE_CHECK over=0`, `OBLIGATION_CHECK ok=1`, CPU==GPU==ASan/UBSan/LSan==TSan BIT-EXACT):**
  - Implemented `ReturnQuotient` condensation (`simplex_condense` + `holarchy_condense`), logarithmic unified `tube_key` (`55.8 MB → 0.04 MB`), `simplex_reap_dead_ports` (`L1` ports `265,988 → 22,690`, `11.7×` reduction), dynamic minimal-width packing across `Rings` (`12.87 → 1 MB`), `Membrane` (`12 → < 1 MB`), `Counters` (`2.6 → < 0.1 MB`), `Holarchy` (`runs`/`unit_node`/`unit_gone`/`through`/`ended`), and `Simplex` (`epochs`), `coset_m` compaction (`2,048` cap), `CoupledJoint` multi-line separation + `sc->weighed` threshold fix, `Hold.archive_room` balance (`1 << 17`), and whole-unit emission with non-resetting `PathWitness` basin wave.
  - **Truth Suite Receipt (`truth_phase2f.json`, RTX 4080 Super):** `mini_multimodal` (`32 MiB`) state **`1,949.5 MiB (legacy) → 1,475 MiB (P1) → 31.58 MiB (0.987×, 61.7× smaller!)`**; `L0=37,779, L1=40,741, L2=10,050, L3=2,222` (all 4 levels live on `4–32 MiB`, `GEOM_CONSTIT Tpow 990→810→562`); **`synergy_24 = 24/24`** (`alu 12/12, cayley 12/12` in `0.91s`); **`chiral_3 = 24/24`** (`greedy_exact 24/24` in `0.86s`); `confirm_splices = 1/64` (`1.56%`, vs `36/64` legacy); `prose_splices = 0/8`; `code_balanced = 4/4`; wall `18.47s` (`1.732 MiB/s`, `2.04×` faster than legacy `37.6s`).
- **Phase 3 (Resident GPU Wave-Ring, `O(log r)` Kernels & Zero-Transfer Unlay — DONE, merged onto `main`, net `-7` LoC below P2 ceiling, `SIZE_CHECK over=0`, `OBLIGATION_CHECK ok=1`, `CONVERSIONS=83`, CPU==GPU==ASan/UBSan/LSan==TSan BIT-EXACT):**
  - Added `UpperWave` FIFO wave-ring for batched upper levels, `hold_hear_places`, `card_zero` (`cuMemsetD8Async`), zero-transfer retired `take_back`/`stretches_down`, stretch span cap (`64`), `O(log r)` compacted GPU face/edge merge (`moment.card.c`), concurrent `L0 Phase 2 || L1` and `L1 GPU || Hold`, fused `ends_counts_part`, `can_tell` empty-tell skip, L1-sequential `apart`, `pskip` prose fast-path, and `16×` `Reach` shrink.
  - **Truth Suite Receipt (`truth_phase3.json`, RTX 4080 Super):** `mini_multimodal` (`32 MiB`) wall **`37.6s → 18.47s → 13.85s`** (standalone `12.4s`, `gpu 2.29s`, `Q4 5.66 MiB/s`), state **`29.83 MiB (0.932×, 65.4× smaller than legacy)`**, `L0=36,837, L1=43,375, L2=14,552, L3=1,624`, `synergy_24 24/24`, `chiral_3 24/24`, `prose_splices 0/8`, `code_balanced 4/4` (across `mini_code`/`mini_mix4`/`mini_multimodal`), `pcie back 530→84 MB`, `oth 653→239 MB`. Flagged for Phase 4: `confirm_splices 7/64` (vs `1/64` P2), `MNIST` held-out (`1 names` on `mini_multimodal`), `pipe_ab`, live `L2/L3/basin` ablation deltas.
- **Phase 4 (Unified Multi-Domain + Multimodal Re-Join & `AnsweredAct` — ACTIVE):** One `ScaleHolon` on `32 MiB`: `pipe_ab >= 8/10`, `ALU/S4 >= 20/24`, `chiral_3 24/24`, `MNIST >= 95%`, `confirm_splices < 1%` (`0/64`), live `no-lv2`/`no-lv3`/`no-basin` ablation deltas `> 0`, `AnsweredAct` play, `0` pixel bytes in text `L0`.
- **Phase 5 (Controlled Scaling on Colab L4):** `128 MiB → 512 MiB → 2 GiB` strictly after Phases 1–4 pass.

---

## VII. STANDING GOVERNANCE & ANTI-DRIFT PROTOCOL

1. **Diagnose before patching:** Inspect `GEOM_NORMAL/PERSIST/LOCK` and `carto` before adding any rule; never add write-only heuristics for a missing elementary relation.
2. **Zero scalar governors (`G_authored`):** Every selection/learning law must express strictly **tension**, **mutual loss**, **preservation/self-abnegation**, or **world-returned paired comparison** — never external `rew` or `bonus`.
3. **Zero unary dial smuggling:** No `(size_t)1 << (1+1+...)` constants masquerading as structural laws; sizes come from hardware queries, MDL surplus, or exact representation invariants.
4. **Honest `WIRED_LIVE` bar:** A Lean obligation is `WIRED_LIVE` iff its live C/PTX symbol causally alters hearing, writing, compaction, growth, or scheduling on production `athena` (CPU *and* GPU).
5. **Single living source of truth:** Update this file (`docs/WHOLE_MACHINE_BLUEPRINT.md`) and [docs/OBLIGATIONS.md](OBLIGATIONS.md) in the same commit on every phase completion.
