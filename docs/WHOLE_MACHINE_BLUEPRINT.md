# HOLONICS / ATHENA MASTER ARCHITECTURAL BLUEPRINT & LONG-TERM PLAN

> **Canonical Living Plan (Epoch 3.3 Integrated → Epoch 3.4 Host-Tail & Scaling Handoff):** Single persistent roadmap for Athena (`C23` + `NVPTX` + `Lean 4`), tracking the Epoch 2 whole-machine co-design (`E2.0 → E2.4.1`), Epoch 3.1–3.2 unified ontology & typed C23 spine, Epoch 3.3 `15.6×` GPU fusion + host CPU speedup + live log-chart coherence + `ContinuousCredit.lean` repair, and Epoch 3.4 host-tail elimination (`>1.5–3+ MiB/s`). Maintained beside [docs/OBLIGATIONS.md](OBLIGATIONS.md).
> **Milestone HEAD:** `Epoch 3.3` (`e33/credit-formal` + `e33/chart-coherence` + `e33/gpu-pipeline` + `e33/host-cpu` merged via `--no-ff`, `0` scalar governors, `38` Lean obligations, `2,125/2,125` Lean modules built & rooted, `42/42` organs, `41/42` prod reach, `causal_warn=0`, `library_signed_types=1`, `UNARY_DIALS <= 219`, RTX 4080 Super `sm_89` `check-card` + `face_read check card` + ASan/UBSan/LSan + TSan green).
> **Non-Negotiable Laws:** Zero neural nets, zero IEEE floats (dynamic bit-fields with carried remainders & Ziv outward dyadic enclosures in `src/number/{typed.h,chart.{h,c}}` — never `"zero-float exact"` or silent-truncating fixed `Q16`), zero RNG/seeds, zero hash constants, zero bare literals `> 1` without explicit `SIZES.tsv` accounting (and zero unary `1+1+...` or bitwise `(1<<1)|1` dial smuggling), exact pulse conservation, exact `BoundaryDuality` (`clamped == free`), exact `CPU == GPU == ASan/UBSan/LSan/TSan` parity, and **zero detached scalar governors (`G_authored`)**.

---

## 0. INFLECTION-POINT DIAGNOSIS (STAGE 40 AUDIT, 2026-12-28)

Stage 40 produced real local progress (`1,573.0 mb/B` at `2.0 GiB`, `2.96×` faster play, grammatical prose under `BEAM-4`), yet a full audit of the repository's formal canon (`fd10fe83`, `lean/`, `docs/atlas/`), line-level `src/` inspection, and Stage 41 multi-domain microscopy prove that **Stages 35–40 wedged into an incremental patch-and-scale loop** masking five deep structural walls:

1. **Forbidden detached scalar chooser (`G_authored`) & LLM heuristics:** `beam_select_sym()` ([fiber_pool.c](../src/athena/fiber_pool.c#L1896-L2006)) bypasses ANS emission (`argmax_port`) and scores greedy 16-byte rollouts with an explicit scalar reward (`size_t rew`, L1973), ad-hoc penalties (`pen`, `dup_imm`, `dup_bi`, `rep_cnt`), English `len >= 4` content-word hacks (L1976), and a discharge `bonus` (L1999). This directly violates `BoundaryDuality.split_law_breaks_duality` and our canon's ban on detached candidate-selecting governors (`fd10fe83:docs/canon/TABLET_THE_RESONANCE.md`, `THE_RECOVERED_LAW.md`).
2. **Silent correctness defects in Stage 40 rollout & consolidation:**
   - `AthenaRolloutSnap` ([fiber_pool.c](../src/athena/fiber_pool.c#L1576-L1888)) fails to save/restore `Simplex.spent/spent_v/spent_e/tally/steps/moments` (mutated by `holarchy_clamp -> simplex_spend`), zeroes `Steps.cp->indexed` (L1850) without clearing `cp->positions[i].n`, leaves `Registers.g->text/recent` unsnapshotted (L1858–1863), and leaks `L->runs` node births across read-only rollouts.
   - `athena_play_holarchy` ([fiber_pool.c](../src/athena/fiber_pool.c#L2324-L2336)) + `athena_weigh` ([athena.c](../src/athena/athena.c#L407-L411)) exponentially double-replay `VerifiedRing` winners (`R+1` times over `R` rounds, and again on every later `weigh`), *after* `CosetAtlas` and `UnitAge` already rebuilt.
   - `athena_play_holarchy` is a hollow GPU facade: `field.card.c` computes and discards L0 `flow` (`field.card.c:1377-1445`) to run a 1-byte GPU argmax over CPU `ext_drive`, with a one-shot `branch_rank` fork hack (`fiber_pool.c:2232-2253`) and boolean pass/fail rejection sampling that throws away all failed trajectories.
3. **Hollow `WIRED_LIVE` claims & dead/competing subsystems:**
   - `L21_ADAPTIVE_BANDWIDTH` (`athena_sqrt_allocation` in `athena_hear_stream`, `fiber_pool.c:780`) computes print-only telemetry and immediately frees it.
   - `L25_TRANSFER_PRICE` (`holarchy_transfer_price_earned`, `holarchy.c:1358`) is guarded by `!T->m.laid.card` — **100% bypassed on every GPU run**.
   - `h->voiced = true` (`athena.c:290`) executes and serializes dead `h->said`/`locale_index` even though `"class"` knower is never registered under `res.enabled`; `Membrane` runs 3 GPU kernels into unread `m->q_gpu_cmp` (`membrane.c:568-571`) and write-only `m->align_rel/lag` (`587-607`); two quotient Simplexes (`h->coset_m`, `h->res.quot_m`), three relational engines (`Registers`, `Resonance` Stage D `3×Live`, `ObligationLedger`), and four conflicting rest/separator definitions fight on the same step. Fixed caps returned in `resonance.c:6-16` and `fiber_pool.c:13-27,1912-1936` via unary `1+1+...`.
4. **Blindness to synergistic ($I_3 < 0$) coupled-joint domains & binary codecs (Stage 41 Microscopy):**
   - Raw x86-64 ELF `.text` (`256 KiB`): `binder` finds `0` separators, `Hold` builds `0` classes, `Resonance` collapses to `1` sheet (`res_mb=3785` vs `raw_mb=3784`), and all algebraic/periodic organs stay dead — even while `CosetAtlas` finds `24` leaves (`surplus=84M Q16`), `COSET i3_mb=-160`, and `rev_brk=1253/1255`.
   - `x86_asm`, `reg_isa`, `cayley_s4`: `binder` misclassifies **digits `0..9` and opcode letters `B E O P R U` as separators/rests**, shredding operands into punctuation!
   - Held-out unseen ALU (`ADD`/`XOR` mod 16) and non-Abelian $S_4$ Cayley moves (`U,R,F`): **`0/24` exact** even with traces — because `Simplex` is a 1D literal suffix trie blind to `NormalPhases` ($I_3 < 0$) crossings and chart-equivariant positional moves (`helical.move-is-identity-on-symbols`), while **`src/holarchy/actions.c` (bijective Cayley actions + non-commuting `Interaction` faces), `prerequisites.c`, `relation.c`, and `planes.c` are prod-banned or dormant!**
5. **Open one-way prose chain & `L3→L4` impedance wall:**
   - Counterfactual persistence on `st_s38_unified` (`2.0 GiB`): bare `Simplex` hits **`d_TV = 0` by `t = 15` B** (`store.prose-read-open-chain-no-closed-mode`), `Resonance` decays `393 → 16/1000` by `t = 63` B on prose (`467 → 7/1000` on code), `GEOM_CONSTIT` hits a **76% reflection wall at `L3→L4`** (`Tpow=240/1000`), and emitted text collapses into **low-denominator rational mode-locks** (`lock<=4 = 0.31–0.67`, `ret_H = 1.58–4.43 b`) vs natural quasiperiodic traffic (`NAT_code ratio=13/8`, `NAT_wiki=8/5`, `lock<=4 = 0.02–0.19`, `ret_H = 5.24–6.05 b`).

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

## IV. EPOCH 2 COMPLETED CO-DESIGN (`E2.0 → E2.4.1`, `263fc098f..94d2be142`)

All four parallel Helium tracks (`T1–T4`) landed cleanly on `main` (`E2.0–E2.1`) and were hardened through four live microscopy-driven passes (`E2.1.5`, `E2.3`, `E2.3.1`, `E2.4`, `E2.4.1`):

| Milestone (Commit) | Completed Architectural Changes | Verified Gate Receipts |
|---|---|---|
| **`E2.0–E2.1`** (`263fc098f`, `61d610467`, `0a404237a`) | Froze `athena-state-f` + `joint.h`/`pins.h`; fixed `AthenaRolloutSnap` (`rollout_probe`, `Steps`/`Registers`/`Joint`/`PinStack`), idempotent `VerifiedRing` before `CosetAtlas`/`Resonance`, zero-copy `field_attach_laid`, `L25` GPU bypass removal, `L21` live `TensionDose`; purged scalar `beam_select_sym` (`G_authored = 0`) in favor of `pin_circulate_select`; unbanned `Actions` + `Prerequisites` + `Relation` inside `CoupledJoint`; added `athena_play_answered` (`w=W(d)`), Microscopy v3 (`GEOM_NORMAL/PERSIST/LOCK/HODGE_SPARSE`, `CARTO_FUN`), `L26–L31`, and causal `alignment.c` in `Membrane`. | `make all card`, `make check-card`, full ASan/UBSan/LSan `ZERO_LEAKS_OK`, `size_check over=0`, `obligation_check lean=31 organs=41/41 prod_reach=39/41 causal_warn=0 ok=1`. |
| **`E2.1.5`** (`e89c0e2a9`) | Immutable 256-entry `athena_mem_snap` before `seeing` aside (eliminated `1024m` `SIGSEGV` UAF & cut `figures` `2.2×`: `71–83s → 35–44s`); sparse on-card `simplex_moment_tell_unpack` (cut PCIe tell `3.9×`: `1,340 → 330–359 MB/chunk`); O(1) `law_first_sym` + lock-free `predict_next_sym`; uncapped `alignment_hear` + `reg.span->rank` seal guard; `a.rings.card_only = !passage_file` in `run_geom`. | `+27.2%` scaling speedup (`0.217 → 0.276 MiB/s`); zero crashes across `+3.5 GiB` continuous GPU runs. |
| **`E2.3–E2.3.1`** (`b4d253d9a`, `84c49395b`) | Virtual post-rest clause boundary + support-injecting rest→idle bridge guarded by `pin_stack_context_rest` (`sum(drive)==W`, `self.`/`3.14` preserved); single-authority `PinStack` (`-240` duplicate lines); widened episode horizon `4 → 8` rests; chart-equivariant variable-token `TemplateLaw` in `joint.c` (zero wire change); dynamic VRAM compaction guard in `athena_economy_step`. | `face_read check` `check_epoch2` green (3-cycle, `self.`, `(x,y)→(a,b)` + cipher + reload); `0` OOMs on 16 GB GPU with `4.65 GB` multimodal `rings`. |
| **`E2.4–E2.4.1`** (`86a1ec01a`, `94d2be142`) | `macro_sheet_factor` across content units + `poison_run >= 2` Hold-wall persistence + Flock macro-basin contest in `RES_B1_SHEET0` (`wc -l resonance.c == 2986 <= 2996`); 3-col TSV `GEOM_PERSIST` in `run_geom`; fixed `quot_ports` telemetry; `3/32` dynamic VRAM guard (recovered `L0` to `28.99M` verts); `a->line` termination in `athena_play_answered` + `athena_verified_consolidate`; `has_tmpl` LRU protection, `learned_seps` guard, and `O(npool)` `tried[]` 2-pass `discover_templates`. | `lock<=4` halved `0.583 → 0.300–0.333`; `play_code40` wall `89s` (zero stall); live `2.0 GiB` & `4.0 GiB` zero-shot `PYTHON_EXEC_ORACLE[pipe_ab_unseen]` jumped **`0/10 → 4/10`**. |

---

## V. EPOCH 2.2 MULTI-AXIS SCALING (`256 MiB → 4.0 GiB`) & COLAB WIND-TUNNEL RECEIPTS

### V.1 Unified `athena-state-f` Scaling Ladder (Strictly-Public 4-Pillar Curriculum, `0` Screen Hits)

| Tier | State (MiB) | `MiB/s` | `confirm` (`code / math / world / wiki / sci / books`) | `panel_e2` | `WARP` (`sum_err`) | `L0..L3` Verts | `L2→L3 Tpow` | `ISA/Cayley` | `chiral fc` | `pipe_ab` Exec | `lock<=4` / `ret_H` |
|---|---:|---:|---|---:|---:|---|---:|---:|---:|---:|---:|
| **`256m`** | — | — | `1779.1` (`1890 / 1526 / 1798 / 1388 / 1638 / 2298`) | `1519.3` | `+190` (`0`) | `26.4M / 8.9M / 3.8M / 0` | `0` | `168/168` | — | `0/10` | `0.333 / 2.25b` |
| **`512m`** | `5,717` | `0.217` | `1745.1` (`1846 / 1494 / 1757 / 1341 / 1658 / 2240`) | `1486.6` | `+180` (`0`) | `28.9M / 9.8M / 4.3M / 0` | `0` | `168/168` | `17/24` | `0/10` | `0.500 / 2.16b` |
| **`1024m`** | `6,246` | `0.276` | **`1738.6`** (`1804 / 1481 / 1756 / 1364 / 1620 / 2269`) | **`1475.6`** | `+179` (`0`) | `26.1M / 8.9M / 4.0M / 297K` | `186` | `168/168` | **`24/24`** | `0/10` | `0.000 / 1.50b` |
| **`2048m`** | `6,256` | `0.251` | `1745.8` (`1755 / 1467 / 1752 / 1431 / 1606 / 2314`) | `1517.7` | `+194` (`0`) | `16.1M / 5.5M / 2.5M / 655K` | `777` | `168/168` | `23/24` | `4/10`* | `0.583 / 2.86b` |
| **`4096m`** | `7,634` | `0.259` | `1839.5` (**`1708 / 1459 / 1722`** / `1810† / 1738† / 2394†`) | `1677.6` (`code 1466.2`) | **`+222`** (`0`) | `29.0M / 10.0M / 4.35M / 1.02M` | **`844`** | **`168/168`** | **`24/24`** | **`4/10`** | `0.333 / 2.42b` |

*\*`2048m` scored `4/10` (`sub, mul, bit_xor, sum_sq`) after `E2.4.1` `play_code40`; `4096m` scored `4/10` (`add, sub, mul, bit_xor` → `a + b`, `a - b`, `a * b`, `a ^ b`) natively from its standard `play_answered_e2` slice. †`manifest_4096m.json` confirms non-wrapping exhaustion in `2048m→4096m` (`wikidata=0 B`, `x86_asm=0 B`, `lean4=0 B`, `mnist=0 B`, `books=43 MB`, `science=168 MB`), whereas every active pillar (`code`, `math`, `world`) improved strictly monotonically through `4.0 GiB`.*

- **`4.0 GiB` Microscopy v3 (`geom_e2_4096m.tsv`):** `L0..L3 Tpow = 999 / 894 / 844 / 1000` (all four levels broadband-matched, clearing `>= 750`); `GEOM_HODGE_SPARSE COSET V=32 E=122 betti1=91 harm_pm=987 anti_pm=120 tri_cyc=52 rev_brk=52/52`; `GEOM_DTN row_err=0 sym_err=0 e_err=0`; `GEOM_ADELIC carry_laps=2.15B arch_mb=1734 fin_mb=1359`; `GEOM_PERSIST taps=0,1,3,7,15,31 raw_tv_pm=770,307,13,129,14,0` vs `res_tv_pm=778,307,13,102,14,32`; `GEOM_CONTOUR adapt_save_pm=784`, `CARTO_FUN net_closure_mb=+5`, `joint hits=840/840`.
- **Multimodal Visual Retention After `2.0 GiB` Zero-MNIST Streaming (`st_e2_4096m`):** Blind held-out classification **`98.5%` (`197/200`, `outside=0`, `agree=194`)** and generative digit drawing round-trip naming **`90.3%` (`159/176`, up from `89.2%` `157/176` at `2.0 GiB`)** — zero visual forgetting because `rings`/`membrane` live in separate conserved basins.

### V.2 Strictly-Public Google Colab T4 Wind-Tunnel Receipts (`0` Active Sessions, `1,059.35` CU Left)
- **`Exp 1` (Raw x86-64 ELF `.text`, `256k → 2m → 8m`):** `raw_bpb` dropped `4.2545 → 3.8940 → 3.1065 b/B`; `Resonance` woke organically `1 → 4 → 16` sheets (`nib_i3=-205`, `L0→L1 Tpow=917`), though `res_bpb == raw_bpb` because binary frames still lack `CoupledJoint` bit-plane opcode laws.
- **`Exp 2` (Answered-Act vs. Passive):** Held-out `BD_BPB` improved `5.2088` (base) → `3.4825` (passive) → **`3.3343 b/B`** (answered-act play, `0` zeros vs `24` base).
- **`Exp 3 v2` (Full-Scale 2,400-Utt LibriSpeech, `spk_overlap=0`, `ch_overlap=0`, `10,675` words):** `two_clock` achieved **`69.7%` (`1,055/1,513`)** overall, **`69.2%` (`287/415`, `Bd_mean=+578.4`) chapter-disjoint** (resolving Phase 17's chapter confound), `15/16` speaker majority, and **`72.6%` (`2,275/3,135`)** 3-cycle win rate vs `1000ms_cone` (`64.1%`/`68.9%`) and `two_clock_shifted_ctrl` (`53.5%`/`52.0%`, `Bd_mean=-17.8`). `alignment.c` exact $\mathbb{Q}$-rank sealed **`7/7`** exact linear cross-clock audio streams (`lag=0,±2,+1`, permuted, rank-4) in `21–26` ticks with `0` false positives and cleanly refused all `6/6` quantized/independent/mismatched controls.

### V.3 Epoch 3.1–3.2 Unified Ontology, Stationary `1.0 GiB` Receipts & Four-Track Co-Design

- **Formal Mathematical Unification (`e763f23bc`, `f1d9599fa`, `9564be2c4`, `0` `sorry`, `0` custom axioms, `2,124/2,124` Lean modules built & rooted):**
  - `Foundation/ContinuingHolon.lean` (`ScaleHolon`, DtN Kron elimination, `Epoch ↔ Aeon` tower), `Geometry/CrossingBlankets.lean` (`1→2→3` orientation emergence), `Physics/ConstitutiveMedium.lean` (`(ε,μ) ↔ (c,Z)`, 3D null-cone, LC rod invariance, 3-face `Λ`), `Mathematics/RelativeAxisCodec.lean` (sign-free Negabinary, Penney `ℤ[i]`, Eisenstein `ℤ[ω]`, `RadixRelativity ↔ CarryWord`).
  - `Computation/InversionCascade.lean` (lock–key perspective duality, additive pivot cascade vs product convolution, ecological local `P = NP` vs global Lawvere arms race & Hodge floor).
  - `Geometry/SubgroupChainHolonomy.lean` (subgroup-chain diameter collapse, quotient–fibre holonomy/frustration, commutator descent, Heisenberg play curvature) & `Foundation/AdelicDiagonal.lean` (first Mathlib `AdeleRing (𝓞 ℚ) ℚ` diagonal + full rational Ostrowski product formula).
- **Stationary `1.0 GiB` Checkpoint Baseline (`st_e3_256m` & `st_e3_1024m` preserved on disk; `2048m` halted early to cut over to `e3/perf`):**
  - `1024m`: `state = 6,200.9 MiB`, `ISA/Cayley = 168/168`, **`[CHIRAL BEAM=4 1024m] exact=24/24 fc=24/24`** (vs `0/24` bare greedy on E3.1), `lock<=4 = 0.308`, `ret_H = 2.931 b`.
- **Four Parallel Epoch 3.2 Tracks Merged via True `--no-ff` Merges (RTX 4080 Super `sm_89` `check-card` + `face_read check card` + Red-Team Audit + ASan/TSan green):**
  1. **`e3/typed` (`21f715e2a`):** Landed `src/number/typed.h` (8/8 negative compile-fail checks rejected), `src/number/chart.{h,c}` (21/21 600-digit outward soundness + Ziv cut-refinement checks, zero cliff even at $2^{-1000}$, shift-UB guarded), `library_signed_types 8 → 1`, hardened `tools/conversions.py` (headers + NVPTX + `__int128`/`char`/`bool-arith`) + `tools/size_check.py --check-unary-dials`.
  2. **`e3/bugs` (`cc6720017`):** Fixed 6 live bugs (`doob_h` `unsigned *` no-wrap, `packed_way` cancellation/clamp, `since_at` saturation, `q16_lg` 64-bit normalization, `pow2_neg_q4_val` cliff/overflow guard, `L25` on-card `simplex_moment_transfer` for all `m0`), fixed 5 header `enum : size_t` narrowings, hardened `stage25.2` (exposing a **22.85% `'t'` prose leak** at `99.999997%` code macro-lock), purged all 49 newly smuggled unary dials with `0` bitwise disguises (`UNARY_DIALS 280 → 219`), and isolated the coupled `told()` / `lents_credit:2164` `0 → 65,535` counterfactual step discontinuity.
  3. **`e3/perf` (`f75d966d4`):** Root-caused E3.1's `3.4×` collapse & `+46–56s/chunk` linear creep to `bp_weigh()` running `16,389×/MiB` in `joint.c` (`9.62s → 0.026s/MiB`, **`370–440×` faster**), cut `bp_obs` `5.1×`, `defer_join` `65×`, `tell` PCIe `3.5–7.4×`, mid-run `lay`/`back` churn `84–1,290×`, kernel launches `-20.4%`, `card_send` `-40%` — `2.25–2.79×` faster on Colab T4 with creep eliminated and 100% bit-exact parity (`joint_io` proven `99.84%` of `"cosets"` growth).
  4. **`e3/gln` (`1368f9fa3`):** Scale-invariant **HN-slope compaction** (`2/32 → 14/32` `7×` silent-domain retention, `-39 mb/B` forgetting, replacing `leaf_bin`'s 8 authored `3`/`6` dials so `library_literals 54 → 46`); **live in-episode recursive pivot deposition** (`live_pins` in `Athena`, lifting bare greedy 3-clause chiral resolution **`0/24 → 24/24`** with `0` beam forks); dimensionless cipher-invariant `RTP^2` + 3-line `TemplateLaw` (`10/10` across `pipe_iso`, `nl_iso_blank`, `nl_iso_single`, `nl_indent_iso`); dynamic `binary_skip` + Bayes PMI `BitPlaneLaw` (**`+8 mb/B`** positive lift on compiled x86-64 ELF `.text`); live `GEOM_PARTFLAG` & `GEOM_LIOUVILLE` conservation telemetry; backward-compatible `"jex2"` serialization (`prev2_buf`, `bp_x_*`, `bind_standalone`, `bind_kv_recs`, `schema.last_frame`) restoring byte-for-byte `athena check card` persistence.
- **Four Parallel Epoch 3.3 Tracks Merged via True `--no-ff` Merges + Red-Team Hardening (RTX 4080 Super `sm_89` `check-card` + `face_read check`/`card` + ASan/UBSan/LSan + TSan green):**
  1. **`e33/credit-formal` (`aa8f8ed00`):** Proved 32 Lean 4 theorems in `HNN/ContinuousCredit.lean` (`0` errors/`sorry`/`native_decide`, standard axioms only, registered as `L38_CONTINUOUS_CREDIT`); isolated both origin unit-step cliffs in `lents_credit()` and replaced them with the Lipschitz exposure-weighted law $w(q,p)=\max(q,p)$ coupled with exact cliff-free `told()` across `reference/simplex.py`, `simplex.c`, and `moment.card.c` — lifting `RINGS.txt` `lv2 2:32` **`54.8% → 92.2%`** (`+37.4 pp`), `pl4 2:32` **`81.7% → 100.0%`** (`0` false misses), and `HOLARCHY.txt` voiced held `17/13 → 19/8` with exact `py == c == gpu == ASan/UBSan` parity.
  2. **`e33/chart-coherence` (`4684c024a`):** Wired `src/number/chart.{h,c}` causally live into `resonance.c` (`res_logchart_tilt` via `chart_log2_ratio`, `chart_ziv_log2_cmp`, `chart64_log2_add_tail`, `chart_log2_add`, `chart_pow2_neg` — promoting `chart.c`, `L32`, `L33` to `WIRED_LIVE`, `prod_reach 40/42 → 41/42`), slashing `stage25.2` cross-domain `'t'` leak **`5.09×`** (`22.85% → 4.49%`, dominance `3.38× → 21.22×`), cutting 3-domain held-out compression **`-178.9 mb/B`**, lifting all 8 mixed prose+code/cipher `TemplateLaw` variants **`0/10 → 10/10`** (`12/12` perfect), and enabling GPU-laid `Athena.live_pins` (**`24/24`** bare greedy 3-clause chiral on both CPU and GPU).
  3. **`e33/gpu-pipeline` (`f995d93bc`):** Hardware-derived dynamic `places` (`sm * (tp_sm >> 2)` = `28,160` on RTX 4080 Super, `11×` vs `2,560`), fused NVPTX moment kernels (`unpack`, `stretch→count`, `efblocks/efrank/efcopy`, `etail_fmerge`, `emerge_onward`, 2-pass parallel Fenwick), split `RepackOps`, per-level CUDA streams (`card_stream` + `card_rollup_to`), open-addressed `khash`, and fixed `simplex_laid_transfer` `CARD_IO_OTHER` cliff (`1,107 → 4` calls) — cutting `64 MiB` RTX 4080 Super **`gpu_ms` `15.6×`** (`136.96s → 8.77s`, **`7.30 MiB/s` GPU-only**), kernel launches **`54.8×`** (`159k → 2,906/MiB`), `lent`/`tell` PCIe `-54.2%`/`-76.2%`, and raising `reg_laminar` `+2.9 pp`.
  4. **`e33/host-cpu` (`4c73cd2e6`):** Parallelized/optimized `hold.c` (`k1_hold 32.4s → 18.1s`), `joint.c` (SWAR `bp_obs`, sum/XOR filter, TLS `prev`/`prev2` cache: `rio_joint 63.1s → 26.6s`, `joint_says` `10.5×`/`15.7×`), `holarchy.c` (`k1_heard 16.1s → 12.5s`, `def_end 36.9s → 14.7s`), and `ring.c` (`rio_steps 17.8s → 11.9s`) — lifting RTX 4080 Super `64 MiB` `places_ms` to **`0.672 MiB/s`** (`2.91×` vs E3.2, `8.3×` vs E3.1.2) and `256 MiB` steady-state to `8.8 min` (`0.531 MiB/s`, zero host creep, projecting `2.0 GiB` in **`~55–77 min` vs `12.1h`**).

---

## VI. HONEST OPEN WALLS & EPOCH 3.4 HOST-TAIL & SCALING TARGETS

1. **Host-CPU Bottleneck Removal (`0.67 → 2.0+ MiB/s`, Top Priority):** The GPU is no longer the wall (`7.30 MiB/s` GPU-only = `4.7 min` GPU time for `2.0 GiB` on RTX 4080 Super). Remaining `95s` on `64 MiB` sits in four host-side tails: `rio_reg` (`35.3s`, serial `warrant_step` in `src/holarchy/exposure.c`), `rio_joint` (`26.6s`, `bp_observe` `14.1s`), `k1_hold` (`18.1s`, `pool=12.8s` DRAM), and `k1_heard` (`12.5s`, DRAM chasing across 28,160 places' `Lending` tries). Parallelizing/flattening `exposure.c`, vectorizing/offloading `bp_observe` (`planes.card.c`), and tiling `hold`/`Lending` unlocks `>2.0 MiB/s` (`<17 min` for `2.0 GiB`).
2. **Unified Epoch 3.3 Scaling Ladder & Open-Prose/Code Generation Verification:** Re-run the `256m → 1024m → 2048m` scaling ladder under the merged Epoch 3.3 binary (continuous credit + live `chart.c` `5.09×` lower splice leak + `12/12` mixed `TemplateLaw` + `24/24` GPU-laid `live_pins`) to measure real open-ended prose/code non-splicing, `pipe_ab_unseen` / `nl_ab_unseen` Python execution oracle, `GEOM_PARTFLAG`/`GEOM_LIOUVILLE`, and long-range persistence.
3. **Honest Constant Audit (`library_literals = 47`, `UNARY_DIALS <= 219`):** Only 1 literal was added in E3.3 (`THREADS_PER_SM = 39` = `CU_DEVICE_ATTRIBUTE_MAX_THREADS_PER_MULTIPROCESSOR` in `card.c`); systematically derive or eliminate the remaining authored constants and legacy unary dials across `src/`.

---

## VII. STANDING GOVERNANCE & ANTI-DRIFT PROTOCOL

1. **Diagnose before patching:** Inspect `GEOM_NORMAL/PERSIST/LOCK` and `carto` before adding any rule; never add write-only heuristics for a missing elementary relation.
2. **Zero scalar governors (`G_authored`):** Every selection/learning law must express strictly **tension**, **mutual loss**, **preservation/self-abnegation**, or **world-returned paired comparison** — never external `rew` or `bonus`.
3. **Zero unary dial smuggling:** No `(size_t)1 << (1+1+...)` constants masquerading as structural laws; sizes come from hardware queries, MDL surplus, or exact representation invariants.
4. **Honest `WIRED_LIVE` bar:** A Lean obligation is `WIRED_LIVE` iff its live C/PTX symbol causally alters hearing, writing, compaction, growth, or scheduling on production `athena` (CPU *and* GPU).
5. **Single living source of truth:** Update this file (`docs/WHOLE_MACHINE_BLUEPRINT.md`) and [docs/OBLIGATIONS.md](OBLIGATIONS.md) in the same commit on every phase completion.
