# HOLONICS / ATHENA MASTER ARCHITECTURAL BLUEPRINT & LONG-TERM PLAN

> **Canonical Living Plan (Epoch 2 Reset):** Single persistent roadmap for Athena (`C23` + `NVPTX` + `Lean 4`), resetting the old Stage 1–40 counter at **`E2.0`** to exit linear stage-by-stage patching in favor of coupled whole-machine co-design & parallel Helium orchestration. Maintained beside [docs/OBLIGATIONS.md](OBLIGATIONS.md).
> **Baseline:** `05c5619ac` (`st_s38_unified` `2.0 GiB`, `1,573.0 mb/B`) + multi-domain prototypes (`x86_bin`, `x86_asm`, `c23_src`, `prose`, `reg_isa`, `cayley_s4`).
> **Non-Negotiable Laws:** Zero neural nets, zero floats, zero RNG/seeds, zero hash constants, zero bare literals `> 1` (and zero unary `1+1+...` dial smuggling), exact $W = 2^{32}$ conservation, exact `BoundaryDuality` (`clamped == free`), exact `CPU == GPU == ASan/UBSan/LSan` parity, and **zero detached scalar governors (`G_authored`)**.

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

### III.3 Microscopy v3 Specification (Zero-Float C23 Additions to `geom_audit.c` & `carto.c`)
1. **`GEOM_NORMAL` (`NormalPhases` + `WindowTest`):** Multi-radix (bit-planes, nibbles, bytes, L1 units, Cosets) uniformity deficit, integer cut-current defect, lag-$\tau$ MI, and signed 3-way $I_3$ separating redundant contour ($I_3>0$) from synergistic coupled joints ($I_3<0$).
2. **`GEOM_PERSIST`:** Counterfactual prompt-swap $d_{\text{TV}}(\tau)$ at $\tau \in \{0,1,3,7,15,31,63,127\}$ for `L0`, `Holarchy`, and `Resonance`.
3. **`GEOM_LOCK`:** Unit return-period entropy `ret_H`, `lock<=4`, and Farey ratio of dominant lags distinguishing rational echo locks from quasiperiodic traffic.
4. **`GEOM_HODGE_SPARSE`:** Thresholded/sparse Hodge (no blind 3-clique filling on dense cliques) so real $\beta_1>0$ holes and `harm_pm>0` currents appear cleanly.
5. **`CARTO_FUN`:** Per-slice loop-closure rate $\Delta \ln Z / \Delta t$, live ANS push/pop counts (fixing `ans_push=0, ans_pop=0`), and `frust3_triples`.

---

## IV. WHOLE-MACHINE ORGAN & OBLIGATION TRUTH LEDGER

### IV.1 Subtractive Cleanup & Bug-Closure Queue (Phase A)
- **Fix 4 silent bugs:** (1) `AthenaRolloutSnap` (`fiber_pool.c:1576-1888`) zero-spend read-only clamp or full `spent/steps/moments/runs` restore + `Steps` `unindex()` + `Registers.g->text/recent`; (2) `VerifiedRing` (`fiber_pool.c:2324-2336`, `athena.c:407-411`) idempotent single-seal consolidation *before* `CosetAtlas`/`UnitAge`/`Resonance` rebuilds; (3) remove `!T->m.laid.card` GPU bypass on `L25_TRANSFER_PRICE` (`holarchy.c:1358`); (4) switch `athena_play_holarchy` (`fiber_pool.c:2112`) from per-round `field_snap_freeze` (`~50 s/round`) to zero-copy `field_attach_laid` and skip wasted L0 `flow` when `ext_drive` is set (`field.card.c:1377-1445`).
- **Delete / consolidate 5 fractures:** (1) remove dead `h->voiced`/`h->said`/`locale_index` work under `res.enabled`; (2) merge `h->coset_m` and `h->res.quot_m` into ONE quotient Simplex; (3) unify the 4 conflicting rest/separator definitions and remove ASCII `'\n'`/`<= ' '` hardcodes (`athena.c:50,61`, `programs/athena.c:207`); (4) wire or prune dead `Membrane.q_gpu_cmp` (`membrane.c:568`) and legacy unlaunched `simplex.card.c`; (5) purge scalar `rew`/`pen`/`dup_imm`/`bonus` heuristics from `beam_select_sym` and unary `1+1+...` dial smuggling.

### IV.2 Dormant Algebraic Gems for Production Promotion (Phases B–D)

| Organ | File | Capability Already Built | Target Phase & Live Role |
|---|---|---|---|
| **`Actions`** (prod-banned) | `src/holarchy/actions.c` | Bijective coordinate moves (`to/from`), commutativity check (`agrees`), non-commuting `Interaction` founding + MDL `order` | **Phase B:** Unban & integrate as Coupled-Joint Cayley Action Organ for ISA opcodes, group moves, and code state transitions |
| **`Prerequisites`** (prod-banned) | `src/holarchy/prerequisites.c` | MDL causal precondition discovery (`PRIOR_SINGLE/FIELD/EVENTS/ACTIONS`) | **Phase B:** Unban & wire as causal guard detector for branches (`CMP/JCC`), code guards, and proof preconditions |
| **`Relation`** (rare fallback) | `src/transport/relation.c` | Fraction-free Gaussian elimination, orthogonal projection, leave-one-out corroboration | **Phase B–C:** Wire alongside `Actions`/`Steps` for exact linear/relational algebra and multi-argument analogies |
| **`Planes`** (`LAB_ONLY`) | `src/planes/planes.{c,card.c}` | Bit-sliced 64-lane exact carry-tower arithmetic on CPU & NVPTX | **Phase B:** Wire into multi-modulus `Steps` (`L14_PHASE_CARRY`, `L22_PADIC_CARRY_TOWER`) for $(\mathbb{Z}/2)^k$ XOR & $\mathbb{Z}/2^w$ carry |
| **`Alignment`** (write-only) | `src/transport/alignment.c` | Cross-clock delay/lag linear subspace alignment | **Phase D:** Wire causally into `Membrane` cross-modal temporal coupling |
| **`FiberMail`** (unused) | `src/simplex/field.c:892-975` | Zero-copy cross-fiber message passing inside GPU/CPU `Field` | **Phase C:** Internal inter-fiber communication bus for coherent multi-fiber circulation ("thinking") |

### IV.3 Governance Expansion (`docs/OBLIGATIONS.md` + `tools/obligation_check.py`)
Upgrade `obligation_check.py` to reject telemetry-only / GPU-bypassed `WIRED_LIVE` claims (`L21`/`L25`), and register six missing Lean pillars: `L26_NORMAL_PHASES` (`NormalPhases`), `L27_WINDOW_RADIX` (`WindowTest`/`Sliding`), `L28_EFFECTIVE_TENSION` (`EffectiveTension`/`TensionDose`), `L29_HANDED_MUTUAL_LOSS` (`HandedCycle`), `L30_PLAY_ANSWERED_ACT` (`AnsweredAct`/`Play`/`HolonicWorldReturnDeposit`), and `L31_UNFOLDING_TABLE_CHAIN` (`Unfolding`/`TableChain`).

---

## V. EPOCH 2 COUPLED CO-DESIGN & PARALLEL ORCHESTRATION (`E2.0 → E2.1 → E2.2`)

**Why the Stage Counter Resets Here:** Linear single-agent `Stage 41→42→...→50` iteration causes context drift and temporary scaffolding between coupled subsystems whose coherence depends on one another simultaneously (`CoupledJoint`, `PinStack`, `Flock`, `Field`, `AnsweredAct`, `Microscopy v3`). Instead, **Neon acts as Chief Architect & Orchestrator**, freezing ONE shared header contract (**`E2.0`**) on `main`, dispatching **four strictly disjoint parallel Helium workers (`T1–T4`)** in isolated `share` workspaces, and parallelizing local RTX 4080 Super + strictly-public Google Colab (`T4`/`L4`) verification before unified integration (**`E2.1`**) and multi-axis scaling (**`E2.2`**).

### `E2.0` Shared Contract (Landmark on `main`)
Freeze opaque-body headers `src/holarchy/joint.h`, `src/holarchy/pins.h`, plus `simplex.h` (`rollout_probe`), `resonance.h` (Flock/pins/merged quotient), `athena.h` (`athena-state-f` + `athena-state-e` backward read), `fiber_pool.h` (`athena_play_answered`), `geom_audit.h` (`GeomNormal/Persist/Lock`), `carto.h` (`CARTO_FUN`).

### Parallel Coupled Tracks (`T1–T4`, Disjoint File Ownership)
- **Track T1 (`e2/t1-core-play`, Core Integrity, Zero-Copy Laid Field & Answered-Act Play):** Owns `src/simplex/simplex.c`, `src/simplex/field.{c,card.c}`, `src/athena/{athena,fiber_pool}.c`, `programs/athena.c`. Fixes `AthenaRolloutSnap` (`rollout_probe`, `Steps` `unindex()`, `Registers` text/recent, `JointSnap`, `PinStack` copy) & `VerifiedRing` $R+1\times$ replay (ordered before `CosetAtlas`/`UnitAge`/`Resonance`); switches `athena_play_holarchy` to zero-copy `field_attach_laid` (skipping wasted L0 `flow` under `ext_drive`); drops dead `h->voiced` under `res.enabled`; purges `beam_select_sym` scalar `rew`/`pen`/`dup_imm`/`bonus` in favor of `pin_circulate_select`; implements `athena_play_answered` (`w=W(d)` paired updates, zero self-credit, zero discarded misses); wires `L21` `athena_sqrt_allocation` + `TensionDose` causally into `athena_hear_stream`; removes hardcoded `'\n'` in `segment_end`.
- **Track T2 (`e2/t2-coupled-joints`, Codec-Agnostic Cuts & Coupled-Joint Cayley/Bit-Plane Organ):** Owns `src/holarchy/{joint,holarchy}.c`, `src/ring/ring.c`. Implements `CoupledJoint` (chart-equivariant positional moves, live unbanned `Actions` + `Prerequisites` bijective Cayley & non-commuting `Interaction`, `planes.c` bit-plane XOR/carry + `relation.c` exact linear solver) as one `BoundaryDuality`-faithful `Knower`; fixes codec-agnostic `cut_of` (stopping digit/opcode shredding on `x86_asm`/`reg_isa`/`cayley_s4` and waking `Hold`/`Resonance` on raw `x86_bin`); removes `!T->m.laid.card` GPU bypass on `L25`; adds multi-`=` `Steps` support.
- **Track T3 (`e2/t3-pins-flock`, Closed-Mode PinStack, Flock Fusion, Impedance & Anti-Lock Circulation):** Owns `src/holarchy/{pins,resonance}.c`. Implements domain-general Hodge/DtN + `L16` chiral 3-cycle `PinStack`, context-conditioned rest (`code_py` clean past `self.`), and `pin_circulate_select` (`L05` face-current anti-lock + `L18` Flock mutual loss + $\Gamma=0$ halt, zero scalar rewards/repetition hacks); replaces sequential `resonance_apply` with `L18` precision-weighted Pythagorean Flock + `L09` submodular gating; merges `quot_m`/`coset_m`; strips unary `1+1+...` caps; raises `L3→L4 Tpow >= 750/1000` and `GEOM_PERSIST >= 100/1000` at `t=63..127` B (`wc -l resonance.c <= 2996`).
- **Track T4 (`e2/t4-microscopy-membrane`, Microscopy v3, Honest Obligations & Unified Membrane):** Owns `src/athena/{geom_audit,carto}.c`, `src/transport/membrane.c`, `docs/OBLIGATIONS.md`, `tools/obligation_check.py`. Implements zero-float `GEOM_NORMAL`, `GEOM_PERSIST`, `GEOM_LOCK`, `GEOM_HODGE_SPARSE`, `CARTO_FUN` ($\Delta\ln Z/\Delta t$ + live ANS push/pop); wires `alignment.c` causally into `Membrane` & prunes unread `q_gpu_cmp` + ASCII fallback; registers `L26–L31` and upgrades `obligation_check.py` to reject telemetry-only / GPU-bypassed `WIRED_LIVE` claims.

### `E2.1` Joint Integration & Dual Local + Colab Falsification Gate
Merge `e2/t1..t4` onto `main`, add `check_epoch2` to `programs/face_read.c`, and run in parallel on **local RTX 4080 Super** and **Google Colab T4/L4 (strictly public data only)**:
- **Integrity & Speed:** `make check`, `make check-card`, `ZERO_LEAKS_OK`, `SIZE_CHECK over=0`, `0` rollout drift, `2.0 GiB` 4-round play `< 60 s`, `100%` honest `obligation_check.py`, `0` scalar choosers.
- **Synergy ($I_3<0$) & Codecs:** `reg_isa` `>= 22/24`; `cayley_s4` (incl. relabelled) `>= 22/24`; `x86_bin` `Hold`/`Resonance` active (`sheets > 1`, `>= 100 mb/B` lift); `x86_asm` `<= 552 mb/B` with `0` digit-rest errors; `832/832` arith & `384/384` clauses intact.
- **Closed-Mode Coherence & Agency:** `GEOM_PERSIST >= 100/1000` at `t=63..127` B; `L3→L4 Tpow >= 750/1000`; `GEOM_LOCK` `lock<=4 <= 0.18`, `ret_H >= 5.0 b`; `code_py` clean past `self.`; `confirm_panel <= 1,573.0 mb/B`; `frust3_triples` cut `>= 50%`; answered-act play yields verified held-out gains; speech paired assignment `>= 70%` with `alignment.c` causally active.

### `E2.2` Multi-Axis Unified Scaling (`256 MiB → 1 → 4 → 8+ GiB`)
Only after `E2.1` clears every gate: scale on the 4-pillar unbroken-episode curriculum (**30% low-level & systems code** [ELF/PTX `.text` + disassembly + C/Rust/Python + traces], **25% mathematics & Lean 4**, **35% long-horizon prose & science**, **10% continuous multimodal**) at `1.5–4.0 MiB/s` (`< 20 GiB` flat `K3` RSS) with `10–15%` interleaved answered-act play, judged on the **6-axis Scorecard**: (1) stratified `BoundaryDuality` compression across all 4 pillars; (2) unseen $I_3<0$ ISA/Cayley/carry/code accuracy; (3) unfiltered 20-prompt transcripts + `GEOM_PERSIST/LOCK`; (4) held-out answered-act compile/run/prove/repair pass rate; (5) `MiB/s`, `Tpow`, `frust3_triples`, flat `K3` RSS; (6) formal honesty (`CPU == GPU == ASan`, `0` leaks, `0` scalar choosers).

---

## VI. STANDING GOVERNANCE & ANTI-DRIFT PROTOCOL

1. **Diagnose before patching:** Never add a write-only heuristic (beam penalty, rest special-case, regex cue) for a missing elementary relation; inspect `GEOM_NORMAL/PERSIST/LOCK` and `carto` first.
2. **Zero scalar governors (`G_authored`):** Every selection/learning law must express strictly **tension**, **mutual loss**, **preservation/self-abnegation**, or **world-returned paired comparison** — never external `rew` or `bonus`.
3. **Zero unary dial smuggling:** No `(size_t)1 << (1+1+...)` constants masquerading as structural laws; sizes come from hardware queries, MDL surplus, or exact representation invariants.
4. **Honest `WIRED_LIVE` bar:** A Lean obligation is `WIRED_LIVE` iff its live C/PTX symbol causally alters hearing, writing, compaction, growth, or scheduling on production `athena` (CPU *and* GPU).
5. **Single living source of truth:** Update this file (`docs/WHOLE_MACHINE_BLUEPRINT.md`) and [docs/OBLIGATIONS.md](OBLIGATIONS.md) in the same commit on every phase completion.
