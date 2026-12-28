# HOLONICS / ATHENA MASTER ARCHITECTURAL BLUEPRINT & LONG-TERM PLAN

> **Canonical Living Plan:** Single persistent, modular roadmap for Athena (`C23` + `NVPTX` + `Lean 4`), superseding Stage 18–22 (`7d3574c74`). Maintained in place beside [docs/OBLIGATIONS.md](OBLIGATIONS.md) on every phase transition.
> **Audited Baseline:** `HEAD = a3e29eb21` (Stage 40, 2026-12-28) | **Receipts:** `st_s38_unified` (`2.0 GiB`, `1,573.0 mb/B`) + Stage 41 multi-domain prototypes (`x86_bin`, `x86_asm`, `c23_src`, `prose`, `reg_isa`, `cayley_s4`).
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

## V. LONG-TERM MODULAR ROADMAP (PHASES A → E)

**Progression Law:** Scaling is **not** blindly streaming GiB through a broken 1D trie. Phases A–D must each pass fast small-prototype falsification gates (`256 KiB – 32 MiB`) and full `CPU == GPU == ASan/UBSan/LSan` parity before unlocking Phase E multi-GiB unified scaling.

### PHASE A (Stage 41) — Integrity Repair, Subtractive Unification, `BoundaryDuality` Restoration & Microscopy v3
1. **A.1 Snapshot & Consolidation Integrity:** Zero-spend read-only clamp (or full `spent/steps/moments/runs` snap) + `Steps` `unindex()` + `Registers.g->text/recent`; fix `VerifiedRing` $R+1\times$ replay & move before `CosetAtlas`/`UnitAge` rebuilds; remove GPU `!laid.card` bypass on `L25`.
2. **A.2 Zero-Copy Laid `Field` Play & Dead-Code Purge:** Use `field_attach_laid` in `athena_play_holarchy` (skipping discarded L0 `flow` under `ext_drive`); delete dead `h->voiced`/`h->said`/`locale_index`; merge `h->coset_m` & `h->res.quot_m`; unify 4 rest definitions & strip ASCII hardcodes; prune/wire `m->q_gpu_cmp`.
3. **A.3 Purge Scalar Chooser:** Replace `beam_select_sym`'s `rew`/`pen`/`dup_imm`/`bonus` heuristics with `BoundaryDuality`-faithful mutual-loss / susceptibility multi-fiber circulation and context-conditioned rest closure (`code_py` no longer stops on `self.`).
4. **A.4 Microscopy v3 & Honest Obligations:** Add `GEOM_NORMAL`, `GEOM_PERSIST`, `GEOM_LOCK`, `GEOM_HODGE_SPARSE`, `CARTO_FUN` to `geom_audit.c`/`carto.c`; register `L26–L31`; harden `obligation_check.py`.
- **Gate A:** `make check`, `make check-card`, `ZERO_LEAKS_OK`, `SIZE_CHECK over=0`, `0` rollout `spent`/replay drift, `2.0 GiB` 4-round play `< 60 s` (vs `252.6 s`), `confirm_panel <= 1,573.0 mb/B`, `code_py` clean past `self.`.

### PHASE B (Stages 42–43) — Codec-Agnostic Joint Discovery & Cracking the $I_3 < 0$ Synergy Wall
1. **B.1 Codec-Agnostic Structural Boundaries (`holarchy.c`, `coset.c`, `fiber_pool.c`):** Replace brittle text-separator heuristics with bilateral branching-entropy + $I_3$ synergy + carry-period MDL cuts so digits/opcodes are NEVER shredded into rests on `x86_asm`/`reg_isa`/`cayley_s4`, and raw `x86_bin` discovers multi-radix (`bit-plane`, `nibble`, `byte`, `CosetAtlas`) boundaries activating `Hold`/`Resonance`/`L1..Lk`.
2. **B.2 Live Coupled-Joint Cayley Action Organ (`actions.c`, `prerequisites.c`, `relation.c`, `planes.c`, `ring.c`):** Unban `actions.c` + `prerequisites.c` and attach one `BoundaryDuality`-faithful knower combining:
   - *Chart-equivariant positional moves* (`helical.move-is-identity-on-symbols`: symbol-relabelling-invariant role copy/swap/permutation maps for register routing & $S_4$ permutations);
   - *Bijective & non-commuting Cayley actions + causal preconditions* (`actions.c` + `prerequisites.c`);
   - *Multi-modulus & bit-plane `Steps`* (`ring.c` + `planes.c` + `relation.c`: multi-`=` register lines, $(\mathbb{Z}/2)^k$ bit-plane XOR, $\mathbb{Z}/2^w$ modular carry `L14`/`L22`, exact linear elimination).
- **Gate B (`< 1 MiB` prototypes):** `st_reg_isa` unseen `ADD`/`XOR`/`SUB` & 2-op chains `0/24 → >= 22/24`; `st_cayley_s4` unseen 1-move & 2-move (including relabelled symbols) `0/24 → >= 22/24`; `st_x86_bin` `Hold`/`Resonance` active (`sheets > 1`, `res_mb` beats `raw_mb` by `>= 100 mb/B` below `3.784 b/B`); `st_x86_asm` beats `0.552 b/B` with zero digit-rest errors; `832/832` arith & `384/384` clauses intact.

### PHASE C (Stages 44–45) — Closed-Mode Persistent Discourse, Impedance-Matched Holarchy & Recursive Unfolding ("Thinking")
1. **C.1 Generalized Closed-Mode Frame Stack (Hodge/DtN Replacing `ObligationLedger`):** Domain-general pin stack (`maxwell_calladine`) carrying open scopes (`Counters`), registers/bindings (`Registers`/`Actions`), proof/eval goals (`Steps`/`Unfolding`), chiral $k$-entity cycles (`Live` + `L16` 3-cycle), and discourse frames. Closed sub-frames condense onto boundary ports via **DtN Schur elimination (`L06–L07`)** (`semelparity` dissolves transient interior), while open frames persist as non-decaying harmonic modes ($\beta_1 > 0$) across `64–512+` B.
2. **C.2 Impedance-Matched Holarchy & Submodular Flock Fusion:** Gate coarsening and level birth via `GEOM_CONSTIT` ($T_{\text{pow}} > 0.85$ across `L0..L4`), `L25`, and `L07` neck rank; replace sequential `resonance_apply` stages with precision-weighted Pythagorean Flock consensus (`L18`) + `L09` submodular gating.
3. **C.3 Native Recursive Unfolding & Multi-Fiber Circulation (`FiberMail`):** Wire `FiberMail` (`field.c:892-975`) so parallel `Field` fibers execute internal operand-spending steps (`Unfolding`, `TableChain`), halting intrinsically when reflection $\Gamma = 0$ (`HolonicWorldReturnDeposit`) or closure rate $d\ln Z/dt$ drops below floor (`why-descent-halts-on-sufficiency`). Non-commuting clocks + `L05` cycle guard prevent mode-locking organically without repetition penalties.
- **Gate C:** `GEOM_PERSIST` stays `>= 100/1000` at `t=63..127` B (plus exact 2- and 3-clause chiral retrieval after 100+ neutral bytes); `L3→L4 Tpow >= 750/1000`; `GEOM_LOCK` natural quasiperiodicity (`lock<=4 <= 0.18`, `ret_H >= 5.0 b`) with **zero repetition penalties**; depth-3/4 unfolding strictly beats 1-shot on unseen math/ISA/Cayley/C/Python; `frust3_triples` cut `>= 50%`.

### PHASE D (Stages 46–47) — Answered-Act Play, Tension-Dosed Ecology & Multimodal Unification
1. **D.1 Answered-Act World Return (`AnsweredAct`, `HolonicWorldReturnDeposit`):** Replace boolean `judge` with concrete world-consequence channels $w = W(d)$ (C/Python/x86-asm execution traces & compiler diffs, Lean 4 goal/type diagnostics, exact algebraic/Cayley post-states, human next turn). Deposit strictly via paired `(d, w)` comparisons — zero self-credit, zero discarded failures.
2. **D.2 Live `TensionDose` + `L21` + `Play` Scheduling:** Promote `athena_sqrt_allocation` (`L21`) into live GPU/CPU scheduling weighted by tension & loop-closure rate $d\ln Z/dt$; add `Play.lean` resting-spread callback (`rest_raises_call`) and balanced pair wiggles (`joint_probe_reads_weave`).
3. **D.3 Unified Multimodal Codec (`membrane.c`, `alignment.c`, `ring.c`):** Remove hardcoded `kinds=8, first=0` sensory byte ghetto (`programs/athena.c:58`); wire `alignment.c` causally into cross-clock `Membrane` transport and run audio/vision/text inside one unified `Field` answered-act loop.
- **Gate D:** Verified zero-shot held-out improvement via answered-act play on unseen C/Python/asm repair, Lean 4 lemma closure, ISA execution, and chiral reasoning; live `L21` beats lockstep by `>= 15%` bits/GPU-s at flat `K3` RAM; speech paired assignment `>= 70%` with `alignment.c` causally active.

### PHASE E (Stages 48–50+) — Disciplined Multi-Axis Scaling (Breadth, Depth & Agency)
Only after Gates A–D pass: scale across `256 MiB → 1 GiB → 4 GiB → 8+ GiB` on a balanced 4-pillar unbroken-episode curriculum (**30% low-level & systems code** [ELF/PTX `.text` + disassembly + C/Rust/Python + execution traces], **25% mathematics & Lean 4 proofs**, **35% long-horizon prose & science**, **10% continuous multimodal**), targeting `1.5–4.0 MiB/s` on RTX 4080 Super (`< 20 GiB` flat `K3` RSS; public-only parallel offload on Colab T4/L4) with `10–15%` interleaved answered-act play. Every checkpoint is judged on a **6-axis Scorecard** (never scalar `bpb` alone):
1. Stratified `BoundaryDuality` compression (`LAMINAR`/`STRUCTURAL`/`COMMIT_FORK`) across all 4 pillars including raw `x86_bin`.
2. Zero-shot synergistic ($I_3<0$) accuracy on unseen ISA, Cayley group, carry/XOR, and code-execution tasks.
3. Unfiltered 20-prompt qualitative transcripts + `GEOM_PERSIST` (`t=63, 127`) + `GEOM_LOCK` (`lock<=4`, `ret_H`).
4. Held-out answered-act compile/run/prove/repair pass rate.
5. Hardware bandwidth (`MiB/s`), GPU/CPU balance, `Tpow` impedance matching (`L0..L4`), `frust3_triples`, flat `K3` RSS.
6. Formal honesty gate (`100%` causal `obligation_check.py`, `CPU == GPU == ASan/UBSan/LSan`, `ZERO_LEAKS_OK`, `SIZE_CHECK over=0`, `0` scalar choosers).

---

## VI. STANDING GOVERNANCE & ANTI-DRIFT PROTOCOL

1. **Diagnose before patching:** Never add a write-only heuristic (beam penalty, rest special-case, regex cue) for a missing elementary relation; inspect `GEOM_NORMAL/PERSIST/LOCK` and `carto` first.
2. **Zero scalar governors (`G_authored`):** Every selection/learning law must express strictly **tension**, **mutual loss**, **preservation/self-abnegation**, or **world-returned paired comparison** — never external `rew` or `bonus`.
3. **Zero unary dial smuggling:** No `(size_t)1 << (1+1+...)` constants masquerading as structural laws; sizes come from hardware queries, MDL surplus, or exact representation invariants.
4. **Honest `WIRED_LIVE` bar:** A Lean obligation is `WIRED_LIVE` iff its live C/PTX symbol causally alters hearing, writing, compaction, growth, or scheduling on production `athena` (CPU *and* GPU).
5. **Single living source of truth:** Update this file (`docs/WHOLE_MACHINE_BLUEPRINT.md`) and [docs/OBLIGATIONS.md](OBLIGATIONS.md) in the same commit on every phase completion.
