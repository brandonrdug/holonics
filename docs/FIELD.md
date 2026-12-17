# `field`: Unified Morphodynamic Holon Field (UMHF)

Branch: `gemini/umhf-field` (Milestones A + B of the Endgame Architecture)
Files: `src/field/field.h`, `src/field/field.c`, `src/field/field.card.c`, `programs/field.c`, `reference/FIELD.txt`.

## 1. Core Law (Pure Integer, Zero Floats, Zero RNG, Zero Backprop Tape)

One sign-symmetric physical cavity handles listening, writing, and learning across arbitrary receptor membranes:

1. **Sign-Symmetric Dual-Polarity Diode Cavity (`field_diode_q12`, `Pair { fore, back }` from `number.h`):**
   - Incoming receptor membrane `x` and persistent multi-octave temporal state `s_prev` drive the bulk cavity:
     $$\text{in}_h = b_h + W_{xh} x + W_{sh} s_{\text{prev}}$$
   - Even ports conduct forward polarity $[0, +Q_1]$; odd ports conduct back polarity $[-Q_1, 0]$ (100% sign-symmetric, 1-Lipschitz passive, sharp nonlinearity at `0`).
   - Lateral coupling $W_{hh}$ is capped by $|W_{hh}| \le \frac{1}{2\sqrt{d_h}}$ so $\|W_{hh}\|_2 < 1$ guarantees Banach contraction at any width; resting diode threshold bias $b_h$ is passively damped and bounded to $|b_h| \le \frac{1}{2} Q_1$ (`>> sh_xh + 3`) so sparse open-vocabulary streams cannot kill hidden modes.
   - Temporal bulk state evolves passively across four octaves (`rho in {0, 1/2, 3/4, 15/16}`) with rational Cayley turns $C(\theta_k)$:
     $$s_t = \rho_q C(\theta_k) s_{t-1} + (1 - \rho_q) h^0_t$$

2. **Exact Gibbs / Cross-Entropy Equilibrium Propagation (`field_nudge_k`, `field_dep_*_k`):**
   - Free phase ($\beta = 0$) settles purely inside $E_{\text{free}}(h)$ (zero free-phase Hopfield logit latch), then evaluates readout logits $y^0 = b_y + W_{hy} h^0$ once.
   - Exact monotone Q16 cubic $2^{d/1024}$ (`field_exp2_q16`, `< 0.07%` error, floor 1) and exact Q16 `log2` (`field_log2_q16`, `< 0.0003` bits error) compute Gibbs posteriors $p^0$ and exact bits/symbol.
   - Boundary mismatch force $g_0 = p^* - p^0 \in [-Q_1, +Q_1]^{d_y}$ ($\sum_m |g_{0,m}| \le 2 Q_1$ invariant to vocabulary size $d_y$) drives symmetric $\pm\beta$ Solve waves $\pm 2^{-\beta_{\text{sh}}} W_{hy}^\top g_0$.
   - Q20 deposits use sign-symmetric shifts toward zero (`field_shr64(-x, s) == -field_shr64(x, s)`):
     - $\Delta W_{xh} \propto (h^+ - h^-) x^\top$, $\Delta W_{sh} \propto (h^+ - h^-) s_{\text{prev}}^\top$, $\Delta W_{hh} \propto h^+(h^+)^\top - h^-(h^-)^\top$
     - $\Delta W_{hy} \propto g_0 \big(\frac{h^+ + h^-}{2}\big)^\top$ (exact Envelope Theorem for Cross-Entropy EP).

3. **Milestone B1 — Strictly Local Forward-Only Temporal Credit (`FIELD_FLAG_ELIGIBILITY`, $O(1)$ Memory, Zero BPTT):**
   - Keeps only the previous local spacetime slice `(x_prev, s_prev2, mask_prev)` ($O(B(d_x + d_h))$ fixed memory regardless of sequence length $T$).
   - When the contrastive Solve wave `dh_diff = hp - hm` enters the cavity at step $t$, it reflects locally across the $W_{sh}^\top$ memory junction:
     $$\delta_{\text{prev}, k} = \psi_{t-1, k} (1 - \rho_k) \big(W_{sh}^\top (h^+_t - h^-_t)\big)_k \gg Q$$
     and deposits locally onto `(x_prev, s_prev2)`. Across training epochs this performs physical Bellman bootstrapping of multi-step state automata without any backward tape.

4. **Milestone B2 — Stacked 2-Level Bidirectional Holarchy (`FieldStack`):**
   - Level 0 (fast token cavity) runs every step $t$; Level 1 (slow structural cavity) coagulates L0's slow bulk octaves every $K$ ticks, feeds a smoothed passive EMA top-down Solve wall `l1_top` (`>> 2`) back into L0, and combines an exact Bayes prior-subtracted log-ratio tilt `y_comb = L0.y0 + ((L1.y0 - L1.b_y) >> 3)` at the mouth.

5. **Milestone B3 — 4×4 Register-Tiled Branchless Q12-Mirrored `sm_89` PTX Kernels (`src/field/field.card.c`):**
   - Weight deposits maintain Q12 mirrors and coalesced transposes (`w_hy_t_q12`, `w_sh_t_q12`) once per update.
   - Forward, relaxation, reflection, and deposit kernels tile `4×4` output blocks in registers (16 branchless `mad.wide.s32` FMAs from 8 loads, zero barriers, zero atomics, clean boundary fallback for arbitrary non-multiple-of-4 dimensions) — **bit-for-bit identical** across CPU, `card_here`, ASan/UBSan, and `sm_89` RTX 4080 SUPER.

## 2. Verified Receipts (RTX 4080 SUPER `sm_89` & 4-Way Parity)

- **Cross-Media Parity (`make check` + `make check-card`, all 7 modules):**
  - `build/field`, `build/field card=here`, `build/sanitized/field`, `build/sanitized/field card=here`, and `build/field card` (covering 4×4 fast path, non-multiple-of-4 boundary path, B1 Reflected Eligibility, and B2 `FieldStack`) are **100% byte-for-byte identical** (`0` diffs across all 7 modules).
- **B1 Exact Multi-Digit Carry Addition (trained ONLY on 4-digit sums, zero BPTT, zero carry input):**
  - Step-Local EP (Milestone A): 4-dig `301/500 (60.2%)`, 6-dig `177/500`, 8-dig `97/500`, 16-dig `17/500`, 32-dig `1/500`.
  - **Reflected Eligibility (Milestone B1):**
    - Unseen 4-digit: **500/500 (100.0%)**, 2,500/2,500 digits
    - UNSEEN 6-digit: **500/500 (100.0%)**, 3,500/3,500 digits
    - UNSEEN 8-digit: **500/500 (100.0%)**, 4,500/4,500 digits (`99999999 + 1 = 100000000` EXACT)
    - UNSEEN 16-digit: **498/500 (99.6%)**, 8,498/8,500 digits (100.0%)
    - UNSEEN 32-digit (8× training length): **494/500 (98.8%)**, 16,494/16,500 digits (100.0%)
- **Exact Symbolic Structure (zero `Binder`, zero `Counters`):**
  - Unseen role-not-place binding (100% unseen names & comma openers): **200/200** (`100/100` `first-not-start`, `100/100` `later`).
  - Unseen-depth nested brackets `( ) [ ] { }` (train d=1..3, test UNSEEN d=4..5): **200/200**.
- **B2 Open-Vocabulary `V=256` Real Python Code (`python-codes-25k.jsonl`, 12,000 train $\to$ 1,000 UNSEEN programs, 24,997 held-out tokens):**
  - Verbatim Bigram: `31.3%` Top-1, `4.061` bits, `41.9%` delimiters, `0.0% / 11.068` bits on unseen pairs.
  - 1-Level `Field` (+Eligibility): **33.9% Top-1**, **57.5% Top-3**, `4.133` bits, **48.5% delimiters**, **2.3% Top-1 / 4.6% Top-3 / 10.444 bits on unseen pairs**, `256/256` modes, `sat=0.9%`.
  - **2-Level `FieldStack` (`L0` + `L1` slow wall):** **35.1% Top-1** (`+3.8%` over Bigram, `+1.2%` over 1L), **57.9% Top-3**, **52.5% delimiters** (`+10.6%` over Bigram, `+4.0%` over 1L), lower port reflection (`71.5%` vs `73.3%`), `256/256` modes, `sat=0.5%`.
- **Real Python Code `V=96` & English Prose `V=96` (`web32m.txt`):**
  - Python `V=96`: **36.9% Top-1** (`+8.0%`), **60.2% Top-3**, **3.743 bits** (vs Bigram `3.994`), **52.4% delimiters**, **8.877 bits on unseen pairs** (vs `10.270`).
  - Prose `V=96`: **17.5% Top-1**, **47.3% Top-5**, **4.980 bits** (vs Bigram `5.023` and MSE `6.313`), **8.569 bits on unseen pairs** (vs `9.868`), Born Bridge `104 -> 126/1000`.
- **Real Unseen-Speaker Spoken Audio (FSDD 8kHz PCM, Cayley Cochlea + Gibbs Field):**
  - Unseen `yweweler`: **380/500 (76.0%, 1.194 bits/digit)** (`10.6×` Athena `36/500`, `2.8×` DTW `135/500`).
  - Unseen `theo`: **409/500 (81.8%, 0.921 bits/digit)** (`11.4×` Athena `36/500`, `3.0×` DTW `135/500`).
- **B3 RTX 4080 SUPER Hardware Scaling (`sm_89`, 4×4 register-tiled plain C23 PTX):**
  - `B=64, dh=128`: **202,478 tok-steps/s**, **139.3 GOPS** (vs CPU-1T `7,596 tok/s`, `5.227 GOPS`).
  - `B=256, dh=256`: **236,264 tok-steps/s**, **588.4 GOPS** (`+85.6%` over Milestone A `317.1 GOPS`).
  - `B=512, dh=256`: **273,414 tok-steps/s**, **680.9 GOPS** (`+40.4%` over Milestone A `484.9 GOPS`).
  - `B=512, dx=512, dh=512, dy=256`: **126,694 tok-steps/s**, **1,262.1 GOPS (`1.262 TOPS` pure integer)**, sustained 98–100% GPU utilization (`nvidia-smi`), zero CUDA SDK/cuBLAS.

## 3. Honest Limits & Milestone C Direction

1. **Coarse L1 objective on high-entropy prose (`6B`):** Predicting a single fine token at stride `K=4` works strongly on structured Python code (`L1 refl=84.1%`, lifting Top-1 to `35.1%` and delimiters to `52.5%`), but on noisy Stack Exchange prose (`L1 refl=96.2%`) single-token coarse targets stay high-entropy (`1-Level` beats `2-Level` at `5.952` vs `7.003` bits). Milestone C gives L1 a **multi-token window distribution target** (matching `src/hold/`'s stretch distribution rather than a single token at tick `4k`).
2. **Ultra-long pure carry ripples (>13 consecutive `9+0` steps):** 32-digit random sums reach `494/500 (98.8%, 16,494/16,500 digits)`, while a synthetic 32-nine pure ripple (`999...9 + 1`) decays around step 14–21 because slow octaves (`rho = 3/4, 15/16`) drift during unseen 20-step constant inputs. Milestone C adds gated self-stabilizing slow-octave normalization or curriculum spans.
3. **Subword / Byte-to-Token Open Vocabulary & Multi-GPU / Shared-Memory Tiling:** Current `1.262 TOPS` uses zero `__shared__` memory (preserving 100% `card_here` compatibility without touching `src/card/`). Adding an optional 2D-tiled `card_run_grid` path in `src/card/` opens `4–8 TOPS` pure integer on a single RTX 4080 SUPER, enabling full-corpus 25k-program Python + GSM8K math + `web32m` training in minutes.
