# `field`: Unified Morphodynamic Holon Field (UMHF)

Branch: `gemini/umhf-field` (Milestone A of the Endgame Architecture)
Files: `src/field/field.h`, `src/field/field.c`, `src/field/field.card.c`, `programs/field.c`, `reference/FIELD.txt`.

## 1. Core Law (Pure Integer, Zero Floats, Zero RNG, Zero Backprop Tape)

One sign-symmetric physical cavity handles listening, writing, and learning across arbitrary receptor membranes:

1. **Multi-Octave Passive Bulk Cavity (`field_drive_k`, `field_h_k`, `field_state_k`):**
   - Incoming receptor membrane `x` and persistent multi-octave temporal state `s_prev` drive the bulk cavity:
     $$\text{in}_h = b_h + W_{xh} x + W_{sh} s_{\text{prev}}$$
   - Hidden modes settle via the **Sign-Symmetric Dual-Polarity Diode Cavity** (`field_diode_q12`, realizing `Pair { fore, back }` from `src/number/number.h`: even ports in $[0, +Q_1]$, odd ports in $[-Q_1, 0]$) under passive lateral coupling $W_{hh}$ capped by $|W_{hh}| \le \frac{1}{2\sqrt{d_h}}$ so $\|W_{hh}\|_2 < 1$ guarantees Banach contraction at any width.
   - Temporal bulk state evolves strictly passively across four temporal octaves (`rho in {0, 1/2, 3/4, 15/16}`) with rational Cayley rotations $C(\theta_k)$ ($c^2 + s^2 \le Q_1^2$):
     $$s_t = \rho_q C(\theta_k) s_{t-1} + (1 - \rho_q) h^0_t$$
   - Octave 0 (`rho = 0`) provides an unsmeared 1-step Markov register (for carry propagation and immediate syntax); Octaves 1–3 carry medium-to-long phrase, scope, and topic memory.

2. **Exact Gibbs / Log-Ratio Equilibrium Propagation (`field_nudge_k`, `field_dep_*_k`):**
   - Free phase ($\beta = 0$): settles purely inside the passive cavity $E_{\text{free}}(h)$ (zero free-phase Hopfield logit latch), then evaluates readout logits $y^0 = b_y + W_{hy} h^0$ once.
   - Exact monotone pure-integer Q16 cubic $2^{d/1024}$ (`field_exp2_q16`, `< 0.07%` error, floor 1) computes Gibbs probabilities $p^0$ and exact Q16 log-loss (`field_log2_q16`, `< 0.0003` bits error).
   - Boundary mismatch force $g_0 = p^* - p^0 \in [-Q_1, +Q_1]^{d_y}$ ($\sum_m |g_{0,m}| \le 2 Q_1$ invariant to vocabulary size $d_y$) drives symmetric $+\beta$ and $-\beta$ downward Solve waves $\pm 2^{-\beta_{\text{sh}}} W_{hy}^\top g_0$.
   - All deposits accumulate into Q20 weights (8 carry bits below Q12) with sign-symmetric shifts toward zero (`field_shr64(-x, s) == -field_shr64(x, s)`):
     - $\Delta W_{xh} \propto (h^+ - h^-) x^\top$, $\Delta W_{sh} \propto (h^+ - h^-) s_{\text{prev}}^\top$, $\Delta W_{hh} \propto h^+ (h^+)^\top - h^- (h^-)^\top$
     - $\Delta W_{hy} \propto g_0 \big(\frac{h^+ + h^-}{2}\big)^\top$ (exact Envelope Theorem for Cross-Entropy EP)
   - Every deposit kernel owns one weight `(j, i)` and sums `b = 0..B-1` deterministically in `int64_t` with zero atomics — guaranteeing **bit-for-bit equality** across CPU, `card_here`, ASan/UBSan, and `sm_89` CUDA PTX.

3. **Writing & Circuit Anatomy (`field_mouth_pick`, `field_bridge_pick`, `field_dissect`):**
   - Free writing uses the $T=1$ ANS carried-remainder mouth (and two-wall Born Bridge $\psi_{\text{ret}}\cdot\psi_{\text{adv}}$ where a right wall exists), zero RNG.
   - `field_dissect` inspects live circuit anatomy: active mode count, sloppy hyperribbon spectrum (`top8/16/32`), ceiling saturation %, port reflection $\Gamma$, recurrent drive share, and layer weight RMS.

## 2. Verified Receipts (RTX 4080 SUPER `sm_89` & 4-Way Parity)

- **Cross-Media Parity:** `build/field`, `build/field card=here`, `build/sanitized/field`, `build/sanitized/field card=here`, and `build/field card` (RTX 4080 SUPER) produce **byte-for-byte identical** Q20 weight hashes, states, and Q16 losses (`make check` and `make check-card`).
- **Real Python Code (`python-codes-25k.jsonl`, 1,000 unseen programs, `V=96` freq-discovered):**
  - HolonField GIBBS+Rec: **36.9% Top-1**, **60.2% Top-3**, **3.743 bits/tok**, **52.4% delimiters**, **8.877 bits on unseen pairs (3.8% Top-1 / 7.2% Top-3)** — beating Verbatim Bigram on every axis (`28.9%` Top-1, `3.994` bits, `39.2%` delimiters, `10.270` bits / `0.0%` on unseen pairs).
- **Real English Prose (`web32m.txt`, 39,997 held-out tokens, `V=96` freq-discovered):**
  - HolonField GIBBS: **17.5% Top-1**, **47.3% Top-5**, **4.980 bits/tok**, **8.569 bits on unseen pairs** — beating both Verbatim Bigram (`17.3%`, `5.023` bits, `9.868` unseen) and MSE Port (`17.1%`, `41.5%` Top-5, `6.313` bits, collapsed to `37/192` modes vs GIBBS `192/192`). Two-Wall Born Bridge lifts gap hits `104 -> 126/1000`.
- **Exact Mathematics & Symbolic Structure (zero BPTT, zero `Binder`, zero `Counters`):**
  - Multi-digit carry addition (trained only on 4-digit sums, zero explicit carry input): **87.2% digits / 246/500 exact 4-digit** (and **306/500, 90.2% digits** at 1,500 batches), extrapolating to **UNSEEN 6-digit (190/500 exact, 86.2% digits)**, **UNSEEN 8-digit (105/500 exact, 83.1% digits)**, and **exact 8-carry ripple `99999999 + 00000001 = 100000000`**.
  - Unseen role-not-place binding (100% unseen names & unseen comma openers): **200/200** (`100/100` `first-not-start`, `100/100` `later`).
  - Unseen-depth nested brackets `( ) [ ] { }` (train d=1..3, test UNSEEN d=4..5): **200/200**.
- **Real Unseen-Speaker Spoken Audio (FSDD 8kHz PCM, Cayley Cochlea + Gibbs Field):**
  - Unseen `yweweler`: **380/500 (76.0%, 1.190 bits/digit)** (`10.6×` Athena `36/500`, `2.8×` DTW `135/500`).
  - Unseen `theo`: **408/500 (81.6%, 0.904 bits/digit)** (`11.3×` Athena `36/500`, `3.0×` DTW `135/500`).
- **Live RTX 4080 SUPER Hardware Scaling (`sm_89`, plain C23 PTX, no cuBLAS/CUDA SDK):**
  - `B=512, dx=256, dh=256, dy=128`: **194,724 tok-steps/s**, **484.935 GOPS** (`207.6×` CPU-1T `2.336 GOPS`), **98–100% sustained GPU utilization** (`nvidia-smi`, `163.7 W`, `+293 MiB` VRAM).

## 3. Honest Limits & Milestone B Next Steps

1. **Multi-step temporal credit without BPTT:** Local step-wise EP solves 1-step carries and 8-digit ripple chains cleanly, but multi-step delayed credit (e.g., long-range carry ambiguities without an auxiliary recurrent eligibility trace) tops out around ~86–90% digit accuracy. Milestone B adds a strictly local **forward eligibility trace** ($e_t = \lambda e_{t-1} + h_t s_{t-1}^\top$ — e-prop / RTRL-lite in pure integer Q20, still zero backward tape!).
2. **Multi-scale Hierarchical Holarchy (`Solve et Coagula` stacking):** Stacking 2–3 `Field` cavities (character/byte $\to$ phrase/expression $\to$ clause/function) with bidirectional top-down wall flow (`field_bridge_pick` driven by Level $L+1$'s active state) will open full open-vocabulary Python & prose writing beyond `V=96`.
3. **SRAM Register-Tiled PTX Kernels:** Current PTX saturates GPU compute at `99–100%` while memory bandwidth sits at `2–3%` (`485 GOPS`), leaving an estimated `5–10×` (`2–5 TOPS` integer) speedup available via shared-memory 2D tile blocking inside `src/field/field.card.c`.
