# The Unified Wave-Digital Simplicial Medium

This document derives the unified wave medium built in [`src/wave`](../src/wave/wave.h) (and its card kernels in [`src/wave/wave.card.c`](../src/wave/wave.card.c)). It addresses the structural failure common to both the retired November stored-energy field (elliptic relaxation to stationary "soup") and the 1D suffix trie + adaptive LPC wrapper ([`programs/waves.c`](../programs/waves.c): frozen global pipe, choppy power-of-two jumps, horizontal static on MNIST, zero transfer between contexts without shared suffixes).

## 1. Opposing-Flux Algebra (No Privileged Sign)

Every bipolar wave amplitude, reflection coefficient, displacement, and correlation is an unsigned opposing pair:

$$w = (f, b) \in \mathbb{N} \times \mathbb{N}$$

Meeting two opposing fluxes annihilates the lesser into physical **annihilation heat**:

$$c = \min(f, b), \qquad (f', b') = (f - c, b - c), \qquad H \mathrel{+}= 2c$$

- **Reversal / reflection** swaps the two halves: $\overline{(f, b)} = (b, f)$.
- **Superposition** adds halves componentwise and cancels: $(f_1 + f_2, b_1 + b_2) \mapsto (f', b')$.
- **Product** multiplies aligned pairs into fore and opposed pairs into back:
  $$(f_1, b_1) \otimes (f_2, b_2) = (f_1 f_2 + b_1 b_2,\; f_1 b_2 + b_1 f_2)$$
- **L1 distance (mismatch heat)** between two wave states $a, b$ is $|a - b| = \operatorname{mag}(a + \overline{b})$.

No signed integer type, float, or random draw enters `src/wave/`.

## 2. Scale-Free Manifold & Turning-Point Discovery (Renormalization $\pi$)

Any raw unsigned stream $x_0, x_1, \dots, x_{n-1}$ enters with **zero modality tag** and **zero hardcoded width, depth, or period**. The medium tracks the observed range $[v_{\min}, v_{\max}]$, sets its equilibrium $\bar{x} = \lfloor(v_{\min} + v_{\max}) / 2\rfloor$, and launches a parallel multi-lag wave coherence sweep (`wave_lag_resonance_sweep` on the card):

$$R(P) = \sum_{t=P}^{n-1} u_t \otimes u_{t-P}, \qquad u_t = (x_t, \bar{x}) \text{ canceled}$$

Three physical regimes emerge strictly from the stream's own wave autocorrelation, with no `if (sight)` or `if (audio)` branch:

1. **Categorical Boundary Ports (`WAVE_MANIFOLD_PORT`, e.g., text):** Local displacement coherence $R(1) / E_0$ is negligible (consecutive byte values jump incoherently, producing high annihilation heat). Wave energy routes natively to the boundary-port coincidence complex and bidirectional time-reversal cavity (§4).
2. **Framed / 2D Helical Wave Field (`WAVE_MANIFOLD_FRAMED`, e.g., images):** High local coherence $R(1)$ plus a sharp turning-point peak at lag $P_1 > 3$ (on MNIST, $P_1 = 28$ with coherence $0.808$). Restricting (coarse-graining $\pi$) the stream by stride $P_1$ and running the same lag sweep discovers the macro-frame turning point $P_2$ (on MNIST, $P_2 = 28 \Rightarrow P_{\text{frame}} = P_1 P_2 = 784$).
3. **Continuous 1D Temporal Wave Field (`WAVE_MANIFOLD_CONTINUOUS`, e.g., speech):** High local coherence $R(1)$ decaying smoothly across short lags with no rigid global frame box.

## 3. Shared Interior Resonant Cavity (`WaveCavity`)

All three regimes share the **same dynamically grown interior resonant cavity** (`WaveCavity`):

- Each interior mode $k \in \{0, \dots, K-1\}$ holds a wave prototype $\mathbf{g}_k \in (\mathbb{N}\times\mathbb{N})^D$ accumulated over $n_k$ absorbed arrivals, plus directed 1st- and 2nd-order simplicial transition waveguides $(k_{t-1} \to k_t)$ and $(k_{t-2}, k_{t-1} \to k_t)$ that break detailed balance.
- **Parallel Card Heat Sweep (`wave_cavity_heat_sweep`, NVPTX `sm_89`):** One lane per mode $k$ computes exact unsigned weighted L1 annihilation heat between a live wave vector $\mathbf{x}$ (with optional visibility mask for two-sided gap repair) and all $K$ modes simultaneously:
  $$H_k(\mathbf{x}) = \sum_{j=0}^{D-1} w_j \left|\, x_j - \frac{g_{k,j}}{n_k} \,\right|$$
- **Mode Birth by Stress (No Fixed Cap):** When $\min_k H_k(\mathbf{x})$ exceeds the self-calibrated half-energy stress threshold, the medium divides and births a new interior mode; otherwise the best-matching mode absorbs $\mathbf{x}$ by passive impedance relaxation.
- **Autonomous Writing:** With the boundary left free, the cavity evolves deterministically from mode to mode using carried-remainder sigma-delta dealing ([`simplex_deal`](../src/simplex/simplex.h)) over its learned 2nd/1st-order directed waveguides—never freezing at the last heard frame.

## 4. Text Encoding & Zero-Suffix Transfer via Bidirectional Time-Reversal Collision

For discrete port streams (`WavePortCavity`), sharp local 2-simplex coincidences $(u_0, u_1) \to v$ operate alongside the shared interior cavity:

1. **Forward wave:** Active deep coincidence vertices $v \in A_t$ excite interior cavity modes $k$ through learned input conductances $G_{\text{in}}[k, v]$, which scatter to boundary ports through $G_{\text{out}}[k, y]$.
2. **Time-reversal return (Fink mirror):** When the world clamps arrival $y_t$, a backward wave reflects through $G_{\text{out}}[k, y_t]$ into the interior cavity.
3. **Collision remodeling:** At the mode $k^*$ where forward context excitation and time-reversed return wave collide (or where backward focusing identifies an existing focused mode), both $G_{\text{in}}[k^*, v]$ and $G_{\text{out}}[k^*, y_t]$ strengthen.

Consequently, two words with **zero shared characters** that share surrounding contexts (e.g., `"the cat sat"` and `"the dog sat"`) lock onto the **same interior mode $k^*$** via `"sat"`'s returning wave; later hearing `"the cat jumps"` extends $G_{\text{out}}[k^*, \text{'j'}]$, transferring wave flow directly from `"the dog "` to `"jumps"` without offline discrete graph collapse and without suffix overlap.

## 5. Coupled Fast Passive Wave Surfaces (Parametric Modulation)

### Continuous Temporal Surface (Audio)
- **Passive Schur–Levinson / Kelly–Lochbaum Tube:** Each quasistationary wave packet extracts exact unsigned `WavePair` PARCOR reflection coefficients $k_m$ strictly bounded inside unit scale ($|k_m| < Q$, guaranteed BIBO-passive by Schur–Cohn) after a passive 1st-order lip-radiation port, plus residual RMS envelope, pitch turning point $P_0$, and voicing ratio $V$.
- **Smooth Open-Loop Synthesis:** As `WaveCavity` steps autonomously across learned vocal-tract modes, all $k_m(t), P_0(t), V(t), E(t)$ **slew continuously sample-by-sample** (eliminating frame-edge clicks). Excitation combines a **phase-continuous `Turning` glottal derivative wave** (exact zero DC, no `16/17` ring-down death) with **coprime-prime broadband turbulence** (primes generated dynamically by trial division, zero RNG, zero tonal whistle), driving the inverse passive Kelly–Lochbaum lattice.

### Framed Spatial Surface (Vision)
- **Renormalization + 2D Huygens–TLM + Parametron Lock:** Each discovered $P_1 \times P_2$ frame restricts via $\pi$ (averaging $2\times 2$ cells) into `WaveCavity`. During writing, constructive superposition of compatible cavity modes projects onto the full $P_1 \times P_2$ grid via exact integer bilinear wave projection, passes through a 4-port 2D Huygens–TLM continuity step, and locks through a passive 2:1 bistable parametron map calibrated to the stream's own peak range.
- **Two-Sided Gap Repair:** Given a masked hole on an unseen frame, `wave_cavity_heat_sweep` evaluates rim-weighted L1 annihilation heat strictly on intact boundary cells, projects the minimum-heat cavity standing wave into the hole, and stitches the rim by iterated 2D Huygens–TLM relaxation.

## 6. Physical Evaluation Invariants (Replacing Bits-Per-Sample)

One-step teacher-forced bits/sample resets state every tick and rewards whitening filters that fail completely under free evolution. This module is judged by autonomous and perturbed physical invariants:

- **Audio:** Voicing autocorrelation persistence past `1.0–3.0 s` (after any prompt echo has vanished), waveform smoothness ($\operatorname{mean}|\Delta x| / \operatorname{mean}|x|$), syllable envelope modulation range, and unique vocal-tract modes visited.
- **Vision:** Visual inspection of open-loop frames, minimum per-pixel L1 distance to all training frames (non-memorization check), and held-out two-sided center-hole repair L1 error vs. local Laplace/TLM diffusion and blank fill.
- **Text:** Zero-suffix-overlap transfer (`"the dog "` $\to$ `'j'`, `"the owl "` $\to$ `'s'`, zero cross-class bleed), two-sided gap repair (`"the ___ sat"`), and clean prose generation shown whole.
