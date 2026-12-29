# Fibered Lubricity and Grand Canonical Cross-Partial Resonance

*Date: 2026-12-26*
*Formal verification:* [`lean/HolonicsResearch/HNN/FiberedResonance.lean`](../lean/HolonicsResearch/HNN/FiberedResonance.lean) (33 theorems) and [`lean/HolonicsResearch/HNN/ChartSubmodularity.lean`](../lean/HolonicsResearch/HNN/ChartSubmodularity.lean) (5 theorems), Lean `v4.33.0`, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only.

---

## 1. The Structural Failure Being Repaired

Across Stages 9–24, `Simplex` (`src/simplex/simplex.c`) forced all context through a single 1D contiguous exact-literal suffix chain draining directly into one unconditioned global `ground`, while twelve post-hoc text-bound organs (`causal.c` at 4,976 LoC, `bridge.c`, `locale.c`, `Registers`, `Counters`, `durations()`, `release_text()`) were bolted onto `resolve()` to compensate. That conflation created three simultaneous defects:

1. **Zero slip plane between micro-exactness and macro-regime ($\varepsilon = 1$ gas phase).** Hyper-brittle exact micro-faces are a mathematical superpower: they carry maximal Fisher curvature $\chi^2(P_v \Vert P_0)$, zero pooling loss ($\mathcal{H} = 0$), and exponential recombination across orthogonal congruences (`2026-10-24 ONE_FACE_LAW`). They only fracture coherence because when one novel symbol breaks the deepest suffix face, the wave drains straight into the unconditioned global ground, tearing across macroscopic domains at shared pinch-points (`SPACE`, punctuation, `0`-silence, blank rows).
2. **Hidden `BoundaryDuality` breach on free emission.** `src/simplex/simplex.c:4261-4307, 4371` gates the IIA-violating squaring warp (`durations()`) on `if (commit)` (`commit = !choice`), hiding it from teacher-forced meters (`confirm_panel`, `Carto`) while still running it on free writing (`holarchy_say`).
3. **Modality apartheid and unused transport geometry.** `programs/athena.c:57` hardcodes bytes `0..7` as sensory (`Rings`/`Membrane`) and `8..255` as text (`Registers`/`CausalFaces`/`Bridge`/`Locale`), while `src/transport/` (`Trail`, `Live`/`Relay`, `Cohorts`, `Relation`, `Alignment`, `Recall`) already contains gauge-invariant $(X, A, \tau)$ path signatures, $O(n)$ pointed Lévy-area attention, and unsupervised balanced excursion discovery that `src/holarchy/` never wired into generation.

---

## 2. The Unifying Law (Two Conserved Rational / Log-Chart Equations)

No IEEE floats, no $QK^\top$, no byte-range walls, no zero-stripping, and **one identical law for both hearing and writing** (rational product form in `FiberedResonance.lean`, identically equivalent to unclamped additive log-chart softmax in `LogChartEnclosure.lean`).

### Equation 1 — Lubricated Macroscopic Sheet Transport (Slow Slip Plane)

Maintain a conserved ephemeral sheet wave $\mu_t \in \Delta(B)$ with lubricity $\varepsilon \in (0, 1)$ (critical scale $\varepsilon^* \sim 1/\tau_{\text{sheet}}$) and stationary sheet prior $\bar{w} \in \Delta(B)$:

$$\tilde{\mu}_t(b) = (1 - \varepsilon)\mu_t(b) + \varepsilon \bar{w}(b), \qquad P_0^{(t)}(y) = \sum_{b \in B} \tilde{\mu}_t(b) P_b^{\text{base}}(y)$$

After crossing $x_t$ (clamped or free), transport $\mu$ by exact Bayesian carry (`TransferPrice.carry`):

$$\mu_{t+1}(b) = \frac{\tilde{\mu}_t(b) P_b(x_t)}{\sum_{b'} \tilde{\mu}_t(b') P_{b'}(x_t)}$$

Durable sheet bases $P_b^{\text{base}}$ update **only** on clamped hearing (zero self-credit); on free emission $\mu_t$ is an exact martingale (`lubricated_free_martingale`).

- **Lubricated slip without tearing (`neutral_escape_exact`, `neutral_escape_l1_bound`, `neutral_escape_kl_bound`):** when hyper-brittle exact faces break on a sheet-neutral novelty, $\|\mu_{t+1} - \mu_t\|_1 \le 2\varepsilon$ and $D_{\text{KL}}(\mu_t \Vert \mu_{t+1}) \le \log(1 / (1 - \varepsilon))$, independent of alphabet size or sheet count.
- **Unannounced phase transitions (`lubricated_path_lower_bound`):** across arbitrary sheet switches, path mass retains at least $w(b_0) \prod_t \text{switchFactor}(\varepsilon, w) \prod_t P_t(b_t)$, separating jammed glass ($\varepsilon = 0$) and tearing gas ($\varepsilon = 1$) from the superlubric smectic phase.

### Equation 2 — Grand Canonical Cross-Partial Resonance (Transverse Conjunction)

Over the lubricated ambient base $P_0^{(t)}$, couple $G$ parallel modality-agnostic congruence charts $Q_g$ (each with its **own** stationary reference ground $\bar{P}_g$):

$$P_{\text{coupled}}(y) = \frac{1}{Z} P_0^{(t)}(y) \prod_{g=1}^G \frac{Q_g(y)}{\bar{P}_g(y)}, \qquad Q_g(y) = (1 - h_g)\bar{P}_g(y) + h_g \hat{Q}_g(y)$$

The transverse charts are uniform across all modalities:
- $Q_{\text{exact}}$: exact micro-face `Simplex` (preserves physical metric extent, including `0`-gaps and spaces verbatim).
- $Q_{\text{quot}}$: congruence-quotient `Simplex` lifted to fine ports via exact minimum-KL `fiberLift` (`fiberLift_push`, `fiberLift_pythagorean`, `fiberLift_gain_eq`).
- $Q_{\text{event}}$: parallel non-idle event-clock quotient `Simplex` (advances only on non-idle crossings $\phi(y) \neq 0$, lifted conditionally so the idle port ratio is identically $1$, bridging arbitrary-length metric `0`-gaps without stripping `0`).
- $Q_{\text{contact}}$: pointed Lévy-area non-contiguous incidence (`src/transport/live.c`) over quotient-fiber and recurrence-coincidence landmarks $(\phi(x), \mathbf{1}[x = x_{\text{cue}}])$, plus unsupervised balanced excursion quotienting (`Live.balance` + `e->interior`).

Key algebraic properties (verified in `FiberedResonance.lean`; unclamped additive log-chart equivalence verified in `LogChartEnclosure.lean`):
- **Shared-ground neutrality (`gc_shared_ground_neutral`):** dividing a globally trained chart by its own ground $\bar{P}_g$ leaves $P_0^{(t)}$ identically untouched when $Q_g$ collapses to $\bar{P}_g$ on a cross-sheet pinch point (whereas dividing by $P_0^{(t)}$ inverts the sheet prior).
- **Zero-dilution dropout & zero self-squaring (`gc_dropout`, `gc_single_chart`):** a broken chart ($h_k = 0$) drops out identically; one active chart reproduces $Q_0$ exactly.
- **Radon–Nikodym covariance & automatic conflict slip (`gc_pair_Z_cov`, `gc_pair_disjoint_slip`):** $Z_2 = 1 + h_1 h_2 \operatorname{Cov}_{P_0}(\hat{r}_1, \hat{r}_2)$. Coinciding charts resonate constructively; disjoint conflicting charts never hit $0/0$ and slip cleanly to the exact odds-weighted mixture with $Z_2 = 1 - h_1 h_2 > 0$.
- **Exact IIA coarse-graining invariance (`gc_coarse_graining_iia`):** directly repairs `BoundaryDuality.durations_violates_iia`.

---

## 3. Controlled Empirical Receipts (`proto_fibered.c`)

Linked directly against real `src/simplex/` and `src/transport/` (`clang -std=c23 -O2 -Wall -Wextra -Werror`, zero `causal.c`, zero `bridge.c`, zero `locale.c`, zero `Registers`, zero `durations()`):

| Experiment | Regime / Arm | Measured Result |
|---|---|---|
| **Exp 1: Lubricity Phase Diagram (576 free steps)** | `eps = 0` (glass) | `0/576` tears (`0.0%`), `95.8%` re-ignite, switch latency **`7.0`** steps |
| | **`eps = 1/64` (superlubric)** | **`0/576` tears (`0.0%`), `95.8%` re-ignite, switch latency `2.0` steps** |
| | `eps = 1` (current Simplex gas) | **`288/576` tears (`50.0%`)**, `95.8%` re-ignite, switch latency `1.0` step |
| **Exp 2: Zero-Shot Relational Recombination** *(100% unseen entities `>= live.n` + 100% unseen ops + 50/50 swapped clauses, 0 lines SVO)* | Baseline (`Q_exact`) | `0/32` unseen op class, `0/32` swapped unseen entity |
| | `Q_exact × Q_quot` (`fiberLift`) | **`32/32`** unseen op class, `0/32` swapped unseen entity |
| | `Q_exact × Raw Live` | `0/32` unseen op class, `0/32` swapped unseen entity |
| | **Full `Q_exact × Q_quot × Fibered Live`** | **`32/32` unseen op class, `32/32` swapped unseen entity** |
| **Exp 3: Unsupervised Nested Excursions (`Live`)** *(unseen cross-nested depth-3)* | Learned `balance()` + `e->interior` | **`2` pairs discovered, `3` nested cuts, `32/32` inner close, `32/32` mid close, `32/32` outer entity** |
| **Exp 4: Shifted + Time-Reversed 8×4 Sensory Modality w/ Variable Metric `0`-Gaps** *(zero pixel overlap, gap = 4 > max train gap 3)* | `transport_read()` Lévy area fibers | **`6/6` exact fibers** (`shift0=[1,2,3\|4,5,6]`, `shift1=[1,2,3\|4,5,6]`) |
| | Unlubricated gas (`eps = 1`) | `9/18` sheet lock, `3/18` next gesture |
| | Lubricated 1-clock (`Q_ex × Q_quot`) | `18/18` sheet lock, `6/18` next gesture |
| | **Two-Clock (`Q_ex × Q_quot × Q_event`, zero `0`-strip)** | **`18/18` sheet lock, `18/18` shifted next gesture** |
