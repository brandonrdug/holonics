# Adaptive-Bandwidth Dilation, Laminar-Recoil Pooling Loss, and Stokes-Conserving Cascades

This note accompanies [AdaptiveBandwidthCascade.lean](../lean/HolonicsResearch/Aeon/Production/AdaptiveBandwidthCascade.lean), extending [ZetaConstitutiveBounds.lean](../lean/HolonicsResearch/Aeon/Production/ZetaConstitutiveBounds.lean), [ReturnScales.lean](../lean/HolonicsResearch/Aeon/Production/ReturnScales.lean), and [GenerativeFlock.lean](../lean/HolonicsResearch/Aeon/Production/GenerativeFlock.lean). Every theorem cited below is machine-checked in Lean 4 without `sorry`, custom axioms, or `native_decide`. Proved finite algebra and real inequalities are kept cleanly separated from *architectural correspondence*.

---

## 1. Ballistic-Stride Telescoping Invariance

### Proved results

Consider a finite chord of $k$ transitions indexed by $i \in \{0, \dots, k-1\}$ with positive base weights $P_i > 0$ and positive boundary potentials $H_0, \dots, H_k > 0$. Define the potential-tilted transition weights:

$$Q_i = P_i \cdot \frac{H_{i+1}}{H_i}.$$

- **Exact telescoping (`ballistic_chord_telescopes`):** All interior potentials $H_1, \dots, H_{k-1}$ cancel identically:
  $$\prod_{i=0}^{k-1} Q_i = \left(\prod_{i=0}^{k-1} P_i\right)\cdot \frac{H_k}{H_0}.$$
- **Boundary-only log-action coupling (`ballistic_log_action_boundary_only`, `ballistic_interior_perturbation_invariant`):** In surprise/action coordinates $-\ln w$:
  $$\sum_{i=0}^{k-1} (-\ln Q_i) = \sum_{i=0}^{k-1} (-\ln P_i) + \big(\ln H_0 - \ln H_k\big).$$
  Replacing the interior potentials $H_1, \dots, H_{k-1}$ with *any* positive values $H'_1, \dots, H'_{k-1}$ leaving $H'_0 = H_0$ and $H'_k = H_k$ leaves both the chord probability product and total log-action identically unchanged.
- **Speculative mismatch bounds:**
  - *Additive log error (`ballistic_log_mismatch_bound`, `ballistic_log_mismatch_interior_bound`):* If $|\ln \hat{P}_i - \ln P_i| \le \delta_i$ along the chord and entry/exit errors satisfy $|\ln \hat{H}_0 - \ln H_0| \le \eta_0$, $|\ln \hat{H}_k - \ln H_k| \le \eta_k$, the total chord log-action error is bounded by $\sum_{i=0}^{k-1} \delta_i + \eta_0 + \eta_k$ (and purely by $\sum_{i=0}^{k-1} \delta_i$ when endpoints match, regardless of interior potential discrepancies).
  - *Relative ratio error (`ballistic_relative_mismatch_bound`):* If $0 \le \varepsilon_i < 1$ and $1 - \varepsilon_i \le \hat{P}_i / P_i \le 1 + \varepsilon_i$ on a matched-boundary chord, then the chord log-action error is bounded by $\sum_{i=0}^{k-1} (-\ln(1 - \varepsilon_i)) \le \sum_{i=0}^{k-1} \frac{\varepsilon_i}{1 - \varepsilon_i}$.

### Architectural correspondence

In a ballistic-stride (macro-step) executor over predictable interior spans, the interior boundary potentials $H_1, \dots, H_{k-1}$ do not leak into the rest of the trajectory once entry $H_0$ and exit $H_k$ agree. A speculative jump across a familiar span therefore accumulates action error solely from base-transition mismatch $\delta_i$ (or relative ratio mismatch $\varepsilon_i$) plus endpoint coupling—providing an exact error budget for deciding when to accept a multi-byte chord vs. drop back to single-step refinement.

---

## 2. Optimal Adaptive-Bandwidth Resolution Dilation

### Proved results

Let $S$ be a finite nonempty trajectory of steps with positive local Fisher curvature / specific heat $I_t > 0$ and positive compute/resolution allocation $r_t > 0$ under fixed total budget $\sum_{t \in S} r_t = B > 0$. Define the total discretization cost:

$$J(r) = \sum_{t \in S} \frac{I_t}{r_t}.$$

- **Universal lower bound (`adaptive_resolution_lower_bound`):** By Cauchy–Schwarz,
  $$\frac{1}{B}\left(\sum_{t \in S} \sqrt{I_t}\right)^2 \le \sum_{t \in S} \frac{I_t}{r_t}.$$
- **Exact attainment (`sqrtAllocation_pos_and_budget`, `sqrt_susceptibility_attains_bound`):** The square-root susceptibility dilation law
  $$r_t^* = B\,\frac{\sqrt{I_t}}{\sum_{s \in S} \sqrt{I_s}}$$
  is strictly positive, exhausts the budget $B$, and attains equality $J(r^*) = \frac{1}{B}(\sum_{t \in S} \sqrt{I_t})^2$.
- **Exact deficit and strict superiority over uniform lockstep (`lockstep_minus_adaptive_eq`, `adaptive_strictly_beats_lockstep`):** Comparing $r^*$ against uniform lockstep $r_{\text{unif}} = B / |S|$ gives the exact Lagrange identity:
  $$J(r_{\text{unif}}) - J(r^*) = \frac{1}{2B}\sum_{a \in S}\sum_{b \in S}\left(\sqrt{I_a} - \sqrt{I_b}\right)^2.$$
  Consequently, whenever there exist two sites $a, b \in S$ with $I_a \neq I_b$, $J(r^*) < J(r_{\text{unif}})$ strictly.
- **Impedance-invariant dilation (`dilation_preserves_impedance_everywhere`):** Joining directly to `ZetaConstitutiveBounds.scale_medium_keeps_impedance_dilates_speed` and `powerTrans_eq_one_iff`, rescaling each site's constitutive medium by its resolution factor $r_t > 0$ via $(\varepsilon_t, \mu_t) \mapsto (r_t \varepsilon_t, r_t \mu_t)$ dilates local speed to $c_t / r_t$ while preserving characteristic wave impedance $Z_t = \sqrt{\mu_t / \varepsilon_t}$. If all sites share a common base impedance $Z_0 > 0$, every regime switch between dilated sites transfers 100% power with zero reflection ($T_{\text{pow}} = 1$).

### Architectural correspondence

In Athena, empirical observations of a large local susceptibility dynamic range (reported as $15.4\times$ across contexts) imply non-constant $I_t$, placing the system strictly inside the heterogeneity regime of `adaptive_strictly_beats_lockstep`. Allocating step resolution proportional to $\sqrt{I_t}$—spending coarse ballistic strides in laminar low-curvature regions and fine resolution at high-curvature decision boundaries—strictly beats uniform byte-by-byte lockstep at fixed compute budget $B$. Matching constitutive impedance across regime transitions corresponds to switching clock rates without introducing spurious boundary mismatch reflections.

---

## 3. Laminar-Recoil Pooling-Loss Inequality

### Proved results

Let $p, q$ be strictly positive probability distributions on a finite outcome type $X$ ($\sum_x p(x) = \sum_x q(x) = 1$), and let $m = \alpha p + (1 - \alpha) q$ be the pooled unsplit-hub distribution for weight $\alpha \in (0, 1)$.

- **Surprise excess equals `ReturnScales.hidden` (`pooledDist_pos_and_sum_one`, `crossEntropy_sub_shannonH_eq_hidden`):**
  $$H(p, m) - H(p) = D_{\mathrm{KL}}(p \,\|\, m) = \mathrm{hidden}(p, m, 1).$$
- **Strict laminar recoil when $p \neq q$ (`laminar_recoil_pos_of_ne`):** Via `ReturnScales.hidden_nonneg` and `ReturnScales.preserved_iff`, whenever $p \neq q$,
  $$D_{\mathrm{KL}}(p \,\|\, m) > 0 \quad \text{and} \quad D_{\mathrm{KL}}(q \,\|\, m) > 0.$$
  Thus pooling a sharp/laminar context $p$ against a distinct context $q$ strictly increases expected surprise on *both* contexts.
- **Hub fission recovers exact Jensen–Shannon divergence (`hub_fission_recovers_jsd`):** The weighted total pooling penalty equals the exact binary JSD (agreeing identically with `GenerativeFlock.flockJSD ![α, 1 - α] ![p, q]`):
  $$\big(\alpha H(p, m) + (1 - \alpha) H(q, m)\big) - \big(\alpha H(p) + (1 - \alpha) H(q)\big) = \alpha D_{\mathrm{KL}}(p \,\|\, m) + (1 - \alpha) D_{\mathrm{KL}}(q \,\|\, m) > 0.$$
- **Universal highway incurs zero recoil (`universal_highway_zero_recoil`):** When $p = q$, $m = p$, $D_{\mathrm{KL}}(p \| m) = 0$, the total JSD penalty vanishes, and $H(p, m) = H(p)$.

### Architectural correspondence

Splitting a leaky shared hub ($p \neq q$) into specialized laminar branches eliminates strictly positive cross-entropy recoil on $p$ without sacrificing any accuracy on $q$—recovering the exact JSD gap $\alpha D_{\mathrm{KL}}(p\|m) + (1-\alpha) D_{\mathrm{KL}}(q\|m)$. Conversely, universal highways ($p = q$) incur zero pooling penalty and should remain fused rather than duplicated. This gives a principled information-theoretic trigger for *Solve* (fission) vs. *Coagula* (fusion) in context trees and hub routing tables.

---

## 4. Stokes-Conserving "Solve et Coagula" Local Cascade Termination

### Proved results

On a finite directed complex $(V, E)$ with edge endpoints `src, dst : E → V`, define the incidence matrix `incidenceMatrix` (matching `ZetaConstitutiveBounds.triIncidence` identically on the directed 3-cycle, `incidenceMatrix_tri_eq_triIncidence`) and discrete vertex divergence `vertexDiv = (incidenceMatrix src dst)ᵀ *ᵥ J` (`vertexDiv_eq_transpose_mulVec`).

- **Discrete Stokes / Gauss conservation (`sum_vertexDiv_eq_zero`, `local_redistribution_conserves_charge`):** For every edge current $J$, $\sum_{v \in V} \operatorname{div}(J)(v) = 0$. Whenever an additive redistribution $\Delta J$ is supported only on edges with both endpoints inside a vertex neighborhood $W \subseteq V$:
  1. every vertex $v \notin W$ has $\operatorname{div}(J + \Delta J)(v) = \operatorname{div}(J)(v)$ pointwise,
  2. local net charge $\sum_{v \in W} \operatorname{div}(J + \Delta J)(v) = \sum_{v \in W} \operatorname{div}(J)(v)$ is conserved, and
  3. global divergence $\sum_{v \in V} \operatorname{div}(J + \Delta J)(v) = \sum_{v \in V} \operatorname{div}(J)(v)$ is conserved.
- **Finite-time cascade termination with Stokes invariance (`CascadeSystem`, `local_step_conserves_neighborhood_charge`, `cascade_potential_drop`, `cascade_length_le_div`, `cascade_conserves_total_divergence`, `cascade_no_infinite_chain`):** For any transition system with nonnegative Lyapunov potential $\Phi(s) \ge 0$ where each triggered local *Solve* or *Coagula* step satisfies $\Phi(s') + \delta \le \Phi(s)$ ($\delta > 0$) and updates edge current by a locally supported $\Delta J$:
  - every step conserves local neighborhood charge, pointwise exterior divergence, and global Stokes divergence;
  - every valid cascade starting at $s_0$ terminates in at most $\lfloor \Phi(s_0) / \delta \rfloor$ steps;
  - no infinite chain of triggered local steps exists.
- **Non-vacuity (`triangle_cascade_witness`):** A concrete 3-vertex, 3-edge system shifting unit current along edge $0 \to 1$ drops $\Phi$ from $1$ to $0$ ($\delta = 1$), leaves vertex $2$ untouched, and preserves global divergence $0$.

### Architectural correspondence

Triggering local *Solve* (hub fission when JSD pooling recoil $\ge \delta$) and *Coagula* (fusion/dissolution when net surplus $\ge \delta$) updates directly on affected graph neighborhoods guarantees two properties simultaneously: restructuring cascades cannot loop forever (bounded by $\lfloor \Phi(s_0) / \delta \rfloor$ steps, where $\Phi$ tracks total unrecovered JSD plus excess capacity cost), and every local rewiring preserves boundary charge conservation across the rest of the network.
