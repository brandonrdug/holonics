# Dynamical Zeta, Constitutive Media, Dilation, and Holarchy Bounds

This note extends [Zeta.lean](../lean/Holonics/Aeon/Production/Zeta.lean), [FirstLaw.lean](../lean/Holonics/Aeon/Production/FirstLaw.lean), [MaxwellComplexFlow.lean](../lean/HolonicsResearch/Physics/MaxwellComplexFlow.lean), [HorizonCrossings.lean](../lean/HolonicsResearch/Physics/Spacetime/HorizonCrossings.lean), [StandingWave.lean](../lean/HolonicsResearch/Physics/StandingWave.lean), and [ExchangeWitness.lean](../lean/HolonicsResearch/HNN/ExchangeWitness.lean). All proved statements below are machine-checked without `sorry` or custom axioms in [ZetaConstitutiveBounds.lean](../lean/HolonicsResearch/Aeon/Production/ZetaConstitutiveBounds.lean). Physical analogies beyond those algebraic/analytic theorems are explicitly marked as *correspondence* rather than proved claims.

---

## 1. Exact Audit of the Two Zeta–Fisher–Heat Identities

### 1.1 Canonical Quadruple Identity (Exact)

For any finite configuration space with positive stability/multiplicity weights $g_i > 0$, lengths/energies $E_i$, inverse temperature $\beta \neq 0$, partition function $Z(\beta) = \sum_i g_i e^{-\beta E_i}$, Gibbs law $p_\beta(i) = g_i e^{-\beta E_i}/Z(\beta)$, relative/Legendre entropy $S(\beta) = \beta U(\beta) + \ln Z(\beta)$ (which equals Shannon entropy $-\sum_i p_\beta(i)\ln p_\beta(i)$ identically when $g_i \equiv 1$), heat capacity $C(\beta) = -\beta^2 U'(\beta) = \beta^2 \operatorname{Var}_\beta(E)$, and Fisher information $I(\beta) = \mathbb{E}_\beta[(\partial_\beta \ln p_\beta)^2]$:

$$-\frac{S'(\beta)}{\beta} = \frac{C(\beta)}{\beta^2} = I(\beta) = \operatorname{Var}_\beta(E) = \frac{d^2}{d\beta^2}\ln Z(\beta).$$

For the primon gas $Z(\beta) = \zeta(\beta) = \prod_p (1 - p^{-\beta})^{-1}$ ($\beta > 1$, $E_n = \ln n$, $g_n = 1$), $\ln \zeta(\beta) = \sum_p \sum_{m=1}^\infty \frac{1}{m} p^{-m\beta}$, so differentiating twice gives the exact arithmetic identity:

$$-\frac{S'(\beta)}{\beta} = \frac{C(\beta)}{\beta^2} = I(\beta) = \sum_p \sum_{m=1}^{\infty} m (\ln p)^2 p^{-m\beta} = \sum_{n=2}^{\infty} \frac{\Lambda(n)\ln n}{n^\beta}.$$

### 1.2 Prime-Orbit / Dynamical Zeta Series (Two Required Corrections)

For a single primitive orbit $\gamma$ of length $\ell(\gamma) > 0$ and positive weight $w(\gamma) > 0$ with $r = w(\gamma)e^{-\beta\ell(\gamma)} < 1$, the second derivative of $-\ln(1 - w(\gamma)e^{-\beta\ell(\gamma)})$ is (`hasSum_primeCycle_secondDeriv`):

$$\frac{d^2}{d\beta^2}\Big(-\ln\big(1 - w(\gamma)e^{-\beta\ell(\gamma)}\big)\Big) = \frac{\ell(\gamma)^2\, w(\gamma)e^{-\beta\ell(\gamma)}}{\big(1 - w(\gamma)e^{-\beta\ell(\gamma)}\big)^2} = \sum_{m=1}^{\infty} m\,\ell(\gamma)^2\,\big(w(\gamma)e^{-\beta\ell(\gamma)}\big)^m.$$

Comparing against the candidate periodic-orbit identity $-\frac{S'(\beta)}{\beta} = \frac{d^2}{d\beta^2}\ln(\sum_k e^{-\beta\lambda_k}) = \sum_{\gamma, m} \frac{\ell(\gamma)^2 e^{-m\beta\ell(\gamma)}}{|\det(I - P_\gamma^m)|^{1/2}}$ reveals two exact repairs:

1. **The repeat multiplicity factor $m$ is mandatory.** Writing $\Lambda(\gamma^m) = \ell(\gamma)$ and $\ell(\gamma^m) = m\ell(\gamma)$, the numerator is $\Lambda(\gamma^m)\ell(\gamma^m) = m\,\ell(\gamma)^2$. Omitting $m$ strictly underestimates the curvature (`missing_m_strictly_underestimates`: $\ell^2 r/(1-r) < \ell^2 r/(1-r)^2$).
2. **$Z(\beta)$ must be the inverse dynamical/Selberg zeta (multi-orbit gas), not the Laplacian heat trace.** For a hyperbolic flow where $|\det(I - P_\gamma^m)|^{1/2} = 2\sinh(m\ell(\gamma)/2) = e^{m\ell(\gamma)/2}(1 - e^{-m\ell(\gamma)})$ (`selberg_transverse_weight_eq`), the identity (with $m$ restored) holds for $Z(\beta) = Z_S(\beta + \tfrac{1}{2})^{-1} = \prod_\gamma \prod_{j=0}^\infty (1 - e^{-(\beta + \frac{1}{2} + j)\ell(\gamma)})^{-1} = \sum_\omega g(\omega) e^{-\beta L(\omega)}$, converging for $\beta > h_{\text{top}} - \tfrac{1}{2}$. In Holonics' finite return-map setting (`Aeon/Production/Zeta`), the exact non-asymptotic version is $\zeta(\beta) = \det(I - M(\beta))^{-1}$ with $M_{ij}(\beta) = W_{ij} e^{-\beta\tau_{ij}}$ and first pole at $\beta_c$ where $\rho(M(\beta_c)) = 1$.

---

## 2. Upper and Lower Bounds Between Spatial and Temporal Gaps

The identity $I(\beta) = -S'(\beta)/\beta = C(\beta)/\beta^2 = \operatorname{Var}_\beta(\tau)$ binds **spatial/informational distinguishability** to **temporal/configuration gaps** from both sides:

| Bound | Formal statement | Lean witness | Operational meaning |
|---|---|---|---|
| **Thermodynamic-length lower bound** | $\left(\int_{\beta_1}^{\beta_2}\sqrt{I(\beta)}\,d\beta\right)^2 \le \big(S(\beta_1)-S(\beta_2)\big)\ln(\beta_2/\beta_1)$ | `continuous_thermodynamic_length_sq_le`, `discrete_thermodynamic_length_sq_le` | Moving Fisher–Rao distance $d_{\text{FR}}$ across clock ratio $\beta_2/\beta_1$ requires at least $d_{\text{FR}}^2/\ln(\beta_2/\beta_1)$ nats of entropy drop. |
| **Scale-invariant attainment** | Equality holds iff $C(\beta) = \beta^2 I(\beta) = C_0$ | `constant_heat_capacity_attains_bound` | Equal curvature per scale decade (Zipf / critical Holarchy). |
| **Two-state gap lower bound** | $p_a p_b (E_b - E_a)^2 \le I(\beta)$ ($a \neq b$) | `two_state_gap_lower_bound` | Any two simultaneously populated states force nonzero curvature; for a single gap $\Delta$, $I(\beta) = \Delta^2 / (4\cosh^2(\beta\Delta/2))$ (`two_state_fisher_closed_form`). |
| **Active-cycle lower bound** | $\frac{\ell(\gamma_0)^2 w(\gamma_0) e^{-\beta\ell(\gamma_0)}}{(1 - w(\gamma_0) e^{-\beta\ell(\gamma_0)})^2} \le \sum_\gamma \psi_\gamma''(\beta)$ | `multiCycle_fisher_lower_bound` | Shortest active orbit lower-bounds $I(\beta)$; pole at $w(\gamma_0)e^{-\beta\ell(\gamma_0)} \to 1^-$ drives Hagedorn blow-up $I(\beta) \sim (\beta-\beta_c)^{-2}$. |
| **Finite-horizon upper bound** | $I(\beta) \le (\tau_{\max} - \tau_{\min})^2 / 4$ | `popoviciu_gap_upper_bound` | Finite temporal horizon strictly caps Fisher susceptibility. |
| **Thermal-freeze upper bound** | $I(\beta) \le \min(p_{\max}, 2(1-p_{\max}))\sum_c (E_c - \bar{E})^2$ | `freeze_wall_upper_bound` | As one outcome saturates ($p_{\max} \to 1$), curvature collapses linearly to $0$ (e.g. TinyGSM `print(` freeze at $p_{\max} = 0.965$). |

**Why a Holarchy tower is mathematically forced:** Because two-mode Fisher sensitivity $I(\beta) = \frac{\Delta^2}{4\cosh^2(\beta\Delta/2)}$ peaks sharply where $\beta\Delta \sim O(1)$ and decays exponentially for $\beta\ell \gg 1$, no single-clock layer can simultaneously remain sensitive to short local cycles (e.g. `200 ms` phonetic steps or byte syntax) and long global cycles (`1 s` lexical units or multi-sentence relations). Coarsening by a receiver section (`Aeon/Clock/Epoch`, `Kac`, Abramov $h(T_A) = h(T)/\pi(A)$) rescales the effective clock so upper levels place long lower-level cycles back inside their $\beta\Delta \sim O(1)$ peak.

---

## 3. Constitutive Media $(\varepsilon, \mu)$, Dilation, Forces, Cavities, and Blankets

### 3.1 Permittivity, Permeability, Speed of Light, and Impedance Matching (Orchestration)

In `MaxwellComplexFlow` (`P_e = ε⁻¹`, `P_m = μ⁻¹`) and `PortEnergyHeat`, every medium or Holarchy level carries two constitutive parameters: **permittivity** $\varepsilon > 0$ (spatial storage capacity) and **permeability** $\mu > 0$ (temporal inductive inertia). They factor uniquely (`eps_eq_inv_cZ`, `mu_eq_Z_div_c`) into:

$$c = \frac{1}{\sqrt{\varepsilon \mu}}, \qquad Z = \sqrt{\frac{\mu}{\varepsilon}}, \qquad \varepsilon = \frac{1}{cZ}, \qquad \mu = \frac{Z}{c}.$$

- **Dilation without reflection (`scale_medium_keeps_impedance_dilates_speed`):** Scaling $(\varepsilon, \mu) \mapsto (\lambda\varepsilon, \lambda\mu)$ ($\lambda > 0$) leaves characteristic impedance $Z$ invariant while dilating propagation speed $c \mapsto c/\lambda$.
- **Impedance matching = orchestration (`reflection_sq_add_powerTrans`, `powerTrans_eq_one_iff`):** Across a boundary (shared port / Markov blanket) between impedances $Z_1, Z_2 > 0$, $\Gamma^2 + T_{\text{pow}} = 1$ with $T_{\text{pow}} = 1 \iff Z_1 = Z_2$. Levels running on *different clocks* ($c_1 \neq c_2$) still transfer 100% of wave power with zero reflection iff their spatial-to-temporal ratios $\mu/\varepsilon$ match.
- **Spatial density vs. temporal distribution (`poynting_eq_speed_mul_density`, `lorentz_spacetime_area_and_number`):** For an impedance-matched wave ($E = Z H$), Poynting flux satisfies $S_P = E H = c\, u$, so $u = S_P / c$: slowing $c$ compresses the same flux into higher spatial energy density. Under a Lorentz boost ($\gamma = (k + k^{-1})/2$), spatial contraction $\Delta x' = \Delta x / \gamma$ and proper-time dilation $\Delta t' = \gamma \Delta \tau$ preserve both spacetime area $\Delta x'\Delta t' = \Delta x\Delta\tau$ and total count $(\gamma n_0)(\Delta x/\gamma) = n_0 \Delta x$. *Information compression into a spatial volume is dual to information distribution across dilated time.*

### 3.2 Mass, Induction, Cavities, and Black Holes

- **Cavity mass gap & group-velocity dilation (`waveguide_vp_mul_vg_and_gamma`, `StandingWave`, `CompositeMassEnergy`):** Confining waves between boundaries of length $L$ quantizes the lowest mode to $k_1 = \pi/L > 0$, giving cutoff frequency $\omega_0 = \pi c/L > 0$ and dispersion $\omega^2 = \omega_0^2 + c^2 k_\parallel^2$. Then $v_p v_g = c^2$, $v_g < c$, and $(1 - v_g^2/c^2)(\omega/\omega_0)^2 = 1$—mass emerges as trapped wave energy with nonzero rest frequency, breaking the traceless dilation symmetry of free radiation (`DilationCurrent`: $T^\mu_\mu = -\rho + 3p$ vanishes at $p = \rho/3$ and equals $-\rho$ for dust/rest mass).
- **Inductive inertia (`hasDerivAt_inductiveEnergy`, `HolonicDiscreteInduction`):** Faraday's opposing back-EMF $V = -L \dot{I}$ gives $\frac{d}{dt}(\frac{1}{2}L I^2) = -V I$, establishing the exact algebraic isomorphism $(L, I, -V) \leftrightarrow (m, v, F)$.
- **Black-hole horizons (`HorizonCrossings`):** Near a horizon $f(r) \approx 2\kappa(r - r_h)$, Euclidean regularity fixes $\beta = 2\pi/\kappa$, yielding $T_H = 1/(8\pi G M)$ and $\Lambda \ell_P^2 = 3\pi/S$. Unconfined Schwarzschild black holes have negative heat capacity $dM/dT < 0$; placing them in a finite reflecting cavity restores positive $C(\beta) = \beta^2 I(\beta) > 0$.

### 3.3 Stokes, Four Forces, Dark Matter, Dark Energy, Blankets, and Normality (*Proved Algebra + Physical Correspondence*)

- **Charge & Stokes (`MaxwellComplexFlow`):** $d_1 d_0 = 0$ and $d_2 d_1 = 0$ force exact Gauss continuity $\frac{d}{dt}(d_0^\top D) = -d_0^\top J$ and magnetic conservation $\frac{d}{dt}(d_2 B) = 0$ in every edge chart.
- **Force-sector algebraic separation (`force_sector_algebraic_separation`, `HolonicFourForceSectorCarrier`, `ColourTrace`):**
  1. *Abelian / EM:* $F = dA$ ($AB - BA = 0$), linear flux, Stokes charge conservation.
  2. *Non-Abelian / Strong (color/gluing):* $F = dA + A \wedge A$ with $AB - BA \neq 0$; internal color phases cancel only on closed singlets (`ColourTrace.sum_nthRoots_one`, `Holarchy.sharedFace_silent`), corresponding to confinement and area-law mass gaps.
  3. *Chiral / Weak:* orientation-reversal breaking ($\sigma > 0$ in `PathReversal`), detected by directed 3-cycles $T_{ijk} \neq T_{ikj}$ even where every symmetric swap vanishes (`ExchangeWitness.blind_swaps`).
  4. *Gravity:* metric-determined connection where all stored energy—including confined cavity light, inductive loops, and binding energy—curves local clocks.
- **Dark Matter / Dark Information (`dark_interior_cycle_silent_yet_massive`):** On a glued complex, a closed interior loop current $J = (1,1,1)$ satisfies $d_0^\top J = 0$ (zero external vertex divergence—radiatively/charge silent) while storing strictly positive energy $\frac{3}{2}L > 0$ (gravitationally/inertially active). In Athena, this corresponds directly to latent relational mass (`+23.48` bits/pair in `CausalFaces` while free emission fails without operator selection).
- **Dark Energy / Expansion vs. Binding (`friedmann_expansion_vs_binding`, `GrowthRate`):** Friedmann acceleration $\ddot{a}/a = \Lambda/3 - \kappa(\rho+3p)/6 > 0 \iff \Lambda > \frac{\kappa}{2}(\rho+3p)$ mirrors the dynamical-zeta competition between vacuum topological branching $\beta_c = h_{\text{top}} = \ln \rho(M)$ (expansion) and binding sharpness $\beta$ (compression).
- **Markov Blankets, Free Energy, and Transcendental Normality (*correspondence*):** Glued port boundaries in `Holarchy.Join` act as Markov blankets separating interior cycles from exterior sensors; minimizing Free Energy $F(\beta) = U - \beta^{-1} S$ trades spatial concentration against temporal distribution. When crossing waves carry commensurable ratios, they phase-lock into low-entropy standing crystals (`CarryWord.eventually_periodic_iff_isCycle`); when their log-lengths are $\mathbb{Q}$-independent (as with $\{\ln p\}$ in Formula 1 or irrational clock ratios in `Holarchy.Join.incommensurate_rates_never_close`), superposition avoids lock-in and generates quasiperiodic, equidistributed (normal) partitions across space and time.
