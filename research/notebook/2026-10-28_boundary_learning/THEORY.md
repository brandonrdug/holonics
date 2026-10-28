# Exact structure behind the boundary-learning experiment

These statements establish the model and its consumers analytically. They are not a claim of
Lean verification. The numerical experiments exercise them with noisy measurements and finite
precision. All transposes and effort norms are in the declared receiving coordinates.

## 1. Identical settled faces can hide different clocks

For `L_ε=[[2,−ε],[−ε,ε²]]`, `ε>0`, the quadratic form is
`y²+(y−εz)²`, hence positive definite. Its boundary Schur form is `1`.

Its continuous transfer is

```text
G_ε(s) = (s+ε²)/(s²+(2+ε²)s+ε²).
```

The two positive decay rates are

```text
λ_± = (2+ε² ± √(4+ε⁴))/2,
λ_− ∼ ε²/2 as ε→0.
```

No pole cancels: substituting `s=−ε²` into the denominator gives `−ε²≠0`.
Thus the boundary has two dynamical modes even though its static gain is always one.
A one-state realization cannot reproduce this transfer exactly.

## 2. The boundary sequence determines a minimal modal realization

A reciprocal passive medium, sampled with a held input at interval `dt`, has collocated impulse
response

```text
g_k = Σ_(j=1)^r a_j p_j^k,       a_j>0,       0<p_j<1,
```

after identical poles are grouped and unexcited/unreceived modes are removed. This follows by
diagonalizing `C^−1/2 L C^−1/2`: `p_j=exp(−dt λ_j)` and the held-input integration contributes
`(1−p_j)/λ_j` to each positive modal weight.

For distinct poles, the Hankel matrix satisfies

```text
H₀(i,j)=g_(i+j)=V diag(a) Vᵀ,
H₁(i,j)=g_(i+j+1)=V diag(a) diag(p) Vᵀ,
V(i,j)=p_j^i.
```

If each Hankel side has at least `r` rows, the Vandermonde matrix has full column rank, so
`rank H₀=r`. If `H₀=UΣUᵀ` on its nonzero range, define

```text
Â=Σ^−1/2 UᵀH₁UΣ^−1/2,
b̂=Σ^1/2 Uᵀe₀,       ĉ=b̂ᵀ.
```

The factor `UΣ^1/2` differs from `V diag(√a)` by an orthogonal change of state coordinates.
Therefore `Â` is similar to `diag(p)`, and `ĉ Â^k b̂=g_k`. This realizes the boundary's
future with `r` retained coordinates and no replay of its training observations. The exact
Hankel rank is also a lower bound on the state dimension of any linear realization.

With noise there is no automatic exact rank statement. The observer chooses a finite resolved
rank from independent boundary measurements. The measured failure frontier includes the
conditioning of this identification method and its model-order rule; it is not a universal
physical information bound.

## 3. The learned response can be consumed by an actual action

At endpoint `N`, if actuation is permitted only at `k=0,…,m−1`,

```text
y_N = Σ_(k=0)^(m−1) g_(N−1−k) u_k = hᵀu.
```

For `h≠0`, minimizing the integrated effort `dt‖u‖²` subject to `hᵀu=y_*` gives

```text
u_* = y_* h/‖h‖²,
E_min = dt·y_*²/‖h‖².
```

Proof: split `u` into its component parallel to `h` and its orthogonal component. The constraint
fixes the parallel component, and the orthogonal component only increases effort.
At effort `E₀`, the greatest positive endpoint is `√(E₀/dt)‖h‖`, attained along `h`.
This is the one-face form of the controllability-Gramian minimum-energy relation.

If the model uses `ĥ`, and an uncapped target is requested, the actual output is

```text
y_actual/y_* = hᵀĥ/‖ĥ‖²,
|y_actual/y_*−1| ≤ ‖h−ĥ‖/‖ĥ‖.
```

At fixed effort, the achieved fraction of the environment's optimum is
`hᵀĥ/(‖h‖‖ĥ‖)`. This is why a retained dynamical relation must be judged at a consumer: it
sets both whether a target is attainable and the action that reaches it. Merely returning the
correct settled gain does not determine either.

## 4. The same determinant calculus chooses an informative probe

Write a mode packet's predicted observation for an input `u` as `f_θ(u)`. With Gaussian additive
sensor noise covariance `R`, its local parameter-information matrix is

```text
I_θ(u) = J_θ(u)ᵀ R⁻¹ J_θ(u),       J_θ(u)=∂f_θ(u)/∂θ.
```

For nonsingular information, the local uncertainty ellipsoid volume is proportional to
`det(I_θ)^−1/2`, and

```text
d[−½ log det I_θ] = −½ tr(I_θ⁻¹ dI_θ).
```

This is the same logarithmic-volume variation as the boundary free-energy term, now with the
parameter-information metric specified. A common sensor-noise factor and an invertible local
parameter rechart add the same log-determinant offset for every candidate at a fixed prior, so
they do not change the candidate ranking. The experiment fixes effort, duration and sensor, then
chooses the temporal probe maximizing this quantity at its *learned* prior.

The selected design is locally optimal only within the finite probe vocabulary. Its computed
information gain is a prediction from the prior, not a measured posterior entropy. The test then
changes the environment and compares actual prediction from the newly acquired data across
independent noise trials. The observed advantage is therefore a consequence returned by the
medium, beyond the determinant score that selected the probe.

## 5. What the result licenses

The experiment supports three operational claims in its stated linear regime:

1. A received scalar's future can require a learned multi-mode state even at identical DC gain.
2. That state can support new finite-effort consequences after actuation ends.
3. Retaining it enables a further action: choosing a temporally shaped observation that acquires
   more useful information at the same effort, including after constitutive change.

It does not equate input effort with physical joules without a corresponding actuator law, or
identify its linear model with a complete HNN. It supplies a running substrate for testing those
extensions and for studying where finite grain, noise, horizon and hidden modes change access.
