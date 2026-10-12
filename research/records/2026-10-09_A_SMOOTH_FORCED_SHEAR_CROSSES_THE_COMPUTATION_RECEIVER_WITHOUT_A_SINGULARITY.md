# A smooth forced shear crosses the computation receiver without a singularity

**Original date.** October 9, 2026. **Refs.** #32, #62, #146.
**Recovery, October 12.** The selected analytic comparison, smooth-shear obstruction and fixed-drift
source-budget argument remain source-reviewed, not new kernel acceptance of the noncompact PDE.
The [unabridged authored record](https://github.com/brandonrdug/holonics/blob/53bbaab35c4bb5eb9344d5a479692fb038e62338/research/records/2026-10-09_A_SMOOTH_FORCED_SHEAR_CROSSES_THE_COMPUTATION_RECEIVER_WITHOUT_A_SINGULARITY.md)
retains the full pressure/boundary, moving-source, changed-drift and validation derivations.
The already-accepted periodic scalar owner is referenced below rather than rederived.
No external manuscript payload or private conversation data is imported.

## The recovered comparison class and the obligation

[source-inspected] The preserved primary manuscript
[Velocity-Field Detection](https://github.com/brandonrdug/holonics/blob/4cb2b615b0c6454bdd06884efc9a7bc7cd19f696/research/records/receipts/2026-10-07-transport-induction/public/sources/preprints/Velocity-Field-Detection-of-Computation-in-Forced-Navier-Stokes-Flows-September-27-2026/build/main.tex)
at lines 69–96 defines the plane event as

```text
exists t >= 0, M(t) = integral_{X2>0, z in T} u3(t,X,z) > 1/2.
```

The torus coordinate has period one and normalized measure. Its plane comparison class on
each finite interval `[0,T]` requires `u in C H2 intersection C1 L2`, `p in C H1`, continuous
classical derivatives and bounded `u, grad u`. At lines 108–129 the admitted force is smooth,
all mixed derivatives are bounded globally, and horizontal support is compact on each finite
interval. Neither a mean-zero nor a solenoidal force is required. Uniform total kinetic energy
over infinite time is not a hypothesis. Lines 131–134 explicitly disclaim stability under
force perturbations. Source pin: public `openai/math` commit
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`, recovered family item 376.

The engineered plane detector has the stricter vertical source profile in
[bounded.tex](https://github.com/brandonrdug/holonics/blob/4cb2b615b0c6454bdd06884efc9a7bc7cd19f696/research/records/receipts/2026-10-07-transport-induction/public/sources/preprints/Velocity-Field-Detection-of-Computation-in-Forced-Navier-Stokes-Flows-September-27-2026/build/bounded.tex),
lines 277–293: `g >= 0`, temporal support in `[0,1]`, and spatial integral `theta'(t)`.
Its cutoff/diffusion margins are internal to the exact construction. The first shear example
below establishes the broad-class obstruction. The subsequent backward-test argument also
perturbs the actual engineered plane solution while fixing its horizontal field. Neither
invalidates the exact-force halting equivalence or a theorem restricted to the prescribed
finite-time vertical source profile.

[agent-inferred] The genuine missing robustness obligation is a uniform bound on the actual
receiver return caused by an admitted force perturbation. A small spatial norm alone cannot
supply it. This choice avoids the recorded failures of transferring an unclosed term to a
new consumer, treating a boundary receipt as regularity, and enlarging a stopped native run.
The analytical field below establishes that obstruction rather than merely naming a missing
estimate.

## An exact globally smooth solution in the admitted class

[proved-derived; analytic] Fix `nu > 0` and `epsilon > 0`. Choose
`h in C_c^infinity(R2)`, `h >= 0`, even under `X2 -> -X2`, with integral one. Let

```text
u(t,X,z) = (0,0,w(t,X)),       p = 0,
f(t,X,z) = epsilon h(X) e3,
w(t) = epsilon integral_0^t exp(nu(t-s) Delta_R2) h ds,
u(0) = 0.
```

The force is divergence-free because it is independent of `z`; it has one fixed compact
horizontal support, and every fixed mixed derivative is bounded globally. Its `L1_X` norm
is exactly `epsilon`. Each other fixed spatial norm or finite collection of derivative norms
scales linearly with `epsilon`, so it can be made arbitrarily small by scaling the source.
Its time-integrated `L1_X` budget is `epsilon t`, unbounded as the passage grows.
This real field is also the `b=0` restriction of the complex-bilinear fluid law. It supplies
no estimate for an independently nonzero imaginary field or for a complex-time ray.

Incompressibility holds because `partial_z w = 0`. Actual nonlinear advection is
`(u dot grad)u = w partial_z u = 0`; no nonlinear remainder was discarded. The heat
variation-of-constants formula gives `w_t = nu Delta_R2 w + epsilon h`, hence the actual
Navier–Stokes momentum equation holds with pressure zero and zero initial data.

On every finite interval, the heat semigroup preserves smooth spatial derivatives, positivity
and reflection symmetry. For every integer `k >= 0`,
`norm(w(t))_{Hk} <= epsilon t norm(h)_{Hk}` and
`norm(w_t(t))_{Hk} <= epsilon norm(h)_{Hk}` since `w_t = epsilon exp(nu t Delta)h`.
These bounds give `C H2 intersection C1 L2`, smoothness including one-sided derivatives at
zero, and bounded velocity and gradient on each finite cylinder. Pressure zero belongs to
the declared pressure class. The semigroup's mass conservation and Tonelli give

```text
integral_R2 w(t,X) dX = epsilon t,
M(t) = integral_{X2>0} w(t,X) dX = epsilon t/2.
```

Thus the receiver equals `1/2` at `t=1/epsilon`, and the strict event holds exactly when
`t>1/epsilon`. For every positive amplitude tolerance choose `epsilon=tolerance/2`;
at `t=2/epsilon` the receiver is one. This refutes an all-time absence-of-event claim
based solely on a small spatial force norm, including `L_infinity(time;L1_X)`.
It supplies no uniformly bounded infinite-time energy claim. The official Clay owners
have different domains and forcing decay/energy requirements; this example is not an
official breakdown construction.

## The actual computation detector has a source-budget countermeasure

[proved-derived; analytic, independently source-reviewed] The obstruction is excluded by a
condition on the received source, not by interpreting a threshold event as a singularity.
Keep the actual triangular plane construction `u0=(W,rho0)`, viscosity `nu>0`, period-one `z`
coordinate, and its zero initial velocity. The recovered cutoff receipt gives

```text
nonhalting: M0(t)<=delta for every t>=0,
halting: M0(T_h)>=1-delta at its finite arrival T_h,
delta<1/24,   margin m=1/2-delta>11/24.
```

These are the actual receiver bounds from `bounded.tex:501–525`. They are distinct from the
general periodic pointwise maximum principle. Neither a fixed observation horizon containing
every halting computation nor a uniform force-to-horizontal-velocity estimate is supplied.

First fix `W` exactly and perturb only the vertical source by a smooth `k`. On each admitted
finite interval retain the same `C0 intersection L1` derivative-tail and comparison conditions
as in the source construction. Let `r` solve
`r_t+W dot grad r=nu Delta r+k`, `r(0)=0`. Then `(W,rho0+r)`, pressure zero, is the
actual perturbed NS solution. For each observation time `t`, let `psi_{s,t}` be the backward
advection–diffusion receiver with terminal upper-halfspace indicator:

```text
partial_s psi + W(s) dot grad psi + nu Delta psi = 0,
psi_{t,t}=1_{X2>0},                   0<=psi_{s,t}<=1,
Delta M(t)=integral_0^t <k(s),psi_{s,t}> ds.
```

Here `< , >` is the actual `R2` integral pairing, not a chosen pointwise scalar. Construct
the face by the same bounded-coefficient backward scalar evolution from smooth bounded
terminal steps increasing to the indicator. Positivity and the constant upper barrier give
`0<=psi<=1`. For each smooth terminal approximation, pairing the two actual equations and
using divergence-free advection cancels diffusion and transport exactly. The compact-cutoff
limits are justified by the scalar's finite-horizon `L1` derivative tails and the bounded
adjoint derivatives. The limit of the terminal readings is the half-space integral, and
dominated convergence in the time-source pairing is justified by
`integral_0^t norm(k(s))_1 ds<infinity`. This supplies the exact displayed identity rather
than a derivative of an integral assumed by the caller.

For a nonhalting original machine, the least condition at this specified observation receiver
and horizon `H` is exactly

```text
for every 0<=t<=H,
integral_0^t <k(s),psi_{s,t}> ds <= 1/2-M0(t).
```

It is necessary and sufficient for absence of the strict event on that horizon. A norm bound
is only a sufficient, source-facing condition; it is not necessary, since the actual signed
return and the transported upper-halfspace weights can cancel or stay below the section.
Define `k_+=max(k,0)` and `k_-=max(-k,0)`. Then

```text
-integral_0^t norm(k_-(s))_1 ds <= Delta M(t)
                                   <= integral_0^t norm(k_+(s))_1 ds.
```

An upper source budget at most `m` excludes a false positive through `H`. A lower source
budget strictly below `m` preserves the halting event when its actual arrival satisfies
`T_h<=H`. Budgets over `[0,infinity)` below these same bounds preserve the original all-time
halting equivalence without assuming an upper bound on the machine's finite halting time.
In particular either the two directional total budgets at most `11/24`, or the stronger
simple condition `integral_0^infinity norm(k(s))_1 ds<=11/24`, suffices for both outcomes:
the original strict `delta<1/24` makes this strictly below the actual margin.

A concrete source constraint reuses the engineered loading port. Require smooth `k` supported
in `0<=t<=1` and the original unit-area source square `|X-p_*|_infinity<=1/2`, with
`|k(t,X)|<=11/24`. Its space-time `L1` budget is at most `11/24` because both the admitted
clock interval and area have measure one. This preserves both detector outcomes for all time
with fixed horizontal flow. A wider source support or longer source passage needs its actual
measure in the budget; no decimal tolerance or force-amplitude-only guarantee is substituted.
These are conditions on a smooth admitted vertical-force error, not a claim about arbitrary
finite-precision descriptions or errors in the whole three-dimensional force.


## Boundary, drift and operator hypotheses remain attached

[analytic/source-reviewed] The half-space balance keeps the actual boundary flux
`(w v − ν∇w)·n`, `n=−e₂`, alongside the received vertical source. Vertical-period faces cancel
only with their actual periodic pressure/velocity; horizontal tails and trace/integrability justify
the limit at infinity. Symmetry makes the constructed shear's boundary flux zero. Its forcing
does work and its viscous dissipation remains in the energy balance. No singularity, nonzero
helicity or stretching is needed for this threshold event. A coarse or moving receiver additionally
retains unresolved stress, relative boundary flux, chart rate and its viscous commutator.

A changed horizontal drift must also return `−(W−W₀)·∇ρ₀` in the scalar source. The signed
backward-face improvement and its attachment are retained in the full record; a force norm alone
is no bound on this term. On `ℝ²×𝕋`, `−νΔ` has no positive global coercivity constant: dilating
a compact profile keeps its `L²` norm while its squared gradient norm decays as `R⁻²`. The
half-space indicator is not in `L²`. A torus gap or energy bound therefore cannot replace this
receiver's actual `L¹`/tail attachment. This real shear is only the `b=0` restriction of complex
fluid motion; independently nonzero imaginary motion, general NS regularity and complex-time
rays retain their separate obligations.

## Scalar owner and historical validation

The existing periodic scalar consumer assumes continuity on the admitted slab, spatial `C²`,
temporal differentiability, period-one fields, `ν≥0`, an actual continuous primitive `A′=S`,
and the complete scalar source (including changed drift). It returns `θ≤M+A(t)−A(a)`; the
strict-event consumer requires that budget below the threshold for the whole passage. This
pointwise periodic result does not identify a noncompact half-space PDE receiver.

The original v1 owner was rejected at two producing normalization sites; v2 repaired those but
was rejected at the Laplacian normalization. Eleven standard-axiom queries did not accept either
whole owner. Their unchanged diagnostics and source hypotheses remain in the full historical
record. The repaired v3 owner, SHA256
`22e65267ba870093c1e9b917fa90d619234ee728eee38443f3df088993a27ea1`, is already canonical at
`1ddb023e23fb90acb4d117e7537112f3c2c97146`, with
[source-qualified provenance](receipts/2026-10-09-additive-source-budget/PROVENANCE.json) and
[twelve-query kernel acceptance](receipts/2026-10-09-additive-source-budget/KERNEL_VALIDATION.json).
Its four new scalar statements and eight existing selectors are accepted at that exact scope.
Neither that acceptance nor this recovery certifies the external compiler or arbitrary forcing
stability. [Fluid guide section 10](../../docs/HOLONIC_FLUID_CONSTRUCTION.md#10-forced-fluid-motion-and-its-computation-receiver)
joins the cumulative return to the actual computation-receiver obligation and current Rust
motion. No source, native run or theorem grade changes here.
