# The clocked boundary memory reopens its evolved kernel

The numerical owner is `receiver::globe::memory::ReflectedBoundaryMemory`. It
composes the existing `LinearRestriction` section with an initialized discrete
law, `x_next = T x + B u`, `y = C x + D u`. It supplies no Resident, source,
material or publication authority. The consumer binds the actual law, ports,
state layout, clock, signed carry and admitted future.

[agent-inferred] The first scope is a sufficient fixed-law autonomous split.
With `E sigma E = E` and `U = E T sigma`, construction checks exactly

```text
E T = U E       T sigma = sigma U
B = sigma E B   C = (C sigma) E.
```

The state is paired as `q = E x`, `k = x - sigma q`; `K` is an exact basis of
`ker E`, and `T K = K T_r` is checked. The stored point has its current `q`,
latent origin coordinate `beta`, origin tick and current tick. At elapsed
native count `n`, its present state is

```text
x = sigma q + K T_r^n beta
q_next = U q + E B u
y = (C sigma) q + D u.
```

`observe` reads the current port without an implied step. `reopen` reconstructs
the evolved latent state. An arbitrary same-state covector pairing retains both
`lambda sigma q` and `lambda K T_r^n beta`. No input or tick list is stored.
The origin coordinate is a clocked representation, not a frozen current
residual. An observable interior residual `z-K_chart x` must remain in the
coarse state; it is not identified with `ker E`. The latter is a state kernel,
whereas `CausalChord::kernel` is an arrival-space kernel.

This is a specialization of Lean
`Physics/ReflectedBoundaryMemory.reflectedResidual_step`. It is not an iff
description of every dynamic fold. The first scope refuses residual driving,
non-invariant sections and reads outside the stated quotient. A new reader,
source, material or clock law must be admitted by the consuming owner or reopen
the current state before reading or deposition. Present nullity does not certify
future irrelevance. Static Kron elimination supplies none of these obligations.

`CausalChord::reflected_memory` performs one midpoint conversion:
`L = I-hA/2`, `T = L^-1(I+hA/2)`, `B_d = h L^-1 B`,
`C_d = C L^-1`, `D_d = D+(h/2) C L^-1 B`.
Its nonzero initialized free response and direct feedthrough are retained.
The direct discrete constructor never applies Cayley to an already-discrete
operator. The consumer separately owes the complete actual Word and codec
square; a signed differential image alone does not prove primal parity.

The frozen numerical pin over `83ece6a0a941d75497a34770d219789ed35c93c1`
passes six new laws and eight original globe laws. Its wall time is
`59895567374 ns`, peak child resident set `2571364 KiB`, against fixed
`120000000000 ns`; measured/projected is `29947783687/60000000000`.
The earlier pin failed compilation because two existing include fixtures were
omitted; it executed no laws and is retained. The correction adds those exact
committed fixtures with all previous source bytes unchanged. Private source-bound
handoff: `.local/athena-joint-stream/full-learning-control/boundary-memory-numeric-v2/HANDOFF.json`.

The returned `ExactWork` uses the existing counted matrix/RREF operations;
construction of the supplied restriction and Encoding/birth belongs to those
input owners. Failed arithmetic-attempt work is not exposed by this Result API
and is not graded as zero. Numerical carrier bits include the complete law,
decoder and point; they are not heap/RSS or a savings theorem. Actual Resident
close, quiet passage, cold restoration, arrival reopening and the combined Gate
remain the consumer's separate validation. No World, station, CKD-heard,
performance, default-adoption, useful-output or new #62 theorem grade follows.

The actual [aeon consumer](2026-10-14_THE_AEON_RETAINS_ITS_NATIVE_BOUNDARY_AND_EVOLVED_KERNEL_BEFORE_NEW_ARRIVAL.md) and [canonical association](receipts/2026-10-14-aeon-boundary-canonical-integration/README.md) now supply the separate bounded Resident/arrival/cold/Gate join at unchanged numerical owner bytes. The original six+eight numerical receipt keeps its source scope; folded storage is larger and no new theorem or general cost advantage is inferred.
