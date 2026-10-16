# The pair proposal certificate reads two norms of one operand

Date: October 16, 2026. Issues: #73, #62, #76. Scope: opt-in native proposal-certificate experiment.

## Claim and recovered owner

The helical pair's phase contact is `y_c = sum_r e_r (a_r^T W_c b_r)`, with its realified
output and coholon in the existing Euclidean pairing. This changes only the upper bound on that
contact's derivative along its proposed ray. The owner is `hnn::constitution::Moves::Pair::own`,
consumed by the existing own and joint proposal admission. The common host/card composition owner
is `reference::compose_return_view`. It already contracts the actual normalized offset moment;
there is no new read operation, learned geometry, clock, model range, rank threshold or step multiplier.

The prior Frobenius certificate is valid; it did not duplicate a read norm. This change retains it
and takes a minimum with a second valid certificate for each complete derivative term. The audit
of the actual predecessor, not the post-ingest live moment, motivated this experiment.

Objects: pair, its phase faces/placement, and the tube carrying its output through the unchanged
word. The helix, cell holonomy and tower-thread declarations remain attached and unchanged. The
same rule applies to text, image, acoustic or motor boundary charts. Fixed listener dimensions,
capacity declarations and the old significant-bit certificate face remain existing constraints,
not a desired final architecture. The experiment introduces no configurable mathematical constant.

## Derivation over exact rationals

For the same normalized matrices used in the gradient, define

- `E2 = sum_c sum_ij W_c,ij^2`
- `E1 = sum_c (sum_ij abs(W_c,ij))^2`

The latter is the entrywise one-norm, squared within each phase, then summed. It is not an
induced column norm, the square of a sum over phases, or a statistic of raw counts. Signed,
transported/leaky, sparse, empty and learned-read operands are covered.

Write `X_p = 2 ||x||_p^2 + 2 eta^2 ||Dx||_p^2`, for p = 2 or infinity; use Euclidean
`E = 2 ||e||_2^2 + 2 eta^2 ||De||_2^2` for the output. For every rank take

- `Te = ||De||_2^2 min(A_2 B_2 E2, A_inf B_inf E1)`
- `Ta = E min(||Da||_2^2 B_2 E2, ||Da||_inf^2 B_inf E1)`
- `Tb = E min(A_2 ||Db||_2^2 E2, A_inf ||Db||_inf^2 E1)`

Then `b(eta) = 3 R sum_r (Te + Ta + Tb)` uniformly bounds
`sum_c ||d y_c(t)/dt||_2^2` for `0 <= t <= eta`.

Proof: differentiate the cubic into exactly three vectors per rank. The squared norm of their
sum is at most `3 R` times the sum of their squared norms, by Cauchy–Schwarz. For each scalar
contraction both `|u^T W v|^2 <= ||u||_2^2 ||v||_2^2 ||W||_F^2` and
`|u^T W v|^2 <= ||u||_inf^2 ||v||_inf^2 ||W||_entry1^2` hold. Apply
`||x+t Dx||_p^2 <= 2 ||x||_p^2 + 2 eta^2 ||Dx||_p^2`, then sum phases. Both candidates
bound the same complete term, so their minimum does too. Integrating and applying Cauchy–Schwarz
in time gives `sum_c ||y_c(eta)-y_c(0)||_2^2 <= eta^2 b(eta)`.

All coefficients are nonnegative. Both candidates increase with nonnegative eta; their minimum
therefore increases. Increasing any norm or energy to its existing upward certificate face
cannot decrease either candidate or their minimum. The old bound remains selected when it is
smaller: for `a=b=(1,0)` and an all-one two-by-two W, Frobenius is 4 and entrywise-one-squared is
16. Output e/De remain Euclidean, including all realified coordinates; no extra factor two is
inserted for complex coordinates. The factor 2 above is the ray triangle inequality and 3R is
the number of derivative vectors, not a tuning choice.

This is a mathematical proof on the stated finite-dimensional operands. Its Lean lift, including
uniformity/monotonicity and outward rounding, remains explicitly owed under #62. In particular it
does not discharge `Holon/Deposition.lean`'s existing nonlinear model/factor second-derivative
obligation. Proposal admission is not a new general nonlinear descent theorem.

## Ownership and API migration

`FactorStep::new(gradient, energy, covector)` is the explicit old-bound construction path, replacing
native struct literals. `gradient()` gives an immutable reference. `gradient_mut()` first discards
any operand witness, including for the existing physical output-only projection and contact-gradient
joining. There is no externally attachable witness or mutable-gradient bypass. A witness captures
only the exact E2, exact E1 and constitution commit; its offset and source locus are inside the
immutable gradient owner. At deposition, wrong commit and changed E2 are refused before preparation.
The common composition alone attaches the witness immediately from the same normalized entries it
contracted; E2 is independently re-summed there and checked equal. Empty valid operands carry Some(0),
distinct from an absent witness. Internal constructors retain the obligation to pair the actual
normalized entries with their gradient; no external API can transplant E1 between steps.

The experimental `pair-proposal-norm` Cargo feature is off by default. It selects a build, not a
model parameter. Ordinary constructors and invalidated projections take the old certificate.
The witness is ephemeral: no persistent statistic, checkpoint schema or serialization changes.
The old `h' = advance(h,E2)` and its per-offset shared PairScale ordering, G, D=G/h', alignment,
output covector, all three published factor families, downstream source gain and joint admission
are unchanged. E1 is never deposited into h'. A different admitted eta may legitimately produce
a different carried successor and checkpoint, so state equality is only required at matched eta.

Cost: feature-on construction makes one additional linear pass over already-materialized normalized
entries for two exact reductions, retains two rational scalars plus a commit per pair return, and
preparation retains four extra squared infinity norms per rank. No source or gradient tensor is
duplicated. The diagnostic trace separately clones only the pair material and offset table needed
to measure a frozen-operand output difference; that cost exists only when explicitly requested.

CUDA `hnn/port.rs` calls host `reference::compose`, which reaches `compose_return_view`; its factor
return then goes through the shared host `Constitution::deposited`. This establishes source-route
coverage, not device execution parity. Device normalized operands, ceilings, carries and publication
remain a GPU-gate obligation (#76).

## Controls and bounded measurement

The exact controls test signed sparse/dense and rectangular contractions, nonuniform learned reads,
zero phases/ranks, all three derivative terms at zero/interior/end, rank cancellation, monotonicity,
upward-rounded inputs, the non-domination case, and the saved predecessor ratios. Ownership controls
exercise mutable-gradient invalidation, changed E2 and stale commit at actual deposition, native
composition witness presence, unchanged preparation statistics/directions/alignment/covector and
shared-scale ordering, and full material/checkpoint byte identity when both bounds select equal eta.

For the saved source-clock 209 comparison, offsets 1/2 have count-square sums 224/231 and
phase-population-square sums 1318/1305. With 32 constant-magnitude read coordinates and only De
moving, old/new ratios are exactly `114688/659` and `78848/435`. These are frozen-operand local
bounds, not a guarantee of proportional eta, joint step, realized output or learned usefulness.

The listener diagnostic captures normalized E1/E2 and gradient norms before deposition, verifies
witness equality when present, and measures all three actual material changes, lattice units,
remainders, and exact output changes on the frozen operand afterward. Its own/joint admission is
unchanged. A partial-section diagnostic state is never represented as a completed/resumable section.
There is no numeric-answer/delimiter scoring, held-out read, or long training in this experiment.

### Measured two-cell result

All seven exact/native controls passed. Candidate and two feature-off controls completed under the
fixed 60-second diagnostic budget. Both traced and untraced feature-off states are byte-identical,
SHA-256 `4bc8a2d61259cd696d09d66880aa4014616e960d77c626c5f05ed4702fcfd8ce`, also matching the
saved earlier diagnostic state. No original checkpoint or baseline binary was overwritten.

| Cell / offset | Exact old/new b | Old eta | New eta | Largest actual factor delta |
|---|---:|---:|---:|---:|
| 0 / 1 | 228352/1305 | 2^-24 | 2^-17 | 0 |
| 0 / 2 | 58880/323 | 2^-24 | 2^-17 | 0 |
| 1 / 1 | 114688/659 | 2^-23 | 2^-16 | 0 |
| 1 / 2 | 78848/435 | 2^-23 | 2^-16 | 0 |

These are final native own/joint-admitted steps, not frozen-other-ray predictions. Eta increases by
exactly 128 on all four pair steps, but every e/a/b published coordinate and the complete pair output
on each frozen operand remain unchanged. After cell 1, the maximum output remainders are
`218757/2097152` and `121805/1048576` lattice units (offsets 1 and 2), with unit `1/2097152`.
They still do not produce a lattice publication. The full successor-state diff changes only the two
4356-entry pair-output carry blocks and the checksum; all material, other carries, charts, ledger
and passage remain identical. Gradients, E2, alignment, covector and source/readout gain match the
feature-off comparison exactly. Both native successor re-reads and ledger admission succeeded.

Candidate wall time was `19858912121 ns`, peak resident set `104416 KiB`; traced baseline was
`18766532024 ns`, `105056 KiB`; untraced baseline was `18801014098 ns`, `105056 KiB`. These are
single diagnostic reads, not a performance benchmark. Two Rayon threads ran beside one compiler;
the changed trace includes extra exact predecessor contractions beyond the older eta-only read.

The experiment therefore repairs a certified bound's avoidable looseness but does not meet the
material-movement gate in these cells. The existing carry/gradient scale still blocks publication.
No claim of useful compression, navigation or output quality follows from a larger admitted eta.
See the [scoped verification receipts](receipts/2026-10-16-pair-proposal-norm/README.md).

The feature-off full repository gate passed: workspace/all-target check, required guard lints,
and all 64 doctests. Its first attempt passed check/doctests but clippy met an environment-only
read-only default Rustup-home error; the corrected existing toolchain path passed all three stages
in 180 seconds without any limit increase. Feature-on evidence consists of the seven native tests,
library/listener builds and two-cell diagnostic; no feature-on full-workspace or GPU gate is claimed.
GPU execution remains blocked by unavailable device access. The Lean lift and general nonlinear
descent obligation remain open. Independent read-only review verified the source hashes, native
tests, gate receipts and exact state differences and found no blocking defect within this opt-in
proposal-bound scope; it retained all of these release and useful-learning blockers.

## Lessons retained

The September 24/29 and October 9 lessons bar uncertified deposition, increasing limits after a
refusal, confusing a local pass with useful output, and carrying a located cause into a new consumer.
Accordingly this is an opt-in derived certificate with exact controls, fixed execution budgets,
actual successor measurements and explicit formal/GPU release blockers. Its own-bound improvement
does not imply monotonicity of the full joint selector or of two evolving learned trajectories.
