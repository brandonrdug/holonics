# Returns of three kinds

A reading of the December 31, 2026 release of [github.com/openai/math](https://github.com/openai/math/blob/main/history.md#december-31-2026)
for the machine: the arithmetic tensor curve, robust blowup in Navier–Stokes, Newtonian explosions and vacuum
collapse. None of those papers' long proofs was verified here. The series' Riemann hypotheses run through its
Paper I, which imports the Riemann hypothesis for Dedekind zeta functions and Artin holomorphy from earlier papers
of the same repository; the repository marks its own formalization as partial and unchecked. What enters this
collection is therefore elementary and proved here
([IndependentLegs](../lean/HolonicsResearch/HNN/IndependentLegs.lean),
[CascadeKernels](../lean/HolonicsResearch/HNN/CascadeKernels.lean)), or measured by exterior instruments
([placements.py](placements.py), [returning_profiles.py](returning_profiles.py)).

## 1. The frame

A state is read by when and how it comes back. The four families differ in what the period of the return does.

| Period | Family | What it gives |
|---|---|---|
| fixed: a prime returns every `log q` | the arithmetic tensor curve, a flow with first returns `z_v = (log q_v, h_v)` | a unitary flow whose harmonic forms carry the zeros |
| shrinking by a fixed ratio | Navier–Stokes (`T − s_q ≍ ℓ_q²`), Newtonian escape, vacuum collapse | a cascade; in log time an ordinary return, and a returning profile is a cycle of the renormalization map up to a symmetry |
| never certain | Newtonian IV, V: a survival probability equal to a halting probability | a mass approached from below with no bound set in advance |

In Navier–Stokes V the only directions that do not decay about a returning profile are its symmetries (time, place,
pose, phase): the class is the pattern and those are its address.

## 2. Laws read from the tensor curve

**A share has a temperature and the temperature is a width.** A tensor price adds under tensor product and cannot
rise under separate maps; a matrix at distance `d` costs `d log rank`. A share among prices `h_j` read at width `w`
costs `w log Σ exp(h_j / w)`, the Gibbs mean plus `w` times the entropy of the shares, and between two alternatives
the share is the logistic function of `(h₁ − h₂) / w` (`share_price_gibbs`, `share_two`). A choice one place reads
is sharp; a choice a long stretch must read is soft in proportion to its span. The price is a choice only from
tensors of order three: pairwise readings are canonical.

**What independent placements share is the law.** Two placements of one form pair to `‖h‖²`; their difference holds
only their excesses; the average of `n` keeps `h` and divides the excess by `n` (`pair_of_placements`,
`difference_of_placements`, `average_of_placements`). On counts `x_1 … x_K` of an element on `K` placements,
`shared = mean_{i≠j} x_i x_j`, `own = mean_i x_i (x_i − 1)`, `law = shared / own`.

| Stream (1 MiB, 8 placements), words | mass with law ≥ 1/2 | mass with law < 1/8 |
|---|---:|---:|
| speech transcripts | 0.974 | 0.009 |
| word problems | 0.971 | 0.001 |
| the guides' prose | 0.847 | 0.007 |
| Python | 0.551 | 0.121 |

Cells the economy of [periodic_table.py](periodic_table.py) leaves alive have mean law 0.854, 0.687 and 0.581 on
speech, prose and Python; dissolved cells have 0.639, 0.553 and 0.333. A guess that pools of interchangeable
morphemes would be made of law elements failed: pooled and unpooled have the same mean law on speech (0.918, 0.917).
For the machine: two places are two placements, and a structure all places share is weighed by `x_i x_j`, never by
the square of one place.

**The crossed response is a two-leg volume.** With the rows of `A` as `n` placements and a motion `Z` acting on a
row, moving one row and summing multiplies `det A` by `tr Z`; moving all rows multiplies it by `det(1 + uZ)`
(`sum_det_moveLeg`, `det_allLegs`). These are the series' simultaneous Hecke equations in finite form. The crossed
response of a history with an arrangement (the mixed second difference `a − b − c + d`) is the case of two legs; a
law of rank `n` needs `n`.

**A multiplicity is a count.** `m (m − 1) ⋯ (m − k + 1) ≥ 0` for every `k` exactly when `m` is a natural number
(`falling_nonneg_all_iff`): every alternating power must have a rank.

**Returns are blind to extensions and to the inside of a run.** `tr [[A, C], [0, B]]ⁿ = tr Aⁿ + tr Bⁿ` for every `C`
(`trace_extension_pow`); in rank two, return traces `r` and `r²` are the traces of no single motion of determinant
one (`no_single_return`). A binding between two laws is such a `C`: it is read on open paths.

**Elements are located by pairing.** Two laws share a part exactly when their product keeps a mean over the returns
(`dim Hom`); a group is reconstructed from its positive semiring of combinations. A fixed splitting of the group of
motions agrees with the first returns on a set of primes of density zero.

## 3. Cascades

Each scale makes the next scale's source, and a field passed straight down loses a fixed factor a stage. Feedback
is two-delay and exact: `x_{i+2} = A f_{i+1} + f_{i+2}` (`deadbeat`). Digits are restored by a map with
superattracting fixed points, `f(1 + δ) − 1 = −δ²(3 + δ)/2` (`restore_error`, `restore_halves`). Viscosity does not
stop the cascade; the amplification of errors would.

The machine's own cut (a unit ends where certainty halves) applied to its own output, 1 MiB a stream:

| Level | speech: tokens | of a kind heard once | Python: tokens | of a kind heard once |
|---:|---:|---:|---:|---:|
| 1 | 198,427 | 0.131 | 108,359 | 0.252 |
| 2 | 69,076 | 0.656 | 30,243 | 0.608 |
| 3 | 16,694 | 0.912 | 5,149 | 0.878 |
| 4 | 1,295 | 0.979 | 287 | 0.976 |

The profiles of different streams converge (largest difference 0.47 at level 0, 0.02 at level 4), on the profile in
which every kind is new. Spelling a unit by the pools of its parts, or hearing only what has paid its price, does
not change this. The relay has no source of its own at each scale.

## 4. Steering and halting

A controller inside a volume-preserving system can only permute: it matches conditional laws and cannot send every
arrival to one departure. A stored sequence of choices costs its length in volume at every use; a finite rule on
measured data pays only summable leaks (`survival`). A rounded shear `(x, y) ↦ (x, y + g x)` is a bijection of the
whole numbers (`shear_bijective`): the remainder rides beside the value.

The probability that six equal masses with Gaussian launches survive to time one equals the halting probability of a
universal prefix-free machine. The probabilities of staying inside a radius are computable and rise to it; any
function saying how large the radius must be computes the halting problem. A width is widened on demand and none
fixed in advance suffices; a structure is founded against mass already certified; never paying is not a finite
event.

## 5. A product is an interaction

`4ab = (a + b)² − (a − b)²` (`product_from_squares`); the commutator of a stretch and a shear is a shear, and the
identity when either is absent (`commutator_and`, `commutator_absent`); the trace of a motion is read by moving one
leg at a time. In each the product is a mixed second difference. On two sites the price is the rank, a tilt
multiplies ranks and a share adds them: sum and product are operations on laws, with the whole numbers as their
ranks. On log odds a pure product is additive, so a test for a learned product must say whether it reads masses or
odds.
