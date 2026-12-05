# A ring's gauge theory in two dimensions reads each loop as a mode's multiple raised to its area

[proved-standard, every statement in Lean; a thread of December 5, landmark 5 of the plan for the five statements] Status: step
5a of landmark 5 in one Lean module (`HolonicsResearch/Gauge/RingGauge`); gate 4 passed; no `sorry`, no axiom. Steps 5b to 5d are
not built here.

## 1. What was asked and what stands

`Gauge/CurvatureAndGap` states the strong-coupling Wilson loop as `u^(a·b)` by definition (`theWilsonExponentIsTheArea` is `rfl`).
Step 5a asked for the computed form on a gauge group that is a ring: in two dimensions with a free boundary the plaquettes are
independent, each with weight `w`, and a loop around `A` plaquettes reads a mode of their sum. It stands at every coupling.

## 2. The statements

| Statement | Lean |
|---|---|
| The loop of charge `j` around `A` plaquettes, summed over every value, is `λ_j^A` with `λ_j = Σ_a ψ(j·a)·w(a)`; the partition function is `λ_0^A`. | `loopSum_eq`, `partition_eq` |
| The expectation is `(λ_j / λ_0)^A`, and for an `a × b` loop the exponent is the area at every coupling. | `wilson_eq`, `wilson_rectangle` |
| One transfer step (convolution by `w` on the ring) carries the mode of charge `−j` to `λ_j` times itself. | `modeWeight_eq_convolve` (from `Geometry/RingFold.convolve_mode`) |
| Infinite coupling (a uniform weight): `λ_j = 0` for every charge the character sees. Zero coupling (a weight at one site): `λ_j = λ_0`, nothing decays. | `modeWeight_uniform`, `modeWeight_single` |
| For a nonnegative weight, `‖λ_j‖ ≤ λ_0`; and `‖λ_j‖ < λ_0` when the weight is positive at two sites the character of charge `j` tells apart, so that charge's string tension is positive. | `norm_modeWeight_le`, `norm_modeWeight_lt` |

## 3. What it says

The read of a stack of independent receivers through one character is the product of their reads, so the area law in two
dimensions is not an expansion but an identity: the string tension of charge `j` is `log(λ_0 / ‖λ_j‖)`, the gap of one transfer
step on mode `j`. The ring is abelian and in two dimensions this is all there is; the plan's discriminator (the group's curvature,
absent for a ring) enters only for a group whose moves do not commute and in more dimensions.

## Owners

- Lean: `lean/HolonicsResearch/Gauge/RingGauge.lean`.
- Atlas: `ym.ring-gauge-loop-is-a-modes-multiple-to-the-area`.
- Plan: landmark 5 of the plan for the five statements (December 5).
