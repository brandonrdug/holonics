# The quadratic Gauss sum lifts to an extension of degree m with the sign of Frobenius rotating the m conjugates

[proved-standard, every statement in Lean; a thread of December 5, landmark 6 of the plan for the five statements] Status: step
6b, Hasse and Davenport's lifting relation, for the quadratic character (`HolonicsResearch/Geometry/GaussLift`). Mathlib holds Gauss
sums, the trace form and orthogonal bases, and not this relation. Gate 4 passed; no `sorry`, no axiom.

## 1. The statement

Let `K` be a finite field of odd characteristic with `q` elements, `L` an extension of degree `m`, `ψ` a nontrivial additive
character of `K`, and `χ_K`, `χ_L` the quadratic characters. Then

`Σ_(y ∈ L) χ_L(y)·ψ(Tr y) = (−1)^(m−1)·(Σ_(x ∈ K) χ_K(x)·ψ(x))^m`, equivalently `Σ_(y ∈ L) ψ(Tr y²) = (−1)^(m−1)·(Σ_(x ∈ K) ψ(x²))^m`

(`gauss_lift`, `trace_square_sum`).

## 2. Where the sign comes from

| Step | Statement | Lean |
|---|---|---|
| Conjugates | With `V_(k,i) = b_i^(q^k)` for a basis `b`, the trace matrix is `Vᵀ·V`, so the discriminant is `det(V)²`. | `traceMatrix_map`, `discr_map` |
| Rotation | Raising to the `q`-th power carries row `k` of `V` to row `k + 1`, and the last row to the first (`b^(q^m) = b`). So `det(V)^q = sign(finRotate m)·det(V) = (−1)^(m−1)·det(V)`. | `conj_det_pow` |
| Square class | Frobenius fixes exactly `K` (`fixed_of_pow_card`). For odd `m`, `det(V)` is fixed, so it lies in `K` and the discriminant is a square. For even `m`, `det(V)` changes sign, so the discriminant is no square (a square root in `K` would be fixed). So `χ_K(disc) = (−1)^(m−1)` for every basis. | `quadraticChar_discr` |
| One axis | `Σ_x f(x²) = Σ_z (1 + χ(z))·f(z)`; so `Σ_x ψ(w·x²) = χ(w)·Σ_x ψ(x²)` for `w ≠ 0`. | `sum_squares`, `sum_scaled` |
| The lift | In an orthogonal basis for the trace form, `Tr(y²) = Σ_i w_i·c_i²`, so the sum is `∏_i χ(w_i)·g = χ(∏ w_i)·g^m`, and `∏ w_i` is the discriminant in that basis. | `trace_square_sum` |

So the sign of Hasse and Davenport is the sign of a ring's rotation. The `m` conjugates form a ring that Frobenius turns by one
site. An `m`-cycle is an even permutation when `m` is odd and an odd one when `m` is even, and the trace form's discriminant
reads which. This is the record of the sign as a turn (December 5) once more: the sign is not a mark on the number but the
parity of a move, here the one move a finite field has.

## 3. What it gives the landmark

Step 6b of the plan named Hasse and Davenport as absent from Mathlib, with the sign `(−1)^(m−1)`. It now stands for the
quadratic character, which is the character landmark 1's ring carries (the Gauss sum of the half shear) and landmark 4's symbols
read. For Shintani's descent (step 6d), the lift is the transfer of the quadratic Gauss sum between the levels `K` and `L`: the
level above reads the level below's sum raised to the degree, turned by the rotation's sign. The general character needs the
L-function of the monic polynomials, `1 + g·T`, and its Euler product over the irreducible ones. That proof has the same shape
(a product over Frobenius orbits) and is the next statement of the step.

## Owners

- Lean: `lean/HolonicsResearch/Geometry/GaussLift.lean`.
- Atlas: `motion.quadratic-gauss-sum-lifts-with-the-rotations-sign`.
- Plan: landmark 6 (step 6b) of the plan for the five statements (December 5).
