# Two rank-two curves meet their second derivative to ten places with the whole height table at the real place, and recursive majority is the first tower to chase past the signed bound

[computed, a thread of December 5, landmarks 4 and 3 of the plan for the five statements] Status: two statements that end in a
number, chased on the Fable thread's steer of December 5. Step 4d is computed from scratch (pure Python, no number-theory library;
receipts beside this record) and agrees. Step 3e is framed at its sources; it has no number yet. Nothing here is in Lean.

## 1. Step 4d: the height table of the curves 389 and 433 against `L''(E, 1)`

The curves are `389a1`, `y² + y = x³ + x² − 2x` (discriminant `389`, two real components), and `433a1`, `y² + xy = x³ + 1`
(discriminant `−433`, one real component). Each has a prime discriminant, so its one bad prime is multiplicative with Tamagawa
number one, and every rational point reduces to a nonsingular point there. Reductions at the good primes up to 13 have point counts
with greatest common divisor one, so there is no torsion. Heights are in nats, in the normalization where `ĥ(P)` is close to
`log H(x(P))`.

| | 389a1, `P₁ = (−1, 1)`, `P₂ = (0, 0)` | 433a1, `P₁ = (0, 1)`, `P₂ = (−1, 1)` |
|---|---|---|
| `⟨P₁, P₁⟩` | 0.686667083306 | 0.463307138146 |
| `⟨P₂, P₂⟩` | 0.327000773652 | 0.541484699372 |
| `⟨P₁, P₂⟩` (from `P₁ + P₂`, and again from `P₁ − P₂`) | −0.268478098807 | −0.161800998136 |
| regulator | 0.152460177943 | 0.224694163418 |
| `Ω` (real components counted) | 4.980425121710 (2.490212560855 on each) | 4.214710192998 |
| `L(E, 1)` | −1.9·10⁻¹⁶ | −4.4·10⁻¹⁷ |
| `L''(E, 1) / 2` | 0.759316500288 | 0.947020780866 |
| `(L''/2) / (Ω · Reg)` | 1.0000000000 | 1.0000000000 |

So the second derivative at the centre is the period times the regulator to ten places on both curves. The conjecture of Birch and
Swinnerton-Dyer predicts this with the Tate–Shafarevich group trivial, every Tamagawa number one and no torsion. The regulator of
389a1 agrees with the published one. Its generators are at an obtuse angle (cosine −0.567). A reduced basis is `(0, 0)` and
`(1, 0) = P₁ + P₂`, with pairing 0.0585, nearly orthogonal. For 433a1 the cosine is −0.323.

**Place by place.** `P₁`, `P₂`, `P₁ + P₂` and `P₁ − P₂` are integral on both curves: `(1, 0)` and `(4, 8)` on 389a1, `(1, −2)`
and `(3, −7)` on 433a1. In the model's own normalization (Tate's series at the real place, `max(0, log|x|_p)` at a prime) every
finite place reads zero, so **the whole table sits at the real place.** Néron's normalization adds `(1/6)·log|Δ|_v` to each local
height. That moves `(1/6)·log N` (0.993 nats for 389) from the bad prime to the real place on the diagonal, and half of it the
other way on the off-diagonal entry. The two moves sum to zero by the product formula. So the split of the real height pairing
over places is a choice of normalization; it does not cut the pairing into place-by-place parts. The pairing that is cut by places
is the `p`-adic height pairing, one for each good ordinary `p`, and that is the form Darmon, Lauder and Rotger, and Castella and
Hsieh, work in. For 389a1, `a₅ = −3` and `a₇ = −5`, so 5 and 7 are ordinary. The next number of step 4d is the `p`-adic
regulator at 5 and 7 against the second derivative of the `p`-adic L-function. It needs the `p`-adic sigma function, which these
receipts do not hold. (Computed the same day, and met at 5 and 7: [the record of the `p`-adic tables](2026-12-05_THE_P_ADIC_HEIGHT_TABLES_OF_THE_TWO_RANK_TWO_CURVES_MEET_MAZUR_STEIN_AND_TATE_AND_AT_AN_ANOMALOUS_PRIME_THE_EULER_FACTOR_IS_THE_INDEX_OF_THE_KERNEL_OF_REDUCTION.md).)

**Which pairs meet at a prime (added after the read of this pull request).** The canonical part is the basis, not only the
normalization. Among `O`, `±P₁` and `±P₂` the only pair that meets at a prime is `P₁` with `−P₁`: `2·P₁ = (10/9, −35/27)` on
389a1 meets at 3, and `2·P₁ = (−1/4, −7/8)` on 433a1 meets at 2. `2·P₂` is integral on both: `(3, 5)` and `(8, −27)`. Every other
difference is integral (`P₁ ∓ P₂` above). The conductors are prime with `v_N(Δ) = 1`, so every point lies on the identity
component at `N`. So Néron's symbol between `P₁` and `P₂`, and between either and the other's negative, is zero at every prime.
**The off-diagonal entry is read at the real place alone, canonically.** The diagonal entry for `P₂` is too. The diagonal entry
for `P₁` reads at the real place on `P₁` itself, but `4·ĥ(P₁) = ĥ(2·P₁)` reads at 3 (or 2), where `P₁` meets its negative. So the
split of that entry over places depends on the point that represents the class, and the basis is what makes the table real. The
same count holds for the `p`-adic pairing (Coleman and Gross). There the symbol at `l ≠ p` is an intersection number times
`log_p l`, so the off-diagonal `p`-adic entry sits wholly at `p`. The same pair `(P₁, −P₁)` keeps the diagonal from doing so.
The pair is read at two places: the same two points, at the real place and at `p`. Computing it is a different matter.
Mazur, Stein and Tate compute at `p` through a multiple `m·P` in the formal group, and the denominators of `m·P` bring the places
`l ≠ p` back into the arithmetic. Their paper ("Computation of p-adic heights and log convergence", 2006, cited from training)
is the source to set the regulators at 5 and 7 against.

How it was computed. The points are added in exact rational arithmetic. The real local height is Tate's series in a model
translated so that every real point has `x ≥ 1`. Each canonical height agrees with eight doublings of the naive height to the
`O(4⁻⁸)` the limit allows. `L''(E, 1) = 4·Σ_n (a_n/n)·G₂(2πn/√N)`, with `G₂(x) = ∫₀^∞ u·exp(−x·e^u) du` and `a_p = p − #` affine
points mod `p` (this holds at the bad prime too), summed to `n = 600`. `Ω` is the integral of `dx/√(4x³ + b₂x² + 2b₄x + b₆)`
over each real component. The two components of 389a1 give the same number, which checks the quadrature.

## 2. Step 3e: the first tower to chase past the signed bound

The front is a base function whose tower pays strictly more per level than `2·log₂ ADV±(f)`. Parity never does, at any `n`: its
limit price is `2·log₂ n` and `ADV±(parity) = n` (the record of the fold past the ring, §3). The smallest function whose formula
size passes the square of its signed bound is majority of three. `ADV±(MAJ₃) = 2`, so the floor is two per level. The price
`L(MAJ₃) = 5` exceeds 4, so the depth price is 3. The tower of `MAJ₃` is recursive majority. At their sources:

- the composed formula gives `L(MAJ₃^h) ≤ 5^h` and depth `3h`;
- the adversary bound, multiplicative under composition, gives `L(MAJ₃^h) ≥ 4^h` for every formula (Laplante, Lee and Szegedy,
  arXiv quant-ph/0501057);
- for monotone formulas Ueno's strengthened linear-programming bound gives `4^h + (13/36)·(8/3)^h`, and 20 at height two against 16
  (arXiv 0902.2146, read December 5). This beats the adversary only by a term of lower growth, so the exponent stays 4.

So the limit leaf price of recursive majority lies in `[2, log₂ 5 ≈ 2.32]` and its limit depth price in `[2, 3]`, and the reading
found no bound that moves either end. This search was not exhaustive. The chase is to decide whether the lower end moves: a
recursive majority whose tower pays more than two per level would be the first function past the signed bound on its own tower.
The first number is the formula size, or the depth, of `MAJ₃²` on nine inputs: between 16 and 25 in leaves and between 4 and 6
in depth. One number at height two does not decide the limit (parity of three is already strictly subadditive in depth). Only two
finite things move an end. A formula for `MAJ₃²` with fewer than 25 leaves moves the upper end below `log₂ 5`, because
`L(f^(2k)) ≤ L(f²)^k`; finding one needs a search that only has to succeed once. A measure that multiplies under composition and
is above 4 on `MAJ₃` moves the lower end. Ueno's 20 at height two moves neither, because its excess grows at a lower exponent. An exhaustive search over formulas of depth five on nine inputs is out of reach without a solver, and the cloud here has
none installed. The step it needs is a satisfiability encoding of "a formula of depth five computes `MAJ₃²`", or the game of
Karchmer and Wigderson on the 256 by 256 relation, cut by the symmetry of the wreath product of the threes (order 1,296).

## Owners

- Receipts: `2026-12-05_TWO_RANK_TWO_CURVES_MEET_THEIR_SECOND_DERIVATIVE_TO_TEN_PLACES_WITH_THE_WHOLE_HEIGHT_TABLE_AT_THE_REAL_PLACE_AND_RECURSIVE_MAJORITY_IS_THE_FIRST_TOWER_TO_CHASE_PAST_THE_SIGNED_BOUND_receipts/`
  (`heights.py` and its output).
- Atlas: `bsd.rank-two-height-table-meets-the-second-derivative`.
- Plan: landmarks 4 (step 4d) and 3 (step 3e) of the plan for the five statements (December 5).
