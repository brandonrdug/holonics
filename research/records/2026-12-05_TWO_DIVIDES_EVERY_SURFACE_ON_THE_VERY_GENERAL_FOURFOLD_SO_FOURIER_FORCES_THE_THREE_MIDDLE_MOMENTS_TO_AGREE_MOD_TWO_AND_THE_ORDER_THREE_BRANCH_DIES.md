# Two divides every surface on the very general fourfold, so Fourier forces the three middle moments to agree modulo two, and the order-three branch dies

[derived; a thread of December 5, landmark 2 of the plan for the five statements; this thread orders its own steps] Status:
continues the record "A winding is a remainder..." of this day. The remainder that decides it is the integral one: Hodge
theory sees the class `Θ²/2`, algebra on the very general fourfold reaches only twice it. Lean:
`HolonicsResearch/Hodge/EvenClasses`. Receipt: `evenness.py` with its output. No proof of any case of the Hodge conjecture
is claimed.

## 1. The input

Engel, de Gaay Fortman and Schreieder, *Matroids and the integral Hodge conjecture for abelian varieties* (arXiv
2507.15704; statement read at source on December 5, proofs not checked), Theorem 1.1: on a very general principally
polarized abelian variety of dimension `g ≥ 4`, an algebraic cycle of codimension `2 ≤ c ≤ g − 1` with class `m Θ^c/c!` has
`m` even. Corollary 1.2: for `g = 4, 5` the image of the cycle class map is `2ℤ Θ^c/c!`. Engel and Schreieder (arXiv
2606.31894) quote it and add the odd primes up to `(c + 1)/2`, which say nothing more at `g = 4`.

The chase's second rule asks the object to follow every deformation of the principally polarized fourfold, so it lives on
the very general one. Its Chern classes, and those of its Fourier transform, are integral algebraic cycles there.

## 2. Fourier spreads the remainder to three moments

Write `ch = Σ s_j θ_j`, `θ_j = Θ^j/j!`. Then `ch₂ = c₁²/2 − c₂` gives `c₂ = (s₁² − s₂) θ₂` in every rank. Mukai's transform
sends `s_k` to `(−1)^k s_(4−k)`, so the transform has `c₂ = (s₃² − s₂) θ₂`. Both even is exactly
`s₁ ≡ s₂ ≡ s₃ (mod 2)` (`both_second_classes_even_iff`). Twisting by any `kΘ` and transforming keep the condition
(`even_middle_twist`, `even_middle_fourier`), so it is the condition of a whole orbit. Modulo two the group acts through
`SL₂(F₂)` (six maps on `F₂⁵`), and the residues that keep `c₂` even at every image are exactly the 8 of 32 with
`s₁ = s₂ = s₃` (receipt §2).

Controls (receipt §3): `O`, `O(±kΘ)`, a point, the ideal of a point, `O_Θ`, the structure sheaf of `Θ_a ∩ Θ_b`, the
Abel–Prym curve (class `2θ₃`) and the Prym `W₂` ideal `(4, 33)` all pass. They exist on every fourfold of the general
family. The Abel–Jacobi curve of a Jacobian (class `θ₃`) fails, and it exists only off the very general locus.

## 3. Rank two

The bundle with `c₁ = aΘ`, `c₂ = cΘ²` passes iff `ac` is even (`rank_two_even_middle_iff`). For a winding
(`Δ = 4c − a² > 0`) that is `Δ ≢ 3 (mod 8)` (`rank_two_winding_survives_iff`). Up to `Δ = 40`:

| Δ | field | | Δ | field | |
|---|---|---|---|---|---|
| 3 | ℚ(√−3) | fails | 4 | ℚ(i) | passes |
| 7 | ℚ(√−7) | passes | 8 | ℚ(√−2) | passes |
| 11 | ℚ(√−11) | fails | 12 | ℚ(√−3) | passes |
| 15 | ℚ(√−15) | passes | 19 | ℚ(√−19) | fails |
| 23 | ℚ(√−23) | passes | 27 | ℚ(√−3) | fails |

## 4. The order-three branch dies

- The `Δ = 3` bundle `(2, 1, −1, −2, −1)` has even `c₂ = 2θ₂`. Its transform `(−1, 2, −1, −1, 2)` has `c₂ = 5θ₂`, which no
  algebraic cycle has. So the bundle does not exist on the very general fourfold (`order_three_branch_dies`). The same holds
  for every rank-two winding with `Δ ≡ 3 (mod 8)`.
- A surface ideal `(1, 0, −w, t, −χ)` passes iff `w` and `t = K·H/8` are even (`surface_ideal_even_middle_iff`). The
  `(3, 18)`, `(5, 55)` and `(7, 63)` targets fail. This is the theorem itself: no surface of odd class `wθ₂` exists there.
- All 132 characters that twists, transforms and shifts reach from the `Δ = 3` bundle within height 200 fail (receipt §5).

The previous record's next step, a `(3, 18)` Weil divisor on a nodal cubic theta divisor, is closed on the very general
fourfold. The order-three turn already could not close (`3k ≠ 8`). Now its first orbit is excluded outright. The field
`ℚ(√−3)` is not lost: `x² + 3` (`Δ = 12`) passes.

## 5. At i: the eigen-bundle sits in degree two

Let `E` be rank two with `c₁ = 0` and `c₂ = Θ²`, the `2 cos Θ` character, on a simple fourfold. Then `H⁰(E ⊗ P) = 0` for
every `P ∈ Pic⁰`. Suppose a section `s` of `E ⊗ P` existed. Strip its divisorial part `D ≡ nΘ`, `n ≥ 0`. The residual
zero scheme `Z` is non-empty, since `c₂(E(−D)) = (1 + n²)Θ² ≠ 0`, and it is a local complete intersection with
`ω_Z = O(−2D)|_Z`.

- If `n = 0`, `Z` is Gorenstein with trivial dualizing sheaf. A normal one resolves to a K3 or abelian surface, or to a
  surface with anti-effective canonical class. A non-normal or reducible one has anti-effective canonical class on its
  normalization.
- If `n > 0`, the canonical class is anti-ample.

In every case the surface is K3 (no map to an abelian variety, since `q = 0`), abelian (its image would be an abelian
subvariety), or ruled (its image is a curve). None of these sits as a surface in a simple fourfold. Since `E^∨ ≅ E`,
Serre duality gives `H⁴ = 0`, so `χ = 2` forces `h²(E ⊗ P) ≥ 2` for every `P`. The object at `i` lives in degree two
throughout the dual torus. That is what `Φ[2]` closing asks: `Φ(E) ≅ E[−2]`, so `(−1)^*E ≅ E`.

Twists: `χ(E(mΘ)) = 2(m⁴ − 6m² + 1) = 2, −8, −14, 56` (`two_cos_twisted_euler`). Sections are first forced at `m = 3`. A
section of `E(Θ)`, if one exists, cuts a surface with `(w, χ) = (4, 24)`, `K = 2H`, `K² = 192`, `e = 96`, within
Miyaoka–Yau (receipt §6).

## 6. What survives, and the next construction

Survivors on the very general fourfold (`survivors`):

- `2 cos Θ` (`Δ = 4`, at `i`);
- the rank-two windings `Δ = 7, 8, 12, 15` (the fields `ℚ(√−7)`, `ℚ(√−2)`, `ℚ(√−3)`, `ℚ(√−15)`);
- the even surfaces `(4, 20)`, `(4, 33)` and `(6, 60)`.

`(4, 20)` shares its secant with `Δ = 7`, and the Prym `W₂` `(4, 33)` lies over `ℚ(√−15)`, the field of `Δ = 15`.

The live construction is at `i`. It is a rank-two bundle with no sections in any flat twist, its own transform up to the
shift by two, and symmetric. The Prym `W₂` and its field `ℚ(√−15)` are the even surface already in hand.

## Limits

- The input is a theorem cited at source, proofs not checked. It is for the very general fourfold only. On Jacobians, and
  on fourfolds of Weil type, odd classes exist. Markman's own route (objects on a Weil-type fourfold or on `A × Â`) is not
  touched; only the chase's route through the very general principally polarized fourfold is.
- §2 uses that the transform of an object is an object on `Â ≅ A`, and that Chern classes of a perfect complex are integral
  algebraic (from training).
- §5 treats reduced zero schemes. A non-reduced residual `Z` (a multiple structure) is not excluded by the argument as
  written.
- Passing the test is necessary, not sufficient.
