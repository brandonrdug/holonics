# A character on a secant is a chord of the twist path, and on the general fourfold the regular surfaces turn or touch while the winding one is not normal

[derived; a thread of December 5, landmark 2 of the plan for the five statements; this thread orders its own steps] Status:
Markman's secant test read as a chord of a path, the two cones that sort chords, and the surfaces that move with the general
principally polarized fourfold sorted by regularity. Lean: `HolonicsResearch/Hodge/TwistChord`. Receipt: `embedded_targets.py`
with its output. No proof of any case of the Hodge conjecture is claimed.

## 1. The chord

Write a character as `ch = Σ_j s_j Θ^j/j!`. Twisting a line bundle by `tΘ` traces the path `t ↦ exp(tΘ)`, whose moments are
`s_j = t^j`, and every line bundle is one point of it. A character on the secant through `exp(x₁Θ)` and `exp(x₂Θ)` is a chord,
two points with weights: `s_j = w₁x₁^j + w₂x₂^j`. It obeys `s_(j+2) = T s_(j+1) − N s_j` with `T = x₁ + x₂` and `N = x₁x₂`
(`chord_recurrence`), and `T² − 4N = (x₁ − x₂)²` (`chord_discriminant`). So the chord is complex exactly when its points are a
conjugate pair. Twisting by `kΘ` moves both points by `k` and keeps `T² − 4N` (`twist_keeps_discriminant`).

## 2. Two cones

**The cone on the character.** Bogomolov's inequality for a semistable torsion-free sheaf, `c₁² ≥ 2r·ch₂` against `Θ^(n−2)`,
reads `s₀s₂ − s₁² ≤ 0`. A line bundle has `s₀s₂ − s₁² = 0`: it lies on the edge (`line_bundle_on_the_edge`). For a chord,
`s₀s₂ − s₁² = w₁w₂(x₁ − x₂)²` (`chord_leading_block`). For any number of real points, `2(s₀s₂ − s₁²) = Σ w_iw_k(x_i − x_k)²`
(`many_points_leading_block`), so a direct sum of line bundles lies on or outside the cone (`positive_points_outside`).

- On a real chord, a stable sheaf needs weights of opposite signs (`bogomolov_cone_forces_a_turn`), so the chord is a turn
  around. The ideal of `Θ_a ∩ Θ_b` has weight `2` at slope `−1` and weight `−1` at slope `−2` (`koszul_ideal_chord`).
- A conjugate pair always lies inside: `s₀s₂ − s₁² = −4|a|²(Im λ)²` (`winding_chord_inside`). For the normalized Prym W₂
  object, `λ = (−7 + i√15)/4` and the leading block is `−4` (`prym_w2_leading_block`).

**The cone on the roots.** `T² − 4N` sorts the chords. A positive value means a turn (real points), zero means a touch (the
tangent: a double root), and a negative value means a winding. Bogomolov's cone admits turns and windings alike; the
secant's discriminant tells them apart.

## 3. Rule 3 for an ideal is Cohen–Macaulay

The ambient local ring at a point of the fourfold is regular of dimension four. The ideal `I_S` has a two-term free
resolution there exactly when the projective dimension of `O_S` is at most two. By Auslander–Buchsbaum, that means
`depth O_S = 2`, so `S` is Cohen–Macaulay at the point.

- At an isolated singular point the surface is regular in codimension one. There, Cohen–Macaulay is the same as normal
  (Serre's `S₂ + R₁`).
- Two smooth sheets that cross at one point are not Cohen–Macaulay: two planes in four-space meeting at a point have depth
  one (Hartshorne's example, cited from training). A surface mapped to a fourfold with a double point therefore fails rule 3
  at that point.
- Complete intersections are Cohen–Macaulay. So are codimension-two surfaces with a Hilbert–Burch resolution
  `0 → E → F → I_S → 0`, `E` a vector bundle.

## 4. An embedded surface's numbers

On an abelian fourfold the tangent bundle is trivial, so a smooth embedded surface has `[S]² = c₂(N_S) = K² − e`. Since
`[S] = wΘ²/2` and `Θ⁴ = 24`, this gives `6w² = K² − e`. Noether's formula then gives `K² = 6χ + 3w²` and `e = 6χ − 3w²`
(`embedded_numbers`).

On the secant, `9κ² = w(χ + w²)` with `κ = K·H/24`. The chord is complex exactly when `χ < 3w²` (`chord_and_hodge_index`).
Miyaoka–Yau reads `w² ≤ χ` (`miyaoka_yau_is_the_lower_end`), and equality is a ball quotient. Ball quotients are rigid, so
they fail rule 2, and the range is `w² < χ < 3w²`. Add `K·H` an even integer (Wu's formula against `H² = 12w`). The first
cases (receipt):

| `w` | `χ` | `K²` | `e` | `K·H` | `x² − Tx + N` | field |
|---|---|---|---|---|---|---|
| 3 | 18 | 135 | 81 | 72 | `x² + 3x + 3` | `ℚ(√−3)` |
| 4 | 20 | 168 | 72 | 96 | `x² + 3x + 4` | `ℚ(√−7)` |
| 4 | 33 | 246 | 150 | 112 | `x² + (7/2)x + 4` | `ℚ(√−15)` |
| 5 | 55 | 405 | 255 | 160 | `x² + 4x + 5` | `ℚ(i)` |
| 6 | 60 | 468 | 252 | 192 | `x² + 4x + 6` | `ℚ(√−2)` |
| 7 | 63 | 525 | 231 | 224 | `x² + 4x + 7` | `ℚ(√−3)` |

- The `(4, 20)` row has the numbers of the surface found through the rank-five object's transform (its numbers checked here
  as those of an embedded surface).
- The `(4, 33)` row has the class and `χ` of the Prym W₂ surface. That surface has `K² = 216` and `e = 120`, not 246 and 150,
  because it is not embedded: it contracts a curve.

## 5. The surfaces that move with the general fourfold, sorted

| Surface | Regular? | Chord of its object |
|---|---|---|
| Beauville's nets, `d = 6` (`Ξ_a ∩ Ξ_b`) | embedded (`K² − e = 24 = 6·2²`) | real, roots `−1, −2`: a turn |
| Beauville's nets, `d = 7` | embedded (`96 = 6·4²`) | tangent: a touch |
| twisted sheaves on Beauville's surfaces | embedded | complex for twists by `X`, but rank-one joins fail rule 4 |
| Prym W₂, `C̃ + C̃` | contracts `Γ ≅ C` to a point that is not normal (10 quadrics, `h⁰(2K_C) = 12`) | complex over `ℚ(√−15)`; fails rule 3 there |
| two Abel–Prym curves from two points of the Prym map's fibre | `w = 8`; 64 double points if birational | fails rule 3 at each |
| multiplied sums `u(p) + k·u(q)`, `k ≥ 2` | `w = 8k²`; `192k⁴ − 128` double points if birational | fails rule 3 at each |

(`curve_sums_have_double_points`; the fibre of the Prym map over a general fourfold is a surface, Donagi, cited from training.)

**Regularity and winding have not met in one object.** The regular surfaces' own ideals turn or touch. A winding is reached
only by a twisted sheaf on a regular surface, where the joins fail, or on a surface that is not normal, where the object
fails at that point.

The next object is a Cohen–Macaulay surface that moves with the fourfold and whose Hilbert–Burch bundle `E` is not
projectively flat, since a flat `E` gives only real chords (`projectively_flat_root_real`). If it is smooth and embedded, its
numbers are a row of §4.

## Limits

- The double point counts assume the sum maps birationally onto its image.
- The list in §5 holds the natural constructions from the double cover. It is not a classification of surfaces on the
  general fourfold.
- Rule 3 is stated for ideal sheaves; complexes of higher rank need the local test at each point.
- Bogomolov's inequality is cited from training.
