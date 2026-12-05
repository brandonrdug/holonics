# On a Jacobian of genus four the secant lines carry ideals of surfaces, curves and points, and Markman's curves are the genus-three case

[derived from standard inputs and checked in exact arithmetic; a thread of December 5, landmark 2 of the plan for the five
statements] Status: step 2d, the numerical part. Which Chern characters of ideal sheaves on a principally polarized Jacobian lie
on a secant line through `exp(λΘ)` and `exp(λ̄Θ)`? Genus three must contain Markman's object; genus four gives the candidates for
dimension eight. Receipts: `secant.py`, `secant_output.txt`.

## 1. The test

Write characters in the basis `b_j = Θ^j/j!`, `j = 0, …, g`, so that `b_i·b_l = C(i + l, i)·b_(i+l)` and `b_g` is the point. A
point `a·exp(λΘ) + ā·exp(λ̄Θ)` has coordinates `s_j = a·λ^j + ā·λ̄^j`. These are exactly the rational sequences with
`s_(j+2) = T·s_(j+1) − N·s_j`, where `T` and `N` are the trace and norm of `λ` and `T² < 4N`. Twisting by `exp(cΘ)` moves `λ` to
`λ + c`, so the field `K = ℚ(√(T² − 4N))` does not depend on the twist, and every sheaf is read twisted by `Θ`.

## 2. One pattern: `exp(Θ)·ch(O_W) = b_(g−d) + … + b_g` for `W = W_d`, `d ≤ 2`

The inputs are Poincaré's formula `[W_d] = Θ^(g−d)/(g−d)!`, Grothendieck–Riemann–Roch on an abelian variety (`td = 1`, so
`ch(O_W) = i_*(td W)`), and Macdonald's Chern classes of the symmetric square, `c(T C^(2)) = (1 + x)^(3−g)·exp(−θ/(1 + x))`.
All are cited from training. Then:

- a point gives `b_g`;
- a curve `C` gives `[C] + (1 − g)·pt`;
- `W_2 = C^(2)` gives `b_(g−2) + (2 − g)·b_(g−1) + χ(O_(C^(2)))·b_g`, with Noether's formula checked against
  `χ = 1 − g + g(g − 1)/2`.

Times `exp(Θ)` each becomes a row of ones from `b_(g−d)` to `b_g`, checked for `g = 3` to `8`. **So twisted by `Θ`, the ideal
of a disjoint union reads `s_j = 1 − #(components of dimension at least g − j)`,** corrected where components meet.

## 3. Genus three: Markman's sheaf is on the list

`I(Θ)` of `m` disjoint translates of `C` reads `(1, 1, 1 − m, 1 − m)`. The test gives `T = 0` and `N = m − 1`, so
`K = ℚ(√−(m − 1))`. With `m = d + 1` translates the field is `ℚ(√−d)`. That is the shape of Markman's `F₁ = I_(∪C_i)(Θ)` and
his group of order `(d + 1)²`, as read at source on December 5 (his exact count of translates was not checked against this).
Adding `k` points gives more entries, with `T = k/m`.

## 4. Genus four: the candidates

Two generic translates of `W_2` meet in `(Θ²/2)² = 6` points. Inclusion and exclusion count these back. A surface and a curve,
and two curves, are disjoint. Among unions of at most 3 surfaces, 39 curves and 399 points, the solutions with the fewest
components are:

| Surfaces | Curves | Points | Character | `T`, `N` | `K` |
|---|---|---|---|---|---|
| 1 | 1 | 0 | `(1, 1, 0, −1, −1)` | 1, 1 | `ℚ(√−3)` |
| 1 | 2 | 2 | `(1, 1, 0, −2, −4)` | 2, 2 | `ℚ(i)` |
| 2 | 0 | 4 | `(1, 1, −1, −1, 1)` | 0, 1 | `ℚ(i)` |
| 2 | 2 | 4 | `(1, 1, −1, −3, −1)` | 1, 2 | `ℚ(√−7)` |
| 1 | 3 | 6 | `(1, 1, 0, −3, −9)` | 3, 3 | `ℚ(√−3)` |
| 3 | 0 | 12 | `(1, 1, −2, −2, 4)` | 0, 2 | `ℚ(√−2)` |

The receipts list 14 in all. Two families stand out:

- **Markman's shape one dimension up** (`T = 0`): `d + 1` translates of `W_2`, which meet pairwise in 6 points, together with
  `2d(d + 1)` further points, over `ℚ(√−d)`. In genus three the curves carry it alone. In genus four the surfaces need points
  beside them, because the pairwise intersections leave a remainder at the top degree.
- **No points at all**: with one surface, `T = 1` curve and no points. The only entry is `W_2 ∪ C` over `ℚ(√−3)`, where `λ` is a
  primitive sixth root of unity.

Without a surface there is no solution: `s_2 = 1` forces `T − N = 1`, and then every later step is 1 as well. A curve in its
Jacobian is not enough in genus four; the secant line asks for the surface `W_2` beside it.

## 5. What it gives the landmark, and the wall

Every entry is the ideal sheaf of a reduced subscheme, so it is simple. The candidates for the dimension-eight step are therefore
the pairs (`F`, its negative translate) taken from this table. The two likeliest are `I_(W_2 ∪ C)(Θ)` over `ℚ(√−3)` and the
`T = 0` family over `ℚ(√−d)`. What is not known is the step that decides: after Orlov's equivalence carries `F₁^∨ ⊠ F₂` to
`X × X̂`, is the image semiregular after a quotient by a finite group? In Markman's genus-three case that needed the image to be
a simple reflexive sheaf, and then an injective semiregularity map, which he computed. The same computation for the first row is
the next step, and it is the wall or the way. This list was derived here. It was not checked against the second paper's section
12, which is still unread. (Answered the same day: both candidates fail Markman's kernel equality in the one direction off the Jacobian
locus, and section 12 builds from translates of `Θ`; [the record of the wall at genus four](2026-12-05_AT_GENUS_FOUR_THE_NUMBERS_PASS_ON_EVERY_SECANT_LINE_AND_THE_ABEL_JACOBI_OBJECTS_FAIL_MARKMANS_KERNEL_EQUALITY_IN_THE_ONE_DIRECTION_OFF_THE_JACOBIAN_LOCUS.md).)

## Owners

- Receipts: `2026-12-05_ON_A_JACOBIAN_OF_GENUS_FOUR_THE_SECANT_LINES_CARRY_IDEALS_OF_SURFACES_CURVES_AND_POINTS_AND_MARKMANS_CURVES_ARE_THE_GENUS_THREE_CASE_receipts/`
  (`secant.py`, `secant_output.txt`).
- Atlas: `hodge.secant-lines-on-a-genus-four-jacobian`.
- Plan: landmark 2 (step 2d) of the plan for the five statements (December 5).
