import HolonicsResearch.Hodge.SecantKernel

/-!
# A character on a complex secant line is no sum of two semihomogeneous characters along Θ

[proved-standard] Source: the derivation of December 12 (its Hodge section: test the tree's live objects at a CM point of the
Weil locus) and the record of December 5 on even classes (the live object at `i`, the character `2 cos Θ`). A semihomogeneous
bundle whose class is along `Θ` has the character `r · exp((c / r) Θ)`, the sequence `s k = r · (c / r) ^ k` in the basis
`Θ^k / k!`. Its semiregularity map is a cup product with `c / r · Θ`. This file proves that no sum of two such characters lies
on an imaginary quadratic secant line (`T² < 4N`) unless it is nought. So the object at `i`, whose character `2 cos Θ` lies
on the secant with trace `0` and norm `1`, is no sum of two semihomogeneous bundles along `Θ`, and a key for its class at a CM
point has to be found off that family before its semiregularity map can be computed.

What is proved.

1. **The quadratic is positive** (`secant_quadratic_pos`): where `T² < 4N`, `z² − T z + N > 0` for every rational `z`.
2. **A split character on the line is nought** (`split_is_nought`): if `s k = x a^k + y b^k` and `s` satisfies the secant
   recursion with `T² < 4N`, then `s₀ = s₁ = 0`.
3. **The object at `i` is not split** (`two_cos_not_split`): the character `(2, 0, −2, 0, 2, …)` satisfies the recursion with
   trace `0` and norm `1`, and is no sum `x a^k + y b^k`.

Limits: nothing here constructs the object at `i` or computes a semiregularity map; it rules out one family of keys. The
characters are rational and along `Θ` only.

Consumers: atlas `hodge.secant-character-is-no-split-pair`.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace HolonicsResearch.Hodge.SecantNotSplit

open HolonicsResearch.Hodge.SecantKernel

/-- Where `T² < 4N`, the secant's quadratic is positive at every rational point. -/
theorem secant_quadratic_pos {T N : ℚ} (hd : T ^ 2 < 4 * N) (z : ℚ) : 0 < z ^ 2 - T * z + N := by
  nlinarith [sq_nonneg (2 * z - T)]

/-- A sum of two exponentials on an imaginary quadratic secant line is nought. -/
theorem split_is_nought {s : ℕ → ℚ} {T N a b x y : ℚ} (hs : Secant s T N) (hd : T ^ 2 < 4 * N)
    (h : ∀ k, s k = x * a ^ k + y * b ^ k) : s 0 = 0 ∧ s 1 = 0 := by
  have pa := secant_quadratic_pos hd a
  have pb := secant_quadratic_pos hd b
  have e0 : x * (a ^ 2 - T * a + N) + y * (b ^ 2 - T * b + N) = 0 := by
    have := hs 0
    rw [h 2, h 1, h 0] at this
    linear_combination this
  have e1 : x * a * (a ^ 2 - T * a + N) + y * b * (b ^ 2 - T * b + N) = 0 := by
    have := hs 1
    rw [h 3, h 2, h 1] at this
    linear_combination this
  have hx : x * (b - a) * (a ^ 2 - T * a + N) = 0 := by linear_combination b * e0 - e1
  have hy : y * (a - b) * (b ^ 2 - T * b + N) = 0 := by linear_combination a * e0 - e1
  by_cases hab : a = b
  · subst hab
    have hxy : (x + y) * (a ^ 2 - T * a + N) = 0 := by linear_combination e0
    have : x + y = 0 := by
      rcases mul_eq_zero.mp hxy with h' | h'
      · exact h'
      · exact absurd h' (ne_of_gt pa)
    constructor
    · rw [h 0]; linear_combination this
    · rw [h 1]; linear_combination a * this
  · have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
    have x0 : x = 0 := by
      rcases mul_eq_zero.mp hx with h' | h'
      · rcases mul_eq_zero.mp h' with h'' | h''
        · exact h''
        · exact absurd h'' hba
      · exact absurd h' (ne_of_gt pa)
    have y0 : y = 0 := by
      rcases mul_eq_zero.mp hy with h' | h'
      · rcases mul_eq_zero.mp h' with h'' | h''
        · exact h''
        · exact absurd h'' hab'
      · exact absurd h' (ne_of_gt pb)
    constructor
    · rw [h 0, x0, y0]; ring
    · rw [h 1, x0, y0]; ring

/-- The character `2 cos Θ`: `2, 0, −2, 0, 2, …`. -/
def twoCos (k : ℕ) : ℚ := if k % 2 = 1 then 0 else if k % 4 = 0 then 2 else -2

/-- `2 cos Θ` lies on the secant line with trace `0` and norm `1`. -/
theorem twoCos_secant : Secant twoCos 0 1 := by
  intro k
  have h4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases h4 with h | h | h | h
  · have a : k % 2 = 0 := by omega
    have b : (k + 2) % 2 = 0 := by omega
    have c : (k + 2) % 4 = 2 := by omega
    simp [twoCos, a, b, c, h]
  · have a : k % 2 = 1 := by omega
    have b : (k + 2) % 2 = 1 := by omega
    simp [twoCos, a, b]
  · have a : k % 2 = 0 := by omega
    have b : (k + 2) % 2 = 0 := by omega
    have c : (k + 2) % 4 = 0 := by omega
    simp [twoCos, a, b, c, h]
  · have a : k % 2 = 1 := by omega
    have b : (k + 2) % 2 = 1 := by omega
    simp [twoCos, a, b]

/-- The object at `i` is no sum of two semihomogeneous characters along `Θ`. -/
theorem two_cos_not_split (a b x y : ℚ) : ¬ ∀ k, twoCos k = x * a ^ k + y * b ^ k := by
  intro h
  have := (split_is_nought twoCos_secant (by norm_num) h).1
  simp [twoCos] at this

end HolonicsResearch.Hodge.SecantNotSplit
