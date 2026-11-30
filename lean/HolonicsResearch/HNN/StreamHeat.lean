import Mathlib

/-!
# HNN.StreamHeat: a stream's cost under a deposit moves by its descent less its heat

[definition] A stream `X` of a deposit has, about a state, a cost whose curvature is a symmetric form `B`: `cost B x = B x x / 2` on the
state's displacement `x`. A section's deposit takes a step `s` from the state. The deposit draws its sections, so over sections the step
is a mean step `d` and a scatter `ξ j` whose sum is zero.

[proved-derived; formal-checked] What is proved (November 30).

1. **One step** (`cost_step`): `cost (x − s) − cost x = −B x s + B s s / 2`. The first term is the step along the stream's covector
   `B x`; the second is the step's own form, which no direction of the step removes.
2. **Descent less heat** (`mean_cost_step`): summed over a family of steps `d + ξ j` with `Σ ξ j = 0`, the cost's change is the mean
   step's own change, once a step, and half the scatter's form of every step: the scatter's first-order terms cancel and its
   second-order term stands. A stream at rest under a drawn deposit is therefore paid by scatter: its descent along the mean step
   equals the heat `Σ B (ξ j) (ξ j) / 2` a step, and no opposing push is needed.
3. **The read's product** (`diff_product`, `diff_product_scatter`): the form on two differences is four products, and the differences
   of two draws about one mean hold the scatter alone. The ruler `read-world-covectors` takes `q = ⟨X_g − X_g′, k_h − k_h′⟩` from
   four unlike groups of sections; its mean square is four times the trace of the two scatters' product in the step's metric.

4. **A carried step at rest** (`rest_carried`): the deposit carries its step, `q′ = (1 − a) q + a κ x + noise`, `x′ = x − q′`
   (`HNN/DepositMove`). Where the second moments `X = E[x²]`, `Y = E[x q]` (the place with the step held before it) and `Z = E[q²]`
   stand, `Y = −(a / (2 − a)) κ X` and `Z = 2 (a / (2 − a)) κ X`, whatever the noise: the held step prices on the next section at minus
   the heat `Z / 2` (in the curvature's unit), and the standing spread's power `κ X` is `(2 − a) / a` times the heat. The matrix form
   has the same two equations under a trace against any stream's curvature, since `tr(H_X X Kᵀ) = tr(H_X K X)` for `K = P H`.
5. **The spread and the drift from two reads** (`spread_and_drift`): a frozen state's descent `D + F` and its held step's fall
   `D − (a / (2 − a)) F` give `F = (2 − a)(descent − fall) / 2` and `D = (a · descent + (2 − a) · fall) / 2`.

The instance (the record of November 30): at five states of the store line no stream's mean covector cancels the arithmetic world's;
the spread read from scatter stands at 0.25 to 0.83 of the arithmetic world's descent; and at one state the frozen push reads 816 bits
a section where the state's own section lines fall by 129, which at `a = 1/8` is a spread of 644 and a drift of 172.
-/

namespace Holonics.HNN.StreamHeat

open Finset

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- [definition] A stream's cost about a state: half its curvature form on the displacement. -/
noncomputable def cost (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x : V) : ℝ := B x x / 2

/-- [proved-derived; formal-checked] **One step**: the cost at `x − s` less the cost at `x` is the step along the covector `B x`
taken off and half the step's own form added. -/
theorem cost_step (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ u v, B u v = B v u) (x s : V) :
    cost B (x - s) - cost B x = -B x s + B s s / 2 := by
  unfold cost
  simp only [map_sub, LinearMap.sub_apply]
  rw [hB s x]
  ring

/-- [proved-derived; formal-checked] **Descent less heat**: over a family of steps `d + ξ j` whose scatter sums to zero, the cost's
summed change is the mean step's own change, once a step, and half the scatter's form of every step. -/
theorem mean_cost_step {ι : Type*} (S : Finset ι) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ u v, B u v = B v u) (x d : V) (ξ : ι → V)
    (hξ : ∑ j ∈ S, ξ j = 0) :
    ∑ j ∈ S, (cost B (x - (d + ξ j)) - cost B x)
      = (S.card : ℝ) * (-B x d + B d d / 2) + ∑ j ∈ S, B (ξ j) (ξ j) / 2 := by
  have h : ∀ j ∈ S, cost B (x - (d + ξ j)) - cost B x
      = (-B x d + B d d / 2) + (-B x (ξ j) + B d (ξ j)) + B (ξ j) (ξ j) / 2 := by
    intro j _
    rw [cost_step B hB]
    simp only [map_add, LinearMap.add_apply]
    rw [hB (ξ j) d]
    ring
  have z : ∑ j ∈ S, (-B x (ξ j) + B d (ξ j)) = 0 := by
    have e : ∑ j ∈ S, (-B x (ξ j) + B d (ξ j)) = -B x (∑ j ∈ S, ξ j) + B d (∑ j ∈ S, ξ j) := by
      simp only [map_sum, sum_add_distrib, sum_neg_distrib]
    rw [e, hξ]
    simp
  rw [sum_congr rfl h, sum_add_distrib, sum_add_distrib, z, sum_const, nsmul_eq_mul]
  ring

/-- [proved-derived; formal-checked] The form on two differences is four products: what the read takes from four groups. -/
theorem diff_product (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (a a' k k' : V) :
    B (a - a') (k - k') = B a k - B a k' - B a' k + B a' k' := by
  simp only [map_sub, LinearMap.sub_apply]
  ring

/-- [proved-derived; formal-checked] Two draws about one mean differ by their scatter alone, so the read's product holds no mean. -/
theorem diff_product_scatter (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (μ ν α α' κ κ' : V) :
    B ((μ + α) - (μ + α')) ((ν + κ) - (ν + κ')) = B (α - α') (κ - κ') := by
  rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]

/-- [proved-derived; formal-checked] **A carried step at rest**: where the second moments of the place `x` and the step `q` held before
it stand under `q′ = (1 − a) q + a κ x + noise`, `x′ = x − q′` (`hY` the cross moment's balance, `hX` the place's), the cross moment is
minus `a / (2 − a)` of the spread's power `κ X` and the step's own moment twice that share. -/
theorem rest_carried {a κ X Y Z : ℝ} (ha2 : a ≠ 2)
    (hY : Y = (1 - a) * Y + a * (κ * X) - Z) (hX : Z = 2 * ((1 - a) * Y + a * (κ * X))) :
    Y = -(a / (2 - a)) * (κ * X) ∧ Z = 2 * (a / (2 - a)) * (κ * X) := by
  have h2 : (2 : ℝ) - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha2)
  have hy : (2 - a) * Y = -(a * (κ * X)) := by linear_combination hY - hX
  have hz : (2 - a) * Z = 2 * (a * (κ * X)) := by linear_combination (2 - a) * hY - a * hy
  constructor
  · calc Y = -(a * (κ * X)) / (2 - a) := by rw [eq_div_iff h2]; linear_combination hy
      _ = -(a / (2 - a)) * (κ * X) := by ring
  · calc Z = 2 * (a * (κ * X)) / (2 - a) := by rw [eq_div_iff h2]; linear_combination hz
      _ = 2 * (a / (2 - a)) * (κ * X) := by ring

/-- [proved-derived; formal-checked] **The spread and the drift from two reads**: a frozen state's descent `D + F` and its held
step's fall `D − (a / (2 − a)) F` give the spread's power `F` and the drift `D`. -/
theorem spread_and_drift {a D F descent fall : ℝ} (ha2 : a ≠ 2) (hd : descent = D + F) (hf : fall = D - a / (2 - a) * F) :
    F = (2 - a) / 2 * (descent - fall) ∧ D = (a * descent + (2 - a) * fall) / 2 := by
  have h2 : (2 : ℝ) - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha2)
  have hf' : (2 - a) * fall = (2 - a) * D - a * F := by
    have e : (2 - a) * (a / (2 - a) * F) = a * F := by
      rw [← mul_assoc, mul_div_assoc', mul_comm (2 - a) a, mul_div_assoc, div_self h2, mul_one]
    rw [hf, mul_sub, e]
  constructor
  · linear_combination (-(2 - a) / 2) * hd + (1 / 2) * hf'
  · linear_combination (-a / 2) * hd - (1 / 2) * hf'

end Holonics.HNN.StreamHeat
