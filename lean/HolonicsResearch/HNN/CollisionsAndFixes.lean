import Mathlib.Tactic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Group.AddChar
import Mathlib.Data.ZMod.Basic

/-!
# A reading is an inelastic collision, a deposit is the mass it leaves, the arena is a propagating population, and a
# triad is an affine frame of three clocks

The mechanics behind four words the level-zero build used loosely (record of December 6), each as an identity at its
consumer.

* **Read.** A receiver of mass `M` at `v` meets a reading of mass `m` at `y` and both stick at the barycentre
  (`meet_share`, `momentum_kept`); the collision releases the heat `M m/(M + m)·(y − v)²` (`collision_heat`, twice the
  kinetic loss). Unit readings in sequence release heats that sum to the least-squares residual with the opening as
  prior (`reader_invariant`, `heat_is_least_squares`): the parallel-axis step `parallel_axis_step` carries it. The
  masses telescope (`mass_telescopes`).
* **Deposit.** A count `+1` on a site of total `N` is the same collision on the simplex (`count_is_meet`). Laplace's
  sequential code splits into the mixing heat (the multinomial) and the crystal's naming cost (the composition count):
  `laplace_two_part`. A leak `λ` per arrival holds the mass at `1/(1 − λ)` and the gain at `1 − λ` (`leak_steady`,
  `leak_gain`, `leak_mass`).
* **Walkers combined without a mean.** Blocks stepped from one shared start fuse by adding masses and charges with the
  start counted once (`start_counted_once`); the fused step weighs each block's step by its own mass over the whole
  (`fused_step`), so it runs from the mean (light store) to the sum (heavy store): witness `fusion_between_mean_and_sum`.
* **Arena.** A medium of transmission `x` answers a tension by the resolvent; its first `n` hops leave `x^n`
  (`medium_truncated`).
* **Triad.** Weighted squared ranges expand about the barycentre (`weighted_ranges`); with weights of total zero they
  are affine, which is why trilateration is linear (`zero_total_is_affine`), and about the barycentre they keep the
  moment of inertia (`leibniz`). Coprime clocks locate a place by barycentric weights that sum to one modulo the product
  (`crt_frame`). The per-leg gains drop out of a closed triple product (`closed_triple_drops_leg_gains`, the closure
  phase), and a common shift drops out of the bispectrum (`bispectrum_shift`). A digit sum closes with its carry as the
  winding (`junction_closes`).
* **Algebraic cycles.** The second Hankel determinant of a weighted root measure is its moment of inertia
  (`hankel_two_is_inertia`), so the Bogomolov discriminant is minus the rank times the Chern roots' inertia
  (`bogomolov_is_inertia`); the third, on three anchors, is the product of weights times the squared Vandermonde
  (`hankel_three_anchors`), and twisting (a common shift of the roots, a clock bias) leaves the second unchanged
  (`twist_keeps_hankel_two`).

All statements are [proved-derived; formal-checked] unless marked; the physical readings are the record's.
-/

namespace Holonics.HNN.CollisionsAndFixes

open Finset

/-! ## Read: the inelastic collision -/

section Collision

variable {K : Type*} [Field K]

/-- The barycentre of mass `M` at `v` and mass `m` at `y`. -/
def meet (M v m y : K) : K := (M * v + m * y) / (M + m)

/-- The receiver moves toward the reading by the barycentric share `m/(M + m)` of the slip. -/
theorem meet_share {M v m y : K} (h : M + m ≠ 0) : meet M v m y - v = m / (M + m) * (y - v) := by
  unfold meet; field_simp; ring

/-- Momentum is kept. -/
theorem momentum_kept {M v m y : K} (h : M + m ≠ 0) : (M + m) * meet M v m y = M * v + m * y := by
  unfold meet; field_simp

/-- The heat of the collision (twice the kinetic loss): the reduced mass times the squared slip. -/
theorem collision_heat {M v m y : K} (h : M + m ≠ 0) :
    M * v ^ 2 + m * y ^ 2 - (M + m) * meet M v m y ^ 2 = M * m / (M + m) * (y - v) ^ 2 := by
  unfold meet; field_simp; ring

/-- The parallel-axis step: the heat released plus the moved receiver's spring about any `w` equals the old spring plus
the reading's. -/
theorem parallel_axis_step {M v y w : K} (h : M + 1 ≠ 0) :
    (M + 1) * (w - meet M v 1 y) ^ 2 + M / (M + 1) * (y - v) ^ 2 = M * (w - v) ^ 2 + (y - w) ^ 2 := by
  unfold meet; field_simp; ring

end Collision

/-- A receiver: its mass, its place and the heat it has released (twice the kinetic loss). -/
structure Reader where
  mass : ℚ
  pos : ℚ
  heat : ℚ

/-- One reading of unit mass. -/
def Reader.read (r : Reader) (y : ℚ) : Reader :=
  ⟨r.mass + 1, meet r.mass r.pos 1 y, r.heat + r.mass / (r.mass + 1) * (y - r.pos) ^ 2⟩

/-- Readings in sequence. -/
def Reader.readAll : Reader → List ℚ → Reader
  | r, [] => r
  | r, y :: ys => (r.read y).readAll ys

theorem readAll_mass (ys : List ℚ) : ∀ r : Reader, (r.readAll ys).mass = r.mass + ys.length := by
  induction ys with
  | nil => intro r; simp [Reader.readAll]
  | cons y ys ih => intro r; simp only [Reader.readAll, ih, Reader.read, List.length_cons]; push_cast; ring

/-- The heat telescopes: for every `w`, released heat plus the final spring equals the opening spring plus the readings'
squared distances to `w`. -/
theorem reader_invariant (w : ℚ) (ys : List ℚ) :
    ∀ r : Reader, 0 < r.mass →
      (r.readAll ys).heat + (r.readAll ys).mass * (w - (r.readAll ys).pos) ^ 2
        = r.heat + r.mass * (w - r.pos) ^ 2 + (ys.map fun y => (y - w) ^ 2).sum := by
  induction ys with
  | nil => intro r _; simp [Reader.readAll]
  | cons y ys ih =>
    intro r hr
    have hr' : 0 < (r.read y).mass := by simp only [Reader.read]; linarith
    simp only [Reader.readAll]
    rw [ih (r.read y) hr']
    have hstep := parallel_axis_step (M := r.mass) (v := r.pos) (y := y) (w := w) (by linarith)
    simp only [Reader.read, List.map_cons, List.sum_cons]
    linarith

/-- The heat a run of unit readings releases is the least-squares residual with the opening as prior: no `w` does
better, and the final place does as well. -/
theorem heat_is_least_squares (ys : List ℚ) (r : Reader) (hr : 0 < r.mass) (w : ℚ) :
    (r.readAll ys).heat ≤ r.heat + r.mass * (w - r.pos) ^ 2 + (ys.map fun y => (y - w) ^ 2).sum ∧
    (r.readAll ys).heat = r.heat + r.mass * ((r.readAll ys).pos - r.pos) ^ 2
      + (ys.map fun y => (y - (r.readAll ys).pos) ^ 2).sum := by
  have hm : 0 ≤ (r.readAll ys).mass := by rw [readAll_mass]; positivity
  refine ⟨?_, ?_⟩
  · have := reader_invariant w ys r hr
    nlinarith [mul_nonneg hm (sq_nonneg (w - (r.readAll ys).pos))]
  · have := reader_invariant (r.readAll ys).pos ys r hr
    simpa using this

/-- The masses telescope: `∏ (M₀ + t + 1)/(M₀ + t) = (M₀ + n)/M₀`; the code's second part is the log of this ratio. -/
theorem mass_telescopes {M₀ : ℚ} (h : 0 < M₀) (n : ℕ) :
    ∏ t ∈ range n, (M₀ + t + 1) / (M₀ + t) = (M₀ + n) / M₀ := by
  induction n with
  | zero => simp [h.ne']
  | succ n ih =>
    rw [prod_range_succ, ih]
    have : (0 : ℚ) < M₀ + n := by positivity
    push_cast; field_simp; ring

/-! ## Deposit: the count is the collision on the simplex; the crystal's two-part code; the leak -/

/-- A count `+1` (indicator `δ`) on a site of total `N` moves its share to the barycentre of the old share (mass `N`)
and the arrival (mass one). -/
theorem count_is_meet {N n δ : ℚ} (hN : N ≠ 0) (hN1 : N + 1 ≠ 0) : (n + δ) / (N + 1) = meet N (n / N) 1 δ := by
  unfold meet; field_simp

/-- Laplace's code splits in two: the sequence's denominator `(N + k)!/k!` over the numerators `∏ nᵢ!` is the
multinomial (the mixing heat) times the number of count vectors `C(N + k, k)` (the crystal's naming cost), for `k + 1`
residues. -/
theorem laplace_two_part {ι : Type*} (s : Finset ι) (n : ι → ℕ) (k : ℕ) :
    (∏ i ∈ s, (n i).factorial) * (Nat.multinomial s n * (∑ i ∈ s, n i + k).choose k) * k.factorial
      = (∑ i ∈ s, n i + k).factorial := by
  have h1 := Nat.multinomial_spec s n
  have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k (∑ i ∈ s, n i))
  rw [Nat.add_sub_cancel] at h2
  calc (∏ i ∈ s, (n i).factorial) * (Nat.multinomial s n * (∑ i ∈ s, n i + k).choose k) * k.factorial
      = ((∏ i ∈ s, (n i).factorial) * Nat.multinomial s n) * ((∑ i ∈ s, n i + k).choose k * k.factorial) := by ring
    _ = (∑ i ∈ s, n i).factorial * ((∑ i ∈ s, n i + k).choose k * k.factorial) := by rw [h1]
    _ = (∑ i ∈ s, n i + k).factorial := by rw [← h2]; ring

/-- A leak `λ` per arrival: mass `M ↦ λM + 1` holds at `1/(1 − λ)`. -/
theorem leak_steady {lam : ℚ} (h : lam ≠ 1) : lam * (1 / (1 - lam)) + 1 = 1 / (1 - lam) := by
  have : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  field_simp; ring

/-- At the held mass the gain is `1 − λ`: the leak is the store's temperature. -/
theorem leak_gain {lam : ℚ} (h : lam ≠ 1) : 1 / (lam * (1 / (1 - lam)) + 1) = 1 - lam := by
  rw [leak_steady h]; have : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm h); field_simp

/-- The mass after `n` leaky arrivals from `M₀`. -/
theorem leak_mass {lam : ℚ} (h : lam ≠ 1) (M₀ : ℚ) (n : ℕ) :
    Nat.iterate (fun M => lam * M + 1) n M₀ = lam ^ n * M₀ + (1 - lam ^ n) / (1 - lam) := by
  have hl : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]; field_simp; ring

/-! ## Walkers combined without a mean -/

section Fusion

variable {K : Type*} [Field K] {ι : Type*}

/-- Blocks that each start from the shared `(G₀, P₀)` and add their own `(gᵦ, pᵦ)`: summing their states and removing the
start `|s| − 1` times keeps the start once. Masses and charges are both of this form. -/
theorem start_counted_once (s : Finset ι) (G₀ : K) (g : ι → K) :
    ∑ b ∈ s, (G₀ + g b) - ((s.card : K) - 1) * G₀ = G₀ + ∑ b ∈ s, g b := by
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]; ring

/-- Each block's own step from the shared start `θ₀` (mass `G₀`) with its evidence `gᵦ` at `yᵦ` is
`Δᵦ = gᵦ(yᵦ − θ₀)/(G₀ + gᵦ)`; the fused state (masses and charges added, the start once) moves by the blocks' steps each
weighed by its own mass over the whole. -/
theorem fused_step (s : Finset ι) (G₀ θ₀ : K) (g y : ι → K) (hb : ∀ b ∈ s, G₀ + g b ≠ 0)
    (hG : G₀ + ∑ b ∈ s, g b ≠ 0) :
    (G₀ * θ₀ + ∑ b ∈ s, g b * y b) / (G₀ + ∑ b ∈ s, g b) - θ₀
      = (∑ b ∈ s, (G₀ + g b) * (g b * (y b - θ₀) / (G₀ + g b))) / (G₀ + ∑ b ∈ s, g b) := by
  have hterm : ∑ b ∈ s, (G₀ + g b) * (g b * (y b - θ₀) / (G₀ + g b)) = ∑ b ∈ s, g b * (y b - θ₀) :=
    sum_congr rfl fun b hbs => by field_simp [hb b hbs]
  rw [hterm, eq_div_iff hG, sub_mul, div_mul_cancel₀ _ hG]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  ring

/-- Witness: shared start of mass one at zero, two blocks each of mass one reading one. Each block steps `1/2`; their
mean is `1/2`, their sum `1`, and the fused step `2/3` lies between. -/
theorem fusion_between_mean_and_sum :
    let step : ℚ := 1 * (1 - 0) / (1 + 1)
    let fused : ℚ := (1 * 0 + (1 * 1 + 1 * 1)) / (1 + (1 + 1)) - 0
    step = 1 / 2 ∧ (step + step) / 2 = 1 / 2 ∧ step + step = 1 ∧ fused = 2 / 3 := by
  norm_num

end Fusion

/-! ## Arena: the medium answers by the resolvent -/

/-- `n` hops of a medium of transmission `x` (any ring: a contact matrix included) leave `xⁿ`:
`(1 − x)(1 + x + ⋯ + xⁿ⁻¹) = 1 − xⁿ`. -/
theorem medium_truncated {R : Type*} [Ring R] (x : R) (n : ℕ) :
    (1 - x) * ∑ i ∈ range n, x ^ i = 1 - x ^ n :=
  mul_neg_geom_sum x n

/-! ## Triad: barycentric frames, trilateration, coprime clocks, closure -/

section Frames

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}

/-- Weighted squared ranges from `z` to anchors `aᵢ`. -/
theorem weighted_ranges (s : Finset ι) (w : ι → ℝ) (a : ι → E) (z : E) :
    ∑ i ∈ s, w i * ‖z - a i‖ ^ 2
      = (∑ i ∈ s, w i) * ‖z‖ ^ 2 - 2 * inner ℝ z (∑ i ∈ s, w i • a i) + ∑ i ∈ s, w i * ‖a i‖ ^ 2 := by
  simp_rw [norm_sub_sq_real, inner_sum, inner_smul_right, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib,
    ← sum_mul, mul_sum]
  congr 1; congr 1; exact sum_congr rfl fun i _ => by ring

/-- Weights of total zero make the squared ranges affine in `z`: two clocks' difference, or three anchors' two
differences, give linear equations (trilateration). -/
theorem zero_total_is_affine (s : Finset ι) (w : ι → ℝ) (a : ι → E) (hw : ∑ i ∈ s, w i = 0) (z : E) :
    ∑ i ∈ s, w i * ‖z - a i‖ ^ 2 = -2 * inner ℝ z (∑ i ∈ s, w i • a i) + ∑ i ∈ s, w i * ‖a i‖ ^ 2 := by
  rw [weighted_ranges, hw]; ring

/-- Leibniz: about the barycentre `c` (`W c = Σ wᵢ aᵢ`) the weighted squared ranges split into the frame's own moment and
the total weight times the squared distance to `c`. Signed weights are allowed. -/
theorem leibniz (s : Finset ι) (w : ι → ℝ) (a : ι → E) (c x : E)
    (hc : (∑ i ∈ s, w i) • c = ∑ i ∈ s, w i • a i) :
    ∑ i ∈ s, w i * ‖x - a i‖ ^ 2 = ∑ i ∈ s, w i * ‖c - a i‖ ^ 2 + (∑ i ∈ s, w i) * ‖x - c‖ ^ 2 := by
  rw [weighted_ranges, weighted_ranges, ← hc, inner_smul_right, inner_smul_right, norm_sub_sq_real,
    real_inner_self_eq_norm_sq]
  ring

end Frames

set_option maxRecDepth 100000 in
/-- Three coprime clocks of periods 5, 7, 9 locate every place modulo 315 by the barycentric weights 126, 225, 280: each
is one on its own clock and zero on the others, and they sum to one modulo 315. -/
theorem crt_frame :
    126 % 5 = 1 ∧ 126 % 7 = 0 ∧ 126 % 9 = 0 ∧ 225 % 5 = 0 ∧ 225 % 7 = 1 ∧ 225 % 9 = 0 ∧
    280 % 5 = 0 ∧ 280 % 7 = 0 ∧ 280 % 9 = 1 ∧ (126 + 225 + 280) % 315 = 1 ∧
    ∀ x : Fin 315, (126 * (x.val % 5) + 225 * (x.val % 7) + 280 * (x.val % 9)) % 315 = x.val := by
  decide

/-- The closure phase: each leg's gain enters one reading and the conjugate of another, so a closed triple product drops
every gain of unit modulus. Any commutative ring, `hᵢ` playing the conjugate. -/
theorem closed_triple_drops_leg_gains {R : Type*} [CommRing R] (g₁ g₂ g₃ h₁ h₂ h₃ V₁₂ V₂₃ V₃₁ : R)
    (e₁ : g₁ * h₁ = 1) (e₂ : g₂ * h₂ = 1) (e₃ : g₃ * h₃ = 1) :
    (g₁ * h₂ * V₁₂) * (g₂ * h₃ * V₂₃) * (g₃ * h₁ * V₃₁) = V₁₂ * V₂₃ * V₃₁ := by
  calc (g₁ * h₂ * V₁₂) * (g₂ * h₃ * V₂₃) * (g₃ * h₁ * V₃₁)
      = (g₁ * h₁) * (g₂ * h₂) * (g₃ * h₃) * (V₁₂ * V₂₃ * V₃₁) := by ring
    _ = V₁₂ * V₂₃ * V₃₁ := by rw [e₁, e₂, e₃]; ring

/-- The bispectrum keeps no trace of a common shift `s`: the three phases of a closed triad of harmonics sum to zero. -/
theorem bispectrum_shift {n : ℕ} {R : Type*} [CommMonoid R] (ψ : AddChar (ZMod n) R) (k₁ k₂ s : ZMod n) :
    ψ (k₁ * s) * ψ (k₂ * s) * ψ (-(k₁ + k₂) * s) = 1 := by
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  have : k₁ * s + k₂ * s + -(k₁ + k₂) * s = 0 := by ring
  rw [this, AddChar.map_zero_eq_one]

/-- The junction of a column: two digits and the carry leg close on the written digit plus ten times the carry out, and
the carry out (the winding of the closure) is zero or one. -/
theorem junction_closes :
    ∀ a b : Fin 10, ∀ c : Fin 2,
      (a.val + b.val + c.val) % 10 + 10 * ((a.val + b.val + c.val) / 10) = a.val + b.val + c.val ∧
      (a.val + b.val + c.val) / 10 ≤ 1 := by
  decide

/-! ## Algebraic cycles: the Chern roots' inertia, three anchors, and twist as a clock bias -/

section Cycles

variable {K : Type*} [Field K] {ι : Type*}

/-- The second Hankel determinant of a weighted root measure (`s_k = Σ wᵢ xᵢᵏ`) is its moment of inertia:
`2(s₀ s₂ − s₁²) = Σᵢ Σⱼ wᵢ wⱼ (xᵢ − xⱼ)²`. -/
theorem hankel_two_is_inertia (s : Finset ι) (w x : ι → K) :
    2 * ((∑ i ∈ s, w i) * (∑ i ∈ s, w i * x i ^ 2) - (∑ i ∈ s, w i * x i) ^ 2)
      = ∑ i ∈ s, ∑ j ∈ s, w i * w j * (x i - x j) ^ 2 := by
  have e : ∀ i j, w i * w j * (x i - x j) ^ 2
      = (w i * x i ^ 2) * w j + w i * (w j * x j ^ 2) - (2 * (w i * x i)) * (w j * x j) := by
    intro i j; ring
  have h1 : (∑ i ∈ s, w i * x i ^ 2) * (∑ j ∈ s, w j) = ∑ i ∈ s, ∑ j ∈ s, (w i * x i ^ 2) * w j := by
    rw [sum_mul_sum]
  have h2 : (∑ i ∈ s, w i) * (∑ j ∈ s, w j * x j ^ 2) = ∑ i ∈ s, ∑ j ∈ s, w i * (w j * x j ^ 2) := by
    rw [sum_mul_sum]
  have h3 : (∑ i ∈ s, 2 * (w i * x i)) * (∑ j ∈ s, w j * x j)
      = ∑ i ∈ s, ∑ j ∈ s, (2 * (w i * x i)) * (w j * x j) := by
    rw [sum_mul_sum]
  have h4 : ∑ i ∈ s, 2 * (w i * x i) = 2 * ∑ i ∈ s, w i * x i := (mul_sum _ _ _).symm
  simp only [e, sum_sub_distrib, sum_add_distrib]
  rw [← h1, ← h2, ← h3, h4]
  ring

/-- The Bogomolov discriminant of rank `r` with roots `xᵢ` (`c₁ = Σ xᵢ`, `c₂ = (c₁² − Σ xᵢ²)/2`) is minus half the
roots' pairwise inertia: `2 r c₂ − (r − 1) c₁² = −½ Σᵢ Σⱼ (xᵢ − xⱼ)²`. -/
theorem bogomolov_is_inertia [CharZero K] (s : Finset ι) (x : ι → K) :
    let r : K := s.card
    let c₁ := ∑ i ∈ s, x i
    let c₂ := (c₁ ^ 2 - ∑ i ∈ s, x i ^ 2) / 2
    2 * r * c₂ - (r - 1) * c₁ ^ 2 = -(∑ i ∈ s, ∑ j ∈ s, (x i - x j) ^ 2) / 2 := by
  intro r c₁ c₂
  have h := hankel_two_is_inertia s (fun _ => (1 : K)) x
  simp only [one_mul, mul_one, sum_const, nsmul_eq_mul] at h
  simp only [r, c₁, c₂]
  linear_combination (-1 / 2 : K) * h

/-- Three anchors: the third Hankel determinant of `s_k = w₁x₁ᵏ + w₂x₂ᵏ + w₃x₃ᵏ` is `w₁w₂w₃` times the squared
Vandermonde. It vanishes on every secant (two anchors) and is the triangulation test off them. -/
theorem hankel_three_anchors {R : Type*} [CommRing R] (w₁ w₂ w₃ x₁ x₂ x₃ : R) :
    let s : ℕ → R := fun k => w₁ * x₁ ^ k + w₂ * x₂ ^ k + w₃ * x₃ ^ k
    s 0 * (s 2 * s 4 - s 3 * s 3) - s 1 * (s 1 * s 4 - s 3 * s 2) + s 2 * (s 1 * s 3 - s 2 * s 2)
      = w₁ * w₂ * w₃ * ((x₁ - x₂) * (x₁ - x₃) * (x₂ - x₃)) ^ 2 := by
  intro s; simp only [s]; ring

/-- Twisting by `k` shifts every root by `k` (a common clock bias): `s₁ ↦ s₁ + k s₀`, `s₂ ↦ s₂ + 2k s₁ + k² s₀`, and the
second Hankel determinant does not move. -/
theorem twist_keeps_hankel_two {R : Type*} [CommRing R] (s₀ s₁ s₂ k : R) :
    s₀ * (s₂ + 2 * k * s₁ + k ^ 2 * s₀) - (s₁ + k * s₀) ^ 2 = s₀ * s₂ - s₁ ^ 2 := by
  ring

end Cycles

/-! ## The step a block takes, so that fusing blocks is one walker -/

section OneWalker

variable {R : Type*} [CommRing R]

/-- A store's mass, or its charge, on the shared clock: each tick it leaks by `λ` and takes that tick's readings. -/
def onClock (lam s₀ : R) (r : ℕ → R) : ℕ → R
  | 0 => s₀
  | T + 1 => lam * onClock lam s₀ r T + r T

/-- Fusing blocks (their states summed, the start counted once at its leaked weight) is one walker reading every block's
arrivals at their ticks. Mass and charge each obey it; the place is charge over mass. -/
theorem fused_blocks_are_one_walker {ι : Type*} (s : Finset ι) (lam s₀ : R) (r : ι → ℕ → R) (T : ℕ) :
    ∑ b ∈ s, onClock lam s₀ (r b) T - ((s.card : R) - 1) * (lam ^ T * s₀)
      = onClock lam s₀ (fun t => ∑ b ∈ s, r b t) T := by
  induction T with
  | zero => simp only [onClock, pow_zero, one_mul, sum_const, nsmul_eq_mul]; ring
  | succ T ih =>
    simp only [onClock]
    rw [sum_add_distrib, ← mul_sum, ← ih]
    ring

end OneWalker

/-- The reading in place form: with the receipt read at the current place, `g = m(θ − y)`, the collision moves the place by
`−g/(λM + m)` and the mass becomes `λM + m`; the charge `Mθ` leaks with the mass, so a leak moves no place. -/
theorem step_is_receipt_over_mass {K : Type*} [Field K] {lam M m θ y : K} (h : lam * M + m ≠ 0) :
    (lam * (M * θ) + m * y) / (lam * M + m) = θ - m * (θ - y) / (lam * M + m) := by
  field_simp; ring

/-- A store with no mass jumps to the reading's own target: an opening mass is required. -/
theorem massless_store_jumps {K : Type*} [Field K] {lam θ m y : K} (h : m ≠ 0) :
    (lam * (0 * θ) + m * y) / (lam * 0 + m) = y := by
  simp only [zero_mul, mul_zero, zero_add]; field_simp

end Holonics.HNN.CollisionsAndFixes
