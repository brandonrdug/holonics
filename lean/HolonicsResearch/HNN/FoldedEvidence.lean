import HolonicsResearch.HNN.JointEvidence

/-!
# Which distinctions survive aggregation?

Measure how much evidence in one direction is met by a deficit
in the other before discarding the orientation. This also measures
the gain of a binary decision upon refinement.
-/

namespace Holonics.FoldedEvidence

open Finset
variable {I J K : Type*} [Fintype I] [Fintype J]

section TwoSided
variable (u v : I → ℕ)

def extra := ∑ i, (u i - v i)

theorem balance : extra u v + ∑ i, v i = extra v u + ∑ i, u i := by
  unfold extra
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by omega

/-- The populations can be cross products of counts. -/
theorem refinement : extra u v =
    ((∑ i, u i) - ∑ i, v i) + min (extra u v) (extra v u) := by
  have := balance u v
  omega

theorem positive : 0 < extra u v ↔ ∃ i, v i < u i := by
  constructor
  · intro h
    by_contra! he
    have hz : extra u v = 0 := sum_eq_zero fun i _ => Nat.sub_eq_zero_of_le (he i)
    omega
  · rintro ⟨i,hi⟩
    exact lt_of_lt_of_le (Nat.sub_pos_of_lt hi)
      (single_le_sum (f:=fun j => u j - v j) (fun _ _ => Nat.zero_le _) (mem_univ i))

theorem split_iff :
    (∑ i, u i) - (∑ i, v i) < extra u v ↔
      (∃ i, v i < u i) ∧ ∃ j, u j < v j := by
  rw [← positive,← positive]
  have := refinement u v
  omega

/-- An exact tie is neither necessary nor sufficient for a gain. -/
theorem boundary :
    let a : Bool → ℕ := fun i => if i then 3 else 0
    let b : Bool → ℕ := fun i => if i then 0 else 1
    (∑ i, a i) ≠ (∑ i, b i) ∧ (∑ i, a i) - (∑ i, b i) < extra a b ∧
    extra a a = 0 := by decide

end TwoSided

section Folding
noncomputable section
variable [DecidableEq J] [DecidableEq K]

def fold (π : I → J) (m : I → ℝ) (j : J) := ∑ i, if π i = j then m i else 0

theorem sum_fold (π : I → J) (m : I → ℝ) :
    ∑ j, fold π m j = ∑ i, m i := by
  unfold fold
  rw [sum_comm]
  simp

theorem inside (π : I → J) (m : I → ℝ) (f : J → ℝ) :
    ∑ i, m i * f (π i) = ∑ j, fold π m j * f j := by
  simp only [fold,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun j i => if π i = j then m i * f j else 0)]
  simp

theorem tower (π : I → J) (σ : J → K) (m : I → ℝ) :
    fold σ (fold π m) = fold (σ ∘ π) m := by
  funext k
  simpa [fold, mul_ite] using (inside π m (fun j => if σ j = k then 1 else 0)).symm

/-- A coarse likelihood ratio uses the same ground population
as the fine one. An empty fibre carries zero mass. -/
def ratio (π : I → J) (b r : I → ℝ) (j : J) :=
  fold π (fun i => b i * r i) j / fold π b j

omit [Fintype J] in
theorem transport (π : I → J) (b r : I → ℝ) (hb : ∀ i, 0 ≤ b i) (j : J) :
    fold π b j * ratio π b r j = fold π (fun i => b i * r i) j := by
  by_cases h : fold π b j = 0
  · have hz := (sum_eq_zero_iff_of_nonneg
      (s:=univ) (f:=fun i => if π i = j then b i else 0)
      (fun i _ => by split; exact hb i; exact le_rfl)).mp h
    rw [h,zero_mul]
    symm
    apply sum_eq_zero
    intro i hi
    by_cases he : π i = j
    · have h0 : b i = 0 := by simpa [he] using hz i hi
      simp [he,h0]
    · simp [he]
  · unfold ratio
    field_simp

theorem ratio_tower (π : I → J) (σ : J → K) (b r : I → ℝ) (hb : ∀ i, 0 ≤ b i) :
    ratio σ (fold π b) (ratio π b r) = ratio (σ ∘ π) b r := by
  funext k
  have eq : (fun j => fold π b j * ratio π b r j) = fold π (fun i => b i * r i) :=
    funext (transport π b r hb)
  rw [ratio,eq,tower,tower]
  rfl

theorem orthogonal (π : I → J) (b r : I → ℝ) (hb : ∀ i, 0 ≤ b i) (v : J → ℝ) :
    ∑ i, b i * (r i - ratio π b r (π i)) * v (π i) = 0 := by
  have eq := inside π b (fun j => ratio π b r j * v j)
  simp only [← mul_assoc, transport π b r hb] at eq
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [eq, inside π (fun i => b i * r i) v, sub_self]

theorem pythagoras (π : I → J) (b r : I → ℝ) (hb : ∀ i, 0 ≤ b i) (v : J → ℝ) :
    (∑ i, b i * (r i - v (π i))^2) =
      (∑ i, b i * (r i - ratio π b r (π i))^2) +
      ∑ j, fold π b j * (ratio π b r j - v j)^2 := by
  rw [← inside π b (fun j => (ratio π b r j - v j)^2)]
  have hz := orthogonal π b r hb (fun j => 2*(ratio π b r j - v j))
  nth_rw 1 [← add_zero (∑ i, b i * (r i - ratio π b r (π i))^2), ← hz]
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

open JointEvidence
variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Actual arrivals minus the baseline flow offered to those ports.
Both quantities are read on the same set of cases. -/
def residual (w : I → ℝ) (p : I → A → ℝ) (y : I → A) (a : A) (i : I) :=
  w i * ((if y i = a then 1 else 0) - p i a)

theorem projected (π : I → J) (w : I → ℝ) (p : I → A → ℝ) (y : I → A) (u : J → A → ℝ) :
    signal w p (fun i => u (π i)) y =
      ∑ j, ∑ a, fold π (residual w p y a) j * u j a := by
  unfold signal
  have row (i) : w i * (u (π i) (y i) - average (p i) (u (π i))) =
      ∑ a, residual w p y a i * u (π i) a := by
    simp only [residual, mul_assoc, sub_mul, ite_mul, one_mul, zero_mul]
    rw [← mul_sum, sum_sub_distrib]
    simp [average]
  simp_rw [row]
  rw [sum_comm, sum_comm (f:=fun j a => fold π (residual w p y a) j * u j a)]
  exact sum_congr rfl fun a _ => inside π _ (fun j => u j a)

/-- A sharp criterion for the existence of a beneficial tilt visible
through this lens. In the reverse direction the score is constructed
from these cases. This does not certify it on future cases. -/
theorem visible (π : I → J) {w : I → ℝ} {p : I → A → ℝ} (y : I → A)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i a, 0 ≤ p i a) (one : ∀ i, ∑ a, p i a = 1) :
    (∃ u : J → A → ℝ, ∃ t : ℝ, 0 < t ∧ 0 < gain w p (fun i => u (π i)) y t) ↔
      ∃ j a, fold π (residual w p y a) j ≠ 0 := by
  constructor
  · rintro ⟨u,h⟩
    have e := (improves _ _ hw hp one).mp h
    rw [projected π w p y u] at e
    by_contra! hz
    simp [hz] at e
  · rintro ⟨j,a,h⟩
    let u (k : J) (b : A) := fold π (residual w p y b) k
    refine ⟨u,(improves _ _ hw hp one).mpr ?_⟩
    rw [projected π w p y u]
    exact sum_pos' (fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _)
      ⟨j,mem_univ _,sum_pos' (fun _ _ => mul_self_nonneg _) ⟨a,mem_univ _,mul_self_pos.mpr h⟩⟩

end
end Folding

section Witnesses
variable {X Y : Type*}

theorem placed (π : X → Y) (s t : Set X) : π '' (s ∩ t) ⊆ π '' s ∩ π '' t := by
  rintro _ ⟨x,⟨hs,ht⟩,rfl⟩
  exact ⟨⟨x,hs,rfl⟩,⟨x,ht,rfl⟩⟩

/-- Intersecting the projected sets can invent a continuation
precisely when the projection can hide the difference between
the two witnesses. -/
theorem same_witness (π : X → Y) :
    (∀ s t : Set X, π '' (s ∩ t) = π '' s ∩ π '' t) ↔ Function.Injective π := by
  constructor
  · intro h a b hab
    have m : π a ∈ π '' ({a} : Set X) ∩ π '' ({b} : Set X) :=
      ⟨⟨a,rfl,rfl⟩,⟨b,rfl,hab.symm⟩⟩
    rw [← h] at m
    obtain ⟨x,⟨(ha : x = a),(hb : x = b)⟩,_⟩ := m
    exact ha.symm.trans hb
  · intro h s t
    refine Set.Subset.antisymm (placed _ _ _) ?_
    rintro _ ⟨⟨x,hx,rfl⟩,⟨z,hz,eq⟩⟩
    exact ⟨x,⟨hx,h eq ▸ hz⟩,rfl⟩

end Witnesses

section TwoExits
open Real
noncomputable section

/-- The two exits can themselves be sets of names. The likelihood
ratio acts on their relative mass and preserves each internal ratio. -/
def odds (x : ℝ) := x / (1-x)
def accept (q r : ℝ) := q*r / (q*r + (1-q))
def utility (a x : ℝ) := a * log x + (1-a) * log (1-x)

theorem neutral {q : ℝ} : accept q 1 = q := by simp [accept]

/-- Relative mass changes the location of a tie between potentials. -/
theorem potential {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (x y t : ℝ) :
    log (v * exp (t*y) / (u * exp (t*x))) = log (v/u) + t*(y-x) := by
  rw [log_div (mul_pos hv (exp_pos _)).ne' (mul_pos hu (exp_pos _)).ne',
      log_mul hv.ne' (exp_pos _).ne',log_mul hu.ne' (exp_pos _).ne',
      log_exp,log_exp,log_div hv.ne' hu.ne']
  ring

/-- The transition band is specified by a probability resolution.
This is a condition on the odds. -/
theorem wall {u v δ : ℝ} (hu : 0 < u) (hv : 0 < v) (hd : δ ∈ Set.Ioo (0:ℝ) 1) :
    δ ≤ v/(u+v) ∧ v/(u+v) ≤ 1-δ ↔
      log (odds δ) ≤ log (v/u) ∧ log (v/u) ≤ -log (odds δ) := by
  have h := sub_pos.mpr hd.2
  have j := hd.1
  have hs := add_pos hu hv
  rw [← log_inv, odds, inv_div,
    log_le_log_iff (div_pos j h) (div_pos hv hu),
    log_le_log_iff (div_pos hv hu) (div_pos h j),
    le_div_iff₀ hs, div_le_iff₀ hs, div_le_div_iff₀ h hu, div_le_div_iff₀ hu j]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

/-- A unique leading power can receive a carry from below. Carry
the remainder before projecting a family down to its leading place. -/
theorem smaller_terms (n : ℕ) :
    (2:ℕ)^n < 2^(n+1) ∧ (2:ℕ)^(n+1) + 2^n + 2^n = 2^(n+2) := by
  constructor
  · exact pow_lt_pow_right₀ (by decide) (by omega)
  · ring

theorem lift {q a : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1) (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    accept q (odds a / odds q) = a := by
  obtain ⟨q0,q1⟩ := hq
  obtain ⟨a0,a1⟩ := ha
  have l := sub_pos.mpr q1
  have r := sub_pos.mpr a1
  unfold odds accept
  have pos : 0 < q * (a / (1-a) / (q / (1-q))) + (1-q) := by positivity
  rw [div_eq_iff pos.ne']
  field_simp
  ring

/-- The binary logarithmic score is bounded above by its tangent.
No assumption that the observed rate is close to either proposal. -/
theorem ceiling {a x y : ℝ} (h : a ∈ Set.Icc (0:ℝ) 1)
    (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1) :
    utility a x - utility a y ≤ (x-y)*(a-y)/(y*(1-y)) := by
  have l := log_le_sub_one_of_pos (div_pos hx.1 hy.1)
  have r := log_le_sub_one_of_pos (div_pos (sub_pos.mpr hx.2) (sub_pos.mpr hy.2))
  rw [log_div hx.1.ne' hy.1.ne'] at l
  rw [log_div (sub_pos.mpr hx.2).ne' (sub_pos.mpr hy.2).ne'] at r
  have p := add_le_add (mul_le_mul_of_nonneg_left l h.1)
    (mul_le_mul_of_nonneg_left r (sub_nonneg.mpr h.2))
  unfold utility
  apply le_trans (b:=(a * (x/y-1) + (1-a)*((1-x)/(1-y)-1)))
  · linarith
  · apply le_of_eq
    have := hy.1
    have h' := sub_pos.mpr hy.2
    field_simp
    ring

theorem worst_first {a b q x : ℝ} (h : a ≤ b)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (up : q ≤ x) (hx : x < 1) :
    utility a x - utility a q ≤ utility b x - utility b q := by
  have left := log_le_log hq.1 up
  have right := log_le_log (sub_pos.mpr hx) (sub_le_sub_left up 1)
  have z := mul_nonneg (sub_nonneg.mpr h)
    (add_nonneg (sub_nonneg.mpr left) (sub_nonneg.mpr right))
  unfold utility
  linarith

/-- A mask was fixed before the test. Let a be the least remaining
fraction of hits after admissible withdrawals. To reward the mask,
raise its probability to a when a exceeds the incoming share. This
maximizes the guaranteed saving among all upward changes. -/
theorem robust {a b q x : ℝ} (ha : a ∈ Set.Ico (0:ℝ) 1) (h : a ≤ b)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (up : q ≤ x) (hx : x < 1) :
    utility a x - utility a q ≤ utility b (max q a) - utility b q := by
  have pos : 0 < max q a := hq.1.trans_le (le_max_left _ _)
  have small := max_lt hq.2 ha.2
  have e := ceiling (a:=a) (y:=max q a) ⟨ha.1,ha.2.le⟩
    ⟨hq.1.trans_le up,hx⟩ ⟨pos,small⟩
  have sign : (x-max q a)*(a-max q a) ≤ 0 := by
    rcases le_total a q with le|le
    · rw [max_eq_left le]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr up) (sub_nonpos.mpr le)
    · simp [max_eq_right le]
  have step := e.trans (div_nonpos_of_nonpos_of_nonneg sign
    (mul_pos pos (sub_pos.mpr small)).le)
  exact (sub_le_sub (sub_nonpos.mp step) (le_refl _)).trans
    (worst_first h hq (le_max_left q a) small)

end
end TwoExits

#print axioms split_iff
#print axioms boundary
#print axioms ratio_tower
#print axioms pythagoras
#print axioms visible
#print axioms same_witness
#print axioms lift
#print axioms potential
#print axioms wall
#print axioms robust

end Holonics.FoldedEvidence
