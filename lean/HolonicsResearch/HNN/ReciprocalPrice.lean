import HolonicsResearch.HNN.WithdrawnPrice

/-!
# The same relative limit on both sides of a transfer

Compare an issued share p with an observed endpoint e. Let
u = |e-p|/(e+p). Require a change of at most u times the smaller
of the old and new shares. Upward the endpoint is the harmonic
mean, downward it is the arithmetic mean. They multiply to p e.

In whole places the upward calculation stays the same. Downward
one division followed by a binary shift suffices. There is no
singular branch when the observed count vanishes. The limit is
the largest whole change meeting the relative constraint. It
is also small enough for the fixed-sample log-price certificate.
-/

namespace Holonics.ReciprocalPrice
open Holonics.WithdrawnPrice

noncomputable def endAt (p e : ℝ) := if p ≤ e then 2*p*e/(p+e) else (p+e)/2

theorem direction {p e : ℝ} (hp : 0 < p) (he : 0 ≤ e) :
    endAt p e - p = min p (endAt p e) * ((e-p)/(p+e)) := by
  have total : 0 < p+e := by positivity
  unfold endAt
  split
  next h =>
    have le : p ≤ 2*p*e/(p+e) := by
      rw [le_div_iff₀ total]
      nlinarith
    rw [min_eq_left le]
    field_simp
    ring
  next h =>
    rw [min_eq_right (show (p+e)/2 ≤ p by linarith)]
    field_simp
    ring

theorem product {p e : ℝ} (hp : 0 < p) (he : 0 ≤ e) :
    endAt p e * endAt e p = p*e := by
  have total : 0 < p+e := by positivity
  have total' : 0 < e+p := by positivity
  unfold endAt
  rcases lt_trichotomy p e with h|h|h
  · rw [if_pos h.le,if_neg (not_le_of_gt h),add_comm e p]
    field_simp
  · subst e
    simp only [le_refl,↓reduceIte]
    field_simp
    ring
  · rw [if_neg (not_le_of_gt h),if_pos h.le,add_comm p e]
    field_simp

/-- C is the observed count scaled by the size of the wave.
The denominator t counts trials after one place is removed. -/
def give (r t C : ℕ) := (r*t-C)/t/2

theorem exact_limit {r t C d : ℕ} (hr : 0 < r) (ht : 0 < t) (hd : d ≤ r) :
    d ≤ give r t C ↔ d*(r*t+C) ≤ (r-d)*(r*t-C) := by
  rw [give,Nat.le_div_iff_mul_le (by decide : 0 < 2),Nat.le_div_iff_mul_le ht]
  rcases le_total C (r*t) with h|h
  · have sub := Nat.mul_le_mul_right (r*t-C) hd
    have eq : d*(r*t+C) + d*(r*t-C) = r*(d*2*t) := by
      rw [← Nat.mul_add,show r*t+C+(r*t-C) = r*t+r*t by omega]
      ring
    rw [Nat.sub_mul]
    rw [← Nat.mul_le_mul_left_iff hr]
    omega
  · rw [Nat.sub_eq_zero_of_le h,mul_zero]
    simp [hr.ne',ht.ne']

theorem floor {r t : ℕ} (ht : 0 < t) (C : ℕ) : 2*give r t C ≤ r := by
  have p : give r t C * 2 * t ≤ r*t-C :=
    (Nat.le_div_iff_mul_le ht).mp (Nat.div_mul_le_self _ _)
  rw [mul_comm]
  exact Nat.le_of_mul_le_mul_right (p.trans (Nat.sub_le _ _)) ht

theorem smaller {W r h t : ℕ} (hr : 0 < r) (ht : 0 < t) :
    give r t (W*h) ≤ down W r h t := by
  have hf := floor (r := r) ht (W*h)
  have e := (exact_limit hr ht (C := W*h) (d := give r t (W*h)) (by omega)).mp le_rfl
  apply le_min (by omega)
  exact (Nat.le_div_iff_mul_le (by positivity : 0 < r*t+W*h)).mpr
    (e.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))

/-- If several exits compete for the same budget, any smaller
grant or debit remains within a factor of two, before any later
changes to the distribution. -/
theorem both {W r h k t u q : ℕ} (hr : 0 < r) (ht : 0 < t)
    (get : q-r ≤ up W r k u) (pay : r-q ≤ give r t (W*h)) :
    0 < q ∧ r ≤ 2*q ∧ q ≤ 2*r := by
  have g := get.trans (fits _ _ _)
  have d := floor (r := r) ht (W*h)
  omega

theorem logBound {W r h k t u q : ℕ} (hr : 0 < r) (ht : 0 < t)
    (get : q-r ≤ up W r k u) (pay : r-q ≤ give r t (W*h)) :
    |Real.log ((q:ℝ)/r)| ≤ Real.log 2 := by
  obtain ⟨hq,lo,hi⟩ := both hr ht get pay
  have pr : (0:ℝ) < r := by positivity
  have pq : (0:ℝ) < q := by positivity
  rw [abs_le]
  constructor
  · rw [neg_le,← Real.log_inv,inv_div]
    exact Real.log_le_log (by positivity) ((div_le_iff₀ pq).mpr (by exact_mod_cast lo))
  · exact Real.log_le_log (by positivity) ((div_le_iff₀ pr).mpr (by exact_mod_cast hi))

#print axioms direction
#print axioms product
#print axioms exact_limit
#print axioms smaller
#print axioms logBound
end Holonics.ReciprocalPrice
