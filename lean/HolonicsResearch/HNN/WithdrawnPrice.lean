import HolonicsResearch.HNN.Apportion
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Pricing a change after withdrawal of any one place

On a fixed set of observations each place can account for several
occurrences. Bound the possible rates after losing all contributions of
any one place. The current offer may move only as far as every remaining
rate. The movement is computed with counts and a carried remainder.

For any such redistribution the saving on each remaining distribution
is at least the squared distance of the two square-root vectors. This
compares distributions on a fixed partition, without a sampling claim.
-/

namespace Holonics.WithdrawnPrice
open Finset Real

section Price

def Toward (p q y : ℝ) := (p < q → q ≤ y) ∧ (q < p → y ≤ q)

theorem port {p q y : ℝ} (hp : 0 < p) (hq : 0 < q) (h : Toward p q y) :
    q-p + (√q-√p)^2 ≤ y * log (q/p) := by
  have a := Real.sqrt_pos.mpr hp
  have b := Real.sqrt_pos.mpr hq
  have k := log_le_sub_one_of_pos (div_pos a b)
  rw [log_div a.ne' b.ne',log_sqrt hp.le,log_sqrt hq.le] at k
  have x : q * (√p/√q) = √q*√p := by
    rw [← mul_div_assoc,div_eq_iff b.ne']
    nlinarith [congrArg (· * √p) (sq_sqrt hq.le)]
  have z := mul_le_mul_of_nonneg_left k hq.le
  rw [mul_sub q (√p/√q),x] at z
  have le : q-p + (√q-√p)^2 ≤ q * log (q/p) := by
    rw [log_div hq.ne' hp.ne']
    nlinarith [sq_sqrt hp.le,sq_sqrt hq.le]
  refine le.trans ?_
  rcases lt_trichotomy p q with e|e|e
  · exact mul_le_mul_of_nonneg_right (h.1 e) (log_nonneg ((one_le_div hp).mpr e.le))
  · simp [e,hq.ne']
  · exact mul_le_mul_of_nonpos_right (h.2 e) (log_nonpos (div_pos hq hp).le ((div_le_one hp).mpr e.le))

variable {I : Type*} [Fintype I] (p q y : I → ℝ)

/-- Cancel the entire linear term by conservation. Only live ports
need to occur in this sum. No independence assumption is needed. -/
theorem saving (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (budget : ∑ i, q i = ∑ i, p i) (h : ∀ i, Toward (p i) (q i) (y i)) :
    (∑ i, (√(q i)-√(p i))^2) ≤ ∑ i, y i * log (q i / p i) := by
  have a := sum_le_sum (s:=univ) fun i _ => port (hp i) (hq i) (h i)
  simpa only [sum_add_distrib,sum_sub_distrib,budget,sub_self,zero_add] using a

theorem strict (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (budget : ∑ i, q i = ∑ i, p i) (h : ∀ i, Toward (p i) (q i) (y i))
    (moves : p ≠ q) : 0 < ∑ i, y i * log (q i / p i) := by
  refine lt_of_lt_of_le ?_ (saving p q y hp hq budget h)
  obtain ⟨i,d⟩ := Function.ne_iff.mp moves
  refine sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero ?_⟩
  intro z
  have e := sub_eq_zero.mp z
  apply d
  rw [← sq_sqrt (hp i).le,← sq_sqrt (hq i).le,e]

end Price

/-- If t trials include h hits, removing d trials including x hits
leaves a rate between (h-m)/(t-m) and h/(t-M). Here m and M are
upper bounds for the hits and trials of one place. -/
theorem interval {h t x d m M : ℕ} (ht : h ≤ t) (hm : m ≤ h)
    (hx : x ≤ m) (hd : x ≤ d) (hdM : d ≤ M) (hM : M < t) :
    (h-m)*(t-d) ≤ (h-x)*(t-m) ∧ (h-x)*(t-M) ≤ h*(t-d) := by
  constructor
  · have he : (h-x)*(t-m) = (h-m)*(t-d) + ((h-m)*(d-x)+(m-x)*(t-h)) := by
      zify [hm,hx,hd,ht,show d ≤ t by omega,show x ≤ h by omega,show m ≤ t by omega]
      ring
    omega
  · exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le_sub_left hdM _)

/-- X and Y are two masses on the same scale. Use the positive
part of their difference divided by their sum. -/
def limit (r X Y : ℕ) := r*(X-Y)/(X+Y)

def up (W r h t : ℕ) := limit r (W*h) (r*t)
def down (W r h t : ℕ) := min (r-1) (limit r (r*t) (W*h))

theorem fits (r X Y : ℕ) : limit r X Y ≤ r := by
  by_cases z : X+Y = 0
  · simp [limit,z]
  have h : 0 < X+Y := by omega
  exact (Nat.div_le_iff_le_mul_add_pred h).mpr (by
    have e := Nat.mul_le_mul_left r (show X-Y ≤ X+Y by omega)
    rw [Nat.mul_comm r (X+Y)] at e
    omega)

theorem distance {r X Y k t : ℕ} (hr : 0 < r) (ht : 0 < t) (side : r*t ≤ X+Y)
    (hk : k ≤ limit r X Y) : k*t ≤ X-Y := by
  have hd : 0 < X+Y := (Nat.mul_pos hr ht).trans_le side
  apply Nat.le_of_mul_le_mul_left _ hr
  calc
    r*(k*t) = k*(r*t) := by ring
    _ ≤ k*(X+Y) := Nat.mul_le_mul_left _ side
    _ ≤ r*(X-Y) := (Nat.le_div_iff_mul_le hd).mp hk

theorem to_upper {W r h t q : ℕ} (hr : 0 < r) (ht : 0 < t) (e : r < q)
    (hq : q-r ≤ up W r h t) : q*t ≤ W*h := by
  have le := distance (X:=W*h) (Y:=r*t) hr ht (by omega) hq
  have eq := Nat.sub_mul q r t
  have pos := Nat.mul_pos (Nat.sub_pos_of_lt e) ht
  omega

theorem to_lower {W r h t q : ℕ} (hr : 0 < r) (ht : 0 < t) (e : q < r)
    (hq : r-q ≤ down W r h t) : W*h ≤ q*t ∧ 0 < q := by
  obtain ⟨hpos,cap⟩ := le_min_iff.mp hq
  have le := distance (X:=r*t) (Y:=W*h) hr ht (by omega) cap
  have eq := Nat.sub_mul r q t
  have pos := Nat.mul_pos (Nat.sub_pos_of_lt e) ht
  omega

theorem carried {B D r : ℕ} (hr : r < D) (hb : B ≤ D) (x : ℕ) :
    Apportion.pay B D r x ≤ x := by
  have h := Apportion.account B D r x
  have product := Nat.mul_le_mul_right x hb
  by_contra! e
  have too := Nat.mul_le_mul_left D (show x+1 ≤ Apportion.pay B D r x by omega)
  rw [Nat.mul_add,Nat.mul_one] at too
  omega

theorem across {r W h t x d : ℕ} (tpos : 0 < t)
    (first : r*t ≤ W*h) (second : h*d ≤ x*t) : r*d ≤ W*x := by
  apply Nat.le_of_mul_le_mul_left _ tpos
  calc
    t*(r*d) = r*t*d := by ring
    _ ≤ W*h*d := Nat.mul_le_mul_right _ first
    _ = W*(h*d) := by ring
    _ ≤ W*(x*t) := Nat.mul_le_mul_left _ second
    _ = t*(W*x) := by ring

/-- A proposed transfer can be reduced for any other reason. The
proof only uses the two bounds, so it survives that reduction. -/
theorem toward {W r q h t x d m M : ℕ} (hw : 0 < W) (hr : 0 < r)
    (ht : h ≤ t) (hm : m ≤ h) (small : m ≤ M)
    (hx : x ≤ m) (hd : x ≤ d) (hdM : d ≤ M) (hM : M < t)
    (get : q-r ≤ up W r (h-m) (t-m)) (give : r-q ≤ down W r h (t-M)) :
    0 < q ∧ Toward ((r:ℝ)/W) ((q:ℝ)/W) ((↑(h-x):ℝ)/(t-d : ℕ)) := by
  obtain ⟨lo,hi⟩ := interval ht hm hx hd hdM hM
  have wp : (0:ℝ) < W := by positivity
  have dp : (0:ℝ) < (↑(t-d) : ℝ) := by exact_mod_cast (show 0 < t-d by omega)
  refine ⟨by have := (le_min_iff.mp give).1; omega, ?_, ?_⟩
  · rw [div_lt_div_iff_of_pos_right wp,div_le_div_iff₀ wp dp]
    intro e
    have pos : 0 < t-m := by omega
    have p := across pos (to_upper hr pos (by exact_mod_cast e) get) lo
    rw [mul_comm _ (W:ℝ)]
    exact_mod_cast p
  · rw [div_lt_div_iff_of_pos_right wp,div_le_div_iff₀ dp wp]
    intro e
    have pos : 0 < t-M := by omega
    have b : (h-x)*W ≤ (t-d)*q :=
      across (h:=h) pos (by rwa [mul_comm (t-d)])
        (by rw [mul_comm h]; exact (to_lower hr pos (by exact_mod_cast e) give).1)
    rw [mul_comm (q:ℝ)]
    exact_mod_cast b

theorem certificate {I : Type*} [Fintype I] {W t d M : ℕ}
    (r q h m x : I → ℕ) (hw : 0 < W) (hr : ∀ i, 0 < r i)
    (ht : ∀ i, h i ≤ t) (hm : ∀ i, m i ≤ h i) (small : ∀ i, m i ≤ M)
    (hx : ∀ i, x i ≤ m i) (hd : ∀ i, x i ≤ d) (hdM : d ≤ M) (hM : M < t)
    (get : ∀ i, q i-r i ≤ up W (r i) (h i-m i) (t-m i))
    (give : ∀ i, r i-q i ≤ down W (r i) (h i) (t-M))
    (budget : ∑ i, q i = ∑ i, r i) :
    (∑ i, (√((q i:ℝ)/W)-√((r i:ℝ)/W))^2) ≤
      ∑ i, ((↑(h i-x i):ℝ)/(t-d:ℕ)) * log (((q i:ℝ)/W)/((r i:ℝ)/W)) := by
  have contact (i : I) := toward hw (hr i) (ht i) (hm i) (small i)
    (hx i) (hd i) hdM hM (get i) (give i)
  refine saving _ _ _ (fun i => div_pos (by exact_mod_cast hr i) (by positivity))
    (fun i => div_pos (by exact_mod_cast (contact i).1) (by positivity)) ?_
    (fun i => (contact i).2)
  simp only [← sum_div,← Nat.cast_sum,budget]

#print axioms strict
#print axioms carried
#print axioms certificate

end Holonics.WithdrawnPrice
