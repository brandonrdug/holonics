import HolonicsResearch.HNN.WithdrawalRadius

/-! # A certified return from a repeated unit

There are T spare outside intervals and x of them continue the run.
Of n observations made at this age, h continued and the others left.
The present excess is nx − Th, the oriented area for departure.
Only a positive excess can pay. Use r certified withdrawals beside
the one existing reading. The residue stays on the continuing side.
-/

namespace Holonics.Residence
open Holonics.WithdrawalRadius

def excess (n x T h : ℕ) := n*x - T*h
def release (n x T h r : ℕ) := r * excess n x T h / ((r+1)*n)

theorem same_gap (n x T h : ℕ) (hx : x ≤ T) (hh : h ≤ n) :
    excess n x T h = gap T (T-x) n (n-h) := by
  have h₁ := Nat.mul_le_mul_left T hh
  have h₂ := Nat.mul_le_mul_right n hx
  rw [mul_comm x n] at h₂
  rw [excess,gap,Nat.mul_sub,Nat.sub_mul,mul_comm x n]
  omega

theorem bound (n x T h r : ℕ) :
    n * release n x T h r ≤ excess n x T h := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos r)
  rw [← mul_assoc, release]
  exact (Nat.mul_div_le _ _).trans (Nat.mul_le_mul_right _ (Nat.le_succ r))

theorem stays_live (n x T h r : ℕ) (hn : 0 < n) :
    release n x T h r ≤ x := by
  exact Nat.le_of_mul_le_mul_left ((bound n x T h r).trans (Nat.sub_le _ _)) hn

/-- The correction cannot turn an overestimate into an underestimate. -/
theorem no_reversal (n x T h r : ℕ) (h₀ : T*h ≤ n*x) :
    T*h ≤ n*(x-release n x T h r) := by
  have u := bound n x T h r
  rw [excess] at u
  rw [Nat.mul_sub]
  omega

theorem friction (n x T h r : ℕ) :
    (r+1) * excess n (x-release n x T h r) T h =
      excess n x T h + (r * excess n x T h) % ((r+1)*n) := by
  have e := Nat.div_add_mod (r * excess n x T h) ((r+1)*n)
  have sub : excess n (x-release n x T h r) T h =
      excess n x T h - n * release n x T h r := by
    rw [excess, excess, Nat.mul_sub]
    omega
  rw [sub,Nat.mul_sub,← mul_assoc,release,add_mul r 1,one_mul]
  omega

/-- An exclusive proposal has no spare departure. Its certificate
reduces to a strict off-diagonal test, even if N is very large. -/
theorem exclusive (N V D : ℕ) (hd : 0 < D) :
    1 ≤ radius 1 0 N V D ↔ D < V^2 := by
  rw [certified (by decide) (by simpa [price] using hd)]
  simp [gap, price]

/-! ## Evaluating the ratios in two spans

Only the unscaled factors need fit a single span. The gap g can
already occupy two. The following equalities use no approximation.
-/

/-- Divide before multiplying by r. Round the retained part up,
so that dividing the released part by n still rounds it down. -/
theorem retain (g r n : ℕ) :
    (g - (g/(r+1) + if g%(r+1) = 0 then 0 else 1))/n =
      r*g / ((r+1)*n) := by
  rw [← Nat.div_div_eq_div_mul]
  congr 1
  symm
  have e := Nat.div_add_mod g (r+1)
  have m : g%(r+1) < r+1 := Nat.mod_lt g (Nat.succ_pos r)
  have h : (r+1)*g = r*g+g := by ring
  by_cases h₀ : g%(r+1) = 0
  · rw [if_pos h₀,add_zero]
    apply Nat.div_eq_of_lt_le
    · rw [mul_comm,Nat.mul_sub]
      omega
    · rw [add_mul,one_mul,mul_comm (g-_),Nat.mul_sub]
      omega
  · rw [if_neg h₀]
    apply Nat.div_eq_of_lt_le
    · rw [mul_comm,Nat.mul_sub,Nat.mul_add _ _ 1,mul_one,Nat.sub_le_iff_le_add]
      omega
    · rw [add_mul,one_mul,mul_comm (g-_),Nat.mul_sub,Nat.mul_add _ _ 1,mul_one]
      omega

def carry (turn piece : ℕ) (a : ℕ × ℕ) : ℕ × ℕ :=
  if turn - piece ≤ a.2 then (a.1+1, a.2-(turn-piece))
  else (a.1, a.2+piece)

theorem carries {t c : ℕ} (a : ℕ × ℕ) (hr : a.2 < t) (hc : c < t) :
    (carry t c a).2 < t ∧
    (carry t c a).2 + t * (carry t c a).1 = a.2 + t * a.1 + c := by
  unfold carry
  split <;> simp only [mul_add,mul_one] <;> omega

def pair (g d : ℕ) : ℕ × ℕ :=
  let q := g / d
  let s := g % d
  let m := q*s / d
  let c := (q*s % d)*d
  carry (d*d) c (carry (d*d) c (q*q + m + m,s*s))

/-- Carry the cross term twice, keeping a quotient and a remainder.
This computes both parts of the square without forming g² in C. -/
theorem square (g d : ℕ) (hd : 0 < d) :
    g^2 / (d*d) = (pair g d).1 ∧ g^2 % (d*d) = (pair g d).2 := by
  let q := g / d
  let s := g % d
  let m := q*s / d
  let c := (q*s % d)*d
  have e : d*q+s = g := Nat.div_add_mod g d
  have f : d*m+q*s%d = q*s := Nat.div_add_mod (q*s) d
  have r : s < d := Nat.mod_lt g hd
  have h : s*s < d*d := lt_of_le_of_lt (Nat.mul_le_mul_right _ r.le)
    (Nat.mul_lt_mul_of_pos_left r hd)
  have i : c < d*d := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ hd) hd
  have u := carries (q*q+m+m,s*s) h i
  have v := carries _ u.1 i
  apply (Nat.div_mod_unique (Nat.mul_pos hd hd)).mpr
  refine ⟨v.2.trans ?_,v.1⟩
  rw [u.2]
  change s*s+d*d*(q*q+m+m)+c+c = g^2
  calc
    _ = (d*q)^2 + s*s + (d*m+q*s%d)*d + (d*m+q*s%d)*d := by unfold c; ring
    _ = (d*q+s)^2 := by rw [f]; ring
    _ = _ := by rw [e]

/-- Strict withdrawal. Subtract one only on an exact turn.
The last division by D is exact floor composition. -/
theorem strict (g d D : ℕ) (hg : 0 < g) (hd : 0 < d) :
    ((pair g d).1 - (if (pair g d).2 = 0 then 1 else 0)) / D =
      (g^2-1) / (d^2 * D) := by
  rw [pow_two d, ← Nat.div_div_eq_div_mul, ← (square g d hd).1, ← (square g d hd).2]
  have e := Nat.succ_div (a := g^2-1) (b := d*d)
  rw [Nat.sub_add_cancel (show 1 ≤ g^2 from Nat.pow_pos hg)] at e
  simp only [Nat.dvd_iff_mod_eq_zero] at e
  rw [e, Nat.add_sub_cancel]

#print axioms same_gap
#print axioms stays_live
#print axioms friction
#print axioms no_reversal
#print axioms exclusive
#print axioms retain
#print axioms strict
end Holonics.Residence
