import Mathlib.Tactic

/-!
# A boundary with a finite budget

A vote on starting an action can reserve more time than the same
vote on a single step. A second reader can observe less than the
contact it reviews. Both decisions can be posed on the uncommitted
part of the budget.
-/

namespace Holonics.Occupation

/-- Out of W starting intervals, b is the allowance for time spent
inside a turn. An outside step takes one tick. A turn takes d. -/
def entries (W b d : ℕ) := W*b / (b+d*(W-b))

def fits (W b d x : ℕ) := W*(d*x) ≤ b*((W-x)+d*x)

theorem fits_iff {W b d x : ℕ} (hw : 0 < W) (hb : b ≤ W) (hd : 0 < d) (hx : x ≤ W) :
    fits W b d x ↔ x ≤ entries W b d := by
  have h : 0 < b+d*(W-b) := by
    rcases lt_or_eq_of_le hb with h|h
    · have := Nat.mul_pos hd (Nat.sub_pos_of_lt h)
      omega
    · omega
  rw [entries, Nat.le_div_iff_mul_le h, fits]
  have h1 := congrArg (fun a => a*d*x) (Nat.sub_add_cancel hb)
  have h2 := congrArg (fun a => a*b) (Nat.sub_add_cancel hx)
  constructor <;> intro k <;> nlinarith

theorem contracts {W b d : ℕ} (hw : 0 < W) (hd : 0 < d) :
    entries W b d ≤ b := by
  have den : W ≤ b + d*(W-b) := by
    have := Nat.mul_le_mul_right (W-b) hd
    simp at this
    omega
  rw [entries, Nat.div_le_iff_le_mul_add_pred (hw.trans_le den)]
  have h := Nat.mul_le_mul_left b den
  rw [mul_comm W b, mul_comm (b + d*(W-b)) b]
  omega

/-- If one place per live exit is unaffordable, exposing that
shortfall is preferable to silently suppressing the last exit. -/
theorem supported {W b d live : ℕ} (hw : 0 < W) (hb : b ≤ W) (hd : 0 < d) (hl : live ≤ b) :
    let x := max live (entries W b d)
    live ≤ x ∧ x ≤ b ∧ (fits W b d x ↔ fits W b d live) := by
  have hx : max live (entries W b d) ≤ b := max_le hl (contracts hw hd)
  exact ⟨le_max_left _ _,hx,by rw [fits_iff hw hb hd (hx.trans hb),fits_iff hw hb hd (hl.trans hb)]; simp⟩

theorem single {W : ℕ} (hw : 0 < W) (b : ℕ) (hb : b ≤ W) :
    entries W b 1 = b := by
  rw [entries, one_mul, Nat.add_sub_of_le hb, Nat.mul_div_cancel_left _ hw]

open Finset
variable {I : Type*}

/-- A common allowance survives concatenation with arbitrary
durations, weighting proposals by the time they actually cost. -/
theorem over_time (J : Finset I) (W b : ℕ) (d x : I → ℕ)
    (h : ∀ i ∈ J, fits W b (d i) (x i)) :
    W*(∑ i ∈ J, d i * x i) ≤ b*(∑ i ∈ J, ((W-x i)+d i*x i)) := by
  rw [mul_sum,mul_sum]
  exact sum_le_sum h

/-- Two unresolved votes, one for each outcome. The reviewer
can adjust their division without spending any observed count. -/
def support (hits _misses W p : ℕ) := hits*W + p+p
def room (hits misses : ℕ) := hits + misses + 2
def offer (hits misses W p : ℕ) := support hits misses W p / room hits misses

theorem opposite (h m W p : ℕ) (hp : p ≤ W) :
    support h m W p + support m h W (W-p) = room h m * W := by
  unfold support room
  nlinarith [Nat.sub_add_cancel hp]

/-- Before clamping a rounded zero, opposite quotients fall short
of a full turn by exactly the carry of their two remainders. -/
theorem residue (h m W p : ℕ) (hp : p ≤ W) :
    offer h m W p + offer m h W (W-p) +
      (if support h m W p % room h m = 0 then 0 else 1) = W := by
  have t := opposite h m W p hp
  have pos : 0 < room h m := by unfold room; omega
  have swap : room m h = room h m := by unfold room; omega
  unfold offer
  rw [swap]
  let a := support h m W p
  let b := support m h W (W-p)
  let n := room h m
  change a+b = n*W at t
  change a/n + b/n + (if a%n = 0 then 0 else 1) = W
  have eq : (a%n+b%n) + n*(a/n+b/n) = n*W := by
    rw [mul_add,← t]
    have := Nat.mod_add_div a n
    have := Nat.mod_add_div b n
    omega
  have ma := Nat.mod_lt a pos
  have mb := Nat.mod_lt b pos
  change a%n<n at ma
  change b%n<n at mb
  have e : a%n+b%n = n*(if a%n = 0 then 0 else 1) := by
    have q := congrArg (fun z => z % n) eq
    simp only [Nat.add_mul_mod_self_left,Nat.mul_mod_right] at q
    have hm : (a%n+b%n)%n = 0 := q
    have u := Nat.dvd_of_mod_eq_zero hm
    obtain ⟨k,hk⟩ := u
    rcases Nat.lt_or_ge k 2 with lt|ge
    · interval_cases k <;> split <;> simp_all
    · have := Nat.mul_le_mul_left n ge
      omega
  rw [e,← mul_add] at eq
  rw [add_comm]
  exact Nat.eq_of_mul_eq_mul_left pos eq

theorem neutral (h m p : ℕ) :
    offer h m (2*p) p = (h+1)*(2*p)/(h+m+2) := by
  simp only [offer,support,room]
  congr 1
  ring

theorem protects {h m : ℕ} (half vote : ℕ) (lead : m+2 ≤ h) :
    half ≤ offer h m (2*half) vote := by
  rw [offer, Nat.le_div_iff_mul_le (show 0 < room h m by unfold room; omega)]
  unfold room support
  nlinarith [Nat.mul_le_mul_left half lead]

#print axioms fits_iff
#print axioms supported
#print axioms over_time
#print axioms residue
#print axioms protects

end Holonics.Occupation
