import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

/-!
# Two distinct places corroborating an exit

Each retained place can issue one weighted vote at a boundary. Ordered pairs
of different places pointing at the same live exit are spent there.
Every other pair, including the diagonal, returns to the prior.
This is a budget over the finite population, with no independence
assumption on the observed outcomes.
-/

namespace Holonics.DistinctReturns
open Finset
variable {I : Type*} [Fintype I]

def size (v : I → ℕ) := ∑ i, v i

def own (xs : List ℕ) := (xs.map fun a => a*a).sum
def mass (v : I → List ℕ) (i : I) := (v i).sum
def agree (xs : List ℕ) := xs.sum*xs.sum - own xs

theorem bounds (xs : List ℕ) : xs.sum ≤ own xs ∧ own xs ≤ xs.sum*xs.sum := by
  induction xs with
  | nil => simp [own]
  | cons a xs ih =>
    have e : own (a :: xs) = a*a + own xs := by simp [own]
    rw [e,List.sum_cons]
    refine ⟨Nat.add_le_add (Nat.le_mul_self a) ih.1, ?_⟩
    calc
      _ ≤ a*a + xs.sum*xs.sum := Nat.add_le_add_left ih.2 _
      _ ≤ a*a + xs.sum*xs.sum + (a*xs.sum + xs.sum*a) := Nat.le_add_right _ _
      _ = _ := by ring

/-- Pool two groups of places without treating any single deposit
as fresh corroboration. Both directions across the cut contribute. -/
theorem combine (xs ys : List ℕ) :
    agree (xs ++ ys) = agree xs + agree ys + 2*xs.sum*ys.sum := by
  have a := (bounds xs).2
  have b := (bounds ys).2
  have e : own (xs ++ ys) = own xs + own ys := by simp [own]
  unfold agree
  rw [e,List.sum_append, show (xs.sum+ys.sum)*(xs.sum+ys.sum) =
    xs.sum*xs.sum + ys.sum*ys.sum + 2*xs.sum*ys.sum by ring]
  omega

theorem one_place (a : ℕ) : agree [a] = 0 := by simp [agree,own]

theorem unit_weights (n : ℕ) : agree (List.replicate n 1) = n*(n-1) := by
  induction n with
  | zero => simp [agree,own]
  | succ n ih =>
    rw [List.replicate_succ, ← List.singleton_append, combine, one_place, ih]
    have s : (List.replicate n 1).sum = n := by simp
    rw [s, Nat.mul_sub, Nat.mul_one, Nat.succ_sub_one]
    have := Nat.le_mul_self n
    simp only [List.sum_singleton, zero_add, Nat.succ_mul]
    omega

def pairs (f : I → ℕ) (v : I → List ℕ) (i : I) :=
  if f i = 0 then 0 else agree (v i)

def gross (v : I → List ℕ) := size (mass v) * size (mass v)
def spent (f : I → ℕ) (v : I → List ℕ) := size (pairs f v)
def free (f : I → ℕ) (v : I → List ℕ) := gross v - spent f v
def returned (f : I → ℕ) (v : I → List ℕ) (i : I) :=
  free f v * f i + size f * pairs f v i

variable (f : I → ℕ) (v : I → List ℕ)

theorem diagonal (i : I) :
    pairs f v i + mass v i ≤ size (mass v) * mass v i := by
  have hi : mass v i ≤ size (mass v) :=
    single_le_sum (f := mass v) (fun _ _ => Nat.zero_le _) (mem_univ i)
  apply le_trans _ (Nat.mul_le_mul_right (mass v i) hi)
  have h := bounds (v i)
  unfold pairs agree mass
  split <;> omega

theorem reserve : spent f v + size (mass v) ≤ gross v := by
  have h := sum_le_sum (s := univ) (fun i _ => diagonal f v i)
  simpa only [sum_add_distrib, ← mul_sum, spent, gross, size] using h

theorem positive (hv : 0 < size (mass v)) : 0 < free f v := by
  have := reserve f v
  unfold free
  omega

theorem conserve : size (returned f v) = gross v * size f := by
  have h : free f v + spent f v = gross v := Nat.sub_add_cancel
    ((Nat.le_add_right _ _).trans (reserve f v))
  change ∑ i, (free f v * f i + size f * pairs f v i) = _
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  change free f v * size f + size f * spent f v = _
  rw [mul_comm (size f), ← add_mul,h]

theorem support (hv : 0 < size (mass v)) (i : I) : returned f v i = 0 ↔ f i = 0 := by
  constructor
  · intro h
    unfold returned at h
    have hz : free f v * f i = 0 := by omega
    exact (Nat.mul_eq_zero.mp hz).resolve_left (positive f v hv).ne'
  · intro h
    simp [returned,pairs,h]

/-- The unrounded effect of withdrawing the whole contact table is
exactly the signed minor on its agreeing part and the prior. -/
theorem withdrawal (i : I) :
    returned f v i + spent f v * f i = gross v * f i + size f * pairs f v i := by
  have h : free f v + spent f v = gross v := Nat.sub_add_cancel
    ((Nat.le_add_right _ _).trans (reserve f v))
  unfold returned
  rw [← h, add_mul]
  ring

theorem silent (i : I) : returned f v i = gross v * f i ↔
    size f * pairs f v i = spent f v * f i := by
  have := withdrawal f v i
  omega

/-- In the finite circle, reserve one interval for each live exit
*before* the transfer. Eligibility still uses the whole prior. -/
def mark (f : I → ℕ) (i : I) := if f i = 0 then 0 else 1

def spare (f : I → ℕ) (i : I) := f i - mark f i

def numerator (f : I → ℕ) (v : I → List ℕ) (i : I) :=
  size (spare f) * pairs f v i + free f v * spare f i

theorem marked : size (mark f) + size (spare f) = size f := by
  unfold size
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by unfold spare mark; split <;> omega

theorem numerator_sum : size (numerator f v) = gross v * size (spare f) := by
  have h : free f v + spent f v = gross v := Nat.sub_add_cancel
    ((Nat.le_add_right _ _).trans (reserve f v))
  change ∑ i, (size (spare f) * pairs f v i + free f v * spare f i) = _
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  change size (spare f) * spent f v + free f v * size (spare f) = _
  rw [mul_comm (size (spare f)), add_comm, ← add_mul, h]

theorem mark_support (i : I) (phase : ℕ) (hp : phase < gross v) :
    mark f i + (phase + numerator f v i) / gross v = 0 ↔ f i = 0 := by
  by_cases hi : f i = 0
  · simp [mark, numerator, spare, pairs, hi, Nat.div_eq_of_lt hp]
  · simp [mark, hi]

/-- The carry at the last port is zero. A sum of independently
truncated port shares need not have this property. -/
theorem issue (hv : 0 < size (mass v)) :
    size (mark f) + size (numerator f v) / gross v = size f ∧
      size (numerator f v) % gross v = 0 := by
  have hg : 0 < gross v := Nat.mul_pos hv hv
  rw [numerator_sum, Nat.mul_div_cancel_left _ hg, marked]
  exact ⟨rfl, Nat.mul_mod_right _ _⟩

/-- A separate observation chooses how much of the circle is
available to this part of the alphabet. The incoming proportions
can belong to a different scale. Work on this fibre alone, scaling
the whole numerator before carrying any remainders. -/
def within (f : I → ℕ) (v : I → List ℕ) (room : ℕ) (i : I) :=
  room * numerator f v i

theorem within_sum (room : ℕ) :
    size (within f v room) = room * (gross v * size (spare f)) := by
  rw [← numerator_sum]
  exact (mul_sum _ _ _).symm

theorem within_support (room : ℕ) (i : I) (phase : ℕ)
    (hp : phase < gross v * size (spare f)) :
    mark f i + (phase + within f v room i) / (gross v * size (spare f)) = 0 ↔
      f i = 0 := by
  by_cases hi : f i = 0
  · simp [within,mark,numerator,spare,pairs,hi,Nat.div_eq_of_lt hp]
  · simp [mark,hi]

/-- The untouched part with budget b can be laid beside the changed
part with exactly its former intervals. In the degenerate case of
no spare flow or no witnesses the machine simply keeps both parts. -/
theorem within_budget (room b wave : ℕ)
    (budget : b + (size (mark f) + room) = wave)
    (hv : 0 < size (mass v)) (hf : 0 < size (spare f)) :
    b + (size (mark f) + size (within f v room) / (gross v * size (spare f))) = wave ∧
      size (within f v room) % (gross v * size (spare f)) = 0 := by
  have hp : 0 < gross v * size (spare f) := Nat.mul_pos (Nat.mul_pos hv hv) hf
  rw [within_sum, Nat.mul_div_cancel _ hp]
  exact ⟨budget, Nat.mul_mod_left _ _⟩

/-- Compose the two carried divisions at *any prefix* of the ports.
The local passages have already returned x places and have phase h
over divisor d. The matching suffix contributes a of its own and
passes on the fraction r/g of the local result. The combined error
is below two places, independent of the number of ports or sites.
Only the unspent fraction of the first account reaches the second. -/
theorem two_scales (b x h d a r y k g : ℕ)
    (first : x*d+h = b) (second : y*g+k = a+r*x)
    (hd : h < d) (hg : k < g) (hr : r ≤ g) :
    y*(g*d) + (k*d + r*h) = a*d + r*b ∧ k*d + r*h < 2*(g*d) := by
  constructor
  · rw [← first]
    calc
      _ = (y*g+k)*d+r*h := by ring
      _ = _ := by rw [second]; ring
  · have pos : 0 < d := lt_of_le_of_lt (Nat.zero_le _) hd
    have h₁ := Nat.mul_lt_mul_of_pos_right hg pos
    have h₂ := Nat.mul_le_mul hr (le_of_lt hd)
    omega

#print axioms combine
#print axioms unit_weights
#print axioms conserve
#print axioms support
#print axioms silent
#print axioms issue
#print axioms within_support
#print axioms within_budget
#print axioms two_scales

end Holonics.DistinctReturns
