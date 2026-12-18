import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# What a family of pairwise receivers can preserve

The edge has the same strength and opposite orientation at the two ports.
Its divergence is an unnormalised node score. The part left after removing
the potential is exactly the circulation through triangles. This calculation
takes place on the complete comparison graph, with one counting measure on
ports. It does not assume that pairwise preference is transitive.

The deposit and margin results separate two statements. A return elsewhere cannot
rewrite an existing comparison. Adding a new rival can still change the
winner. A score margin gives a sufficient survival certificate.
The last section gives an exact guarantee from boundary counts alone.
-/

namespace Holonics.Comparison

variable {ι : Type*} [Fintype ι]
open Finset

def Skew (e : ι → ι → ℤ) : Prop := ∀ i j, e i j = - e j i

def score (e : ι → ι → ℤ) (i : ι) : ℤ := ∑ j, e i j

def slope (p : ι → ℤ) (i j : ι) : ℤ := p i - p j

def loops (e : ι → ι → ℤ) (i j : ι) : ℤ := ∑ k, (e i j + e j k + e k i)

variable {e : ι → ι → ℤ}

theorem net_zero (h : Skew e) : ∑ i, score e i = 0 := by
  unfold score
  have ha : ∑ i, ∑ j, e i j = ∑ i, ∑ j, - e j i :=
    sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => h i j))
  simp only [sum_neg_distrib] at ha
  rw [sum_comm (f := fun i j => e j i)] at ha
  omega

/-- No divisions are needed, including for an empty graph. -/
theorem decompose (h : Skew e) (i j : ι) :
    (Fintype.card ι : ℤ) * e i j = slope (score e) i j + loops e i j := by
  have hi : ∑ k, e k i = - score e i := by
    unfold score
    rw [← sum_neg_distrib]
    exact sum_congr rfl (fun k _ => h k i)
  simp only [loops, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, hi, slope]
  unfold score
  ring

theorem loops_skew (h : Skew e) : Skew (loops e) := by
  intro i j
  have a := decompose h i j
  have b := decompose h j i
  rw [h i j, mul_neg] at a
  unfold slope at a b
  omega

theorem divergence_free (h : Skew e) (i : ι) : score (loops e) i = 0 := by
  have a : ∑ j, (Fintype.card ι : ℤ) * e i j =
      ∑ j, (slope (score e) i j + loops e i j) := sum_congr rfl fun j _ => decompose h i j
  rw [← mul_sum, sum_add_distrib] at a
  simp only [slope, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, net_zero h] at a
  change (Fintype.card ι : ℤ) * score e i =
    (Fintype.card ι : ℤ) * score e i - 0 + score (loops e) i at a
  omega

/-- No potential, even one picked after observing this trial, can see the
residual by contracting with its gradient. -/
theorem orthogonal (h : Skew e) (p : ι → ℤ) :
    ∑ i, ∑ j, slope p i j * loops e i j = 0 := by
  have hz : ∀ i, ∑ j, loops e i j = 0 := divergence_free h
  have hr : ∀ j, ∑ i, loops e i j = 0 := by
    intro j
    calc
      _ = ∑ i, - loops e j i := sum_congr rfl fun i _ => loops_skew h i j
      _ = 0 := by rw [sum_neg_distrib, hz, neg_zero]
  simp only [slope, sub_mul, sum_sub_distrib]
  rw [sum_comm (s := univ) (t := univ) (f := fun i j => p j * loops e i j)]
  simp only [← mul_sum, hz, hr, mul_zero, sum_const_zero, sub_zero]

def energy (a : ι → ι → ℤ) : ℤ := ∑ i, ∑ j, (a i j)^2

theorem budget (h : Skew e) :
    (Fintype.card ι : ℤ)^2 * energy e = energy (slope (score e)) + energy (loops e) := by
  have he (i j : ι) : (Fintype.card ι : ℤ)^2 * (e i j)^2 =
      (slope (score e) i j)^2 + (loops e i j)^2 + 2 * (slope (score e) i j * loops e i j) := by
    rw [← mul_pow, decompose h i j]
    ring
  unfold energy
  simp only [mul_sum, he, sum_add_distrib]
  have hz := congrArg (fun z : ℤ => 2*z) (orthogonal h (score e))
  simp only [mul_sum, mul_zero] at hz
  rw [hz, add_zero]


/-- A label's answer may add any oriented row, even one depending on the
past. The opposite column returns the same payment in reverse. -/
def deposit [DecidableEq ι] (a : ι) (δ : ι → ℤ) (e : ι → ι → ℤ) (i j : ι) : ℤ :=
  e i j + (if i = a then δ j else 0) - (if j = a then δ i else 0)

omit [Fintype ι] in
theorem deposit_skew [DecidableEq ι] (h : Skew e) (a : ι) (δ : ι → ℤ) :
    Skew (deposit a δ e) := by
  intro i j
  unfold deposit
  rw [h i j]
  omega

omit [Fintype ι] in
theorem untouched [DecidableEq ι] (i j : ι) (changes : List (ι × (ι → ℤ)))
    (h : ∀ a ∈ changes, i ≠ a.1 ∧ j ≠ a.1) :
    changes.foldl (fun old d => deposit d.1 d.2 old) e i j = e i j := by
  induction changes generalizing e with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨hi,hj⟩ := h a List.mem_cons_self
    rw [List.foldl_cons, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    simp [deposit, hi, hj]

/-- One new rival changes a prior lead by at most two votes. -/
theorem vote_margin {a b u v n : ℤ} (lead : b + 2*n < a)
    (ha : -n ≤ u) (hb : v ≤ n) : b + v < a + u := by omega

#print axioms budget
#print axioms untouched
#print axioms vote_margin

/-!
## Which exits have evidence at this scale?

A figure records two marginal counts. An exit can occur on the last
turn of a longer sequence. For a single-turn question, what can those
marginals certify about a turn meeting both boundaries? The same proof
works for an internal turn by using the complement of the entrance set.
-/

namespace Boundary

/-- The least intersection forced by the marginal counts. Natural
subtraction already truncates at zero. -/
def forced (n a b : ℕ) : ℕ := a + b - n

theorem sound {α : Type*} [DecidableEq α] {Ω A B : Finset α}
    (ha : A ⊆ Ω) (hb : B ⊆ Ω) :
    forced Ω.card A.card B.card ≤ (A ∩ B).card := by
  have hu : A ∪ B ⊆ Ω := by
    intro i hi
    exact (mem_union.mp hi).elim (fun h => ha h) (fun h => hb h)
  have h₁ := card_le_card hu
  have h₂ := card_union_add_card_inter A B
  unfold forced
  omega

/-- A two by two table. Its cells are both events, the first alone,
the second alone, and neither. -/
def compatible (n a b both : ℕ) : Prop :=
  ∃ left right neither : ℕ,
    a = both + left ∧ b = both + right ∧ n = both + left + right + neither

/-- Sharpness without an independence assumption. Every intermediate
overlap is compatible with exactly the reported marginals. -/
theorem range_of_overlap {n a b x : ℕ} :
    compatible n a b x ↔ forced n a b ≤ x ∧ x ≤ min a b := by
  unfold compatible forced
  constructor
  · rintro ⟨l,r,z,ha,hb,hn⟩
    omega
  · intro h
    exact ⟨a-x, b-x, n+x-(a+b), by omega, by omega, by omega⟩

theorem attained {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    compatible n a b (forced n a b) := by
  rw [range_of_overlap]
  unfold forced
  omega

/-- Forgetting the figure can only weaken the certificate. -/
theorem pooling {α : Type*} (s : Finset α) (n a b : α → ℕ) :
    forced (∑ i ∈ s, n i) (∑ i ∈ s, a i) (∑ i ∈ s, b i) ≤
      ∑ i ∈ s, forced (n i) (a i) (b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [forced]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, sum_insert hi, sum_insert hi]
    unfold forced at ih ⊢
    omega

#print axioms sound
#print axioms range_of_overlap
#print axioms attained
#print axioms pooling
end Boundary

end Holonics.Comparison
