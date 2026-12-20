import HolonicsResearch.HNN.Placement

/-!
# What must be lost on the way to another order?

List, for each A, the number of B records to its left. An order is a
nondecreasing list. Swapping adjacent unlike records moves one coordinate
by one. By Placement.squareSum its change in score is the change of that
column's strip. Charge the loss on each individual step, without refunding
past losses when a better state is reached.

The distance below is directional. Its value is a lower bound with
arbitrary exclusions, and is attained in their absence. In particular it
costs nothing exactly when none of the crossed squares is adverse.
-/

namespace Holonics.Friction
open Finset

abbrev Line := ℕ → ℤ

def fall (f : Line) (k : ℕ) := (f k - f (k+1)).toNat
def toll (f : Line) (n : ℕ) := ∑ k ∈ range n, fall f k

theorem growing (f : Line) : Monotone (toll f) := by
  apply monotone_nat_of_le_succ
  intro n
  simp [toll,sum_range_succ]

def cost (f : Line) (a b : ℕ) :=
  (toll f b - toll f a) + (toll (-f) a - toll (-f) b)

@[simp] theorem still (f : Line) (a : ℕ) : cost f a a = 0 := by simp [cost]

theorem reverse (f : Line) (a b : ℕ) : cost (-f) b a = cost f a b := by
  simp [cost,add_comm]

theorem single (f : Line) (a : ℕ) : cost f a (a+1) = fall f a := by
  simp [cost,toll,sum_range_succ]

theorem triangle (f : Line) (a b c : ℕ) : cost f a c ≤ cost f a b + cost f b c := by
  unfold cost
  omega

theorem between (f : Line) {a b c : ℕ} (h : a ≤ b ∧ b ≤ c ∨ c ≤ b ∧ b ≤ a) :
    cost f a c = cost f a b + cost f b c := by
  unfold cost
  rcases h with ⟨h,k⟩|⟨h,k⟩ <;>
    have e := growing f h <;> have r := growing f k <;>
    have s := growing (-f) h <;> have t := growing (-f) k <;> omega

theorem climb {f : Line} {a b : ℕ} (hab : a ≤ b) :
    cost f a b = 0 ↔ ∀ k, a ≤ k → k < b → f k ≤ f (k+1) := by
  induction b, hab using Nat.le_induction with
  | base => simp; omega
  | succ b hb ih =>
    rw [between f (.inl ⟨hb, Nat.le_succ b⟩),single,Nat.add_eq_zero_iff,ih]
    unfold fall
    constructor
    · rintro ⟨h,e⟩ k le lt
      by_cases p : k = b
      · subst k; omega
      · exact h k le (by omega)
    · intro h
      have := h b hb (by omega)
      exact ⟨fun k hk le => h k hk (by omega),by omega⟩

theorem swap {a b : Holonics.Placement.Field} (i j : ℕ) :
    fall (Holonics.Placement.strip a b i) j =
      (-Holonics.Placement.curl a b i j).toNat := by
  simp [fall,Holonics.Placement.strip,sum_range_succ]

variable {ι : Type*} [Fintype ι]

def distance (f : ι → Line) (p q : ι → ℕ) := ∑ i, cost (f i) (p i) (q i)

@[simp] theorem self (f : ι → Line) (p : ι → ℕ) : distance f p p = 0 := by
  simp [distance]

theorem backwards (f : ι → Line) (p q : ι → ℕ) :
    distance (-f) q p = distance f p q := by
  simp [distance,reverse]

theorem transit (f : ι → Line) (p q r : ι → ℕ) :
    distance f p r ≤ distance f p q + distance f q r := by
  unfold distance
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => triangle _ _ _ _

theorem straight (f : ι → Line) {p q r : ι → ℕ}
    (h : ∀ i, p i ≤ q i ∧ q i ≤ r i ∨ r i ≤ q i ∧ q i ≤ p i) :
    distance f p r = distance f p q + distance f q r := by
  unfold distance
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => between _ (h i)

variable [LinearOrder ι] {m : ℕ}

def Legal (m : ℕ) (p : ι → ℕ) := Monotone p ∧ ∀ i, p i ≤ m

/-- The endpoints of every step are actual interleavings.
The charge is determined directly by the old and new score. -/
inductive Walk (m : ℕ) (f : ι → Line) : (ι → ℕ) → (ι → ℕ) → ℕ → Prop
  | nil {p} : Legal m p → Walk m f p p 0
  | step {p q} (i : ι) : Legal m p → Legal m q →
      (p i + 1 = q i ∨ q i + 1 = p i) → (∀ j, j ≠ i → p j = q j) →
      Walk m f p q (f i (p i) - f i (q i)).toNat
  | join {p q r a b} : Walk m f p q a → Walk m f q r b → Walk m f p r (a+b)

variable {f : ι → Line} {p q : ι → ℕ} {n : ℕ}

omit [LinearOrder ι] in
theorem one (f : ι → Line) (i : ι) (adj : p i + 1 = q i ∨ q i + 1 = p i)
    (eq : ∀ j, j ≠ i → p j = q j) :
    distance f p q = (f i (p i) - f i (q i)).toNat := by
  unfold distance
  rw [sum_eq_single i (fun j _ hj => by rw [eq j hj,still]) (by simp)]
  rcases adj with h|h
  · rw [← h,single]; rfl
  · rw [← h,← reverse,single]
    simp [fall,sub_eq_add_neg,add_comm]

theorem bound (w : Walk m f p q n) : distance f p q ≤ n := by
  induction w with
  | nil => simp
  | step i _ _ adj eq => exact (one f i adj eq).le
  | join _ _ a b => exact (transit f _ _ _).trans (Nat.add_le_add a b)

omit [Fintype ι] in
theorem turn (w : Walk m f p q n) : Walk m (-f) q p n := by
  induction w with
  | nil h => exact .nil h
  | step i hp hq adj eq =>
    simpa [sub_eq_add_neg,add_comm] using
      (Walk.step (f := -f) i hq hp adj.symm (fun j h => (eq j h).symm))
  | join _ _ a b => rw [add_comm]; exact .join b a

/-- Move the earliest A still too far right. No earlier A can block it. -/
theorem lower (f : ι → Line) {p : ι → ℕ} (hp : Legal m p) (hq : Legal m q) (le : q ≤ p) :
    Walk m f p q (distance f p q) := by
  by_cases done : p = q
  · subst p; rw [self]; exact .nil hq
  have ne : (univ.filter (fun i => q i < p i)).Nonempty := by
    by_contra h
    apply done
    exact le_antisymm (fun i => le_of_not_gt fun e => h ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩⟩) le
  let i := (univ.filter (fun j => q j < p j)).min' ne
  have hi : q i < p i := (mem_filter.mp (min'_mem _ ne)).2
  have before (j) (h : j < i) : p j ≤ q j := by
    by_contra! gt
    exact (not_le_of_gt h) (min'_le _ j (mem_filter.mpr ⟨mem_univ _,gt⟩))
  let r (j) := if j = i then p j - 1 else p j
  have ri : r i + 1 = p i := by simp [r]; omega
  have eq (j) (h : j ≠ i) : p j = r j := by simp [r,h]
  have qr : q ≤ r := by
    intro j
    by_cases h : j = i
    · subst j; exact Nat.le_of_lt_succ (by rwa [Nat.succ_eq_add_one,ri])
    · rw [← eq j h]; exact le j
  have rp : r ≤ p := by
    intro j
    by_cases h : j = i
    · subst j; rw [← ri]; exact Nat.le_succ _
    · exact (eq j h).ge
  have hr : Legal m r := by
    refine ⟨?_,fun j => (rp j).trans (hp.2 j)⟩
    intro j k h
    rcases h.eq_or_lt with e|lt
    · rw [e]
    by_cases hk : k = i
    · subst k; exact (rp j).trans ((before j lt).trans ((hq.1 lt.le).trans (qr i)))
    · exact (rp j).trans ((hp.1 h).trans (eq k hk).le)
  have less : ∑ j, r j < ∑ j, p j :=
    sum_lt_sum (fun j _ => rp j) ⟨i,mem_univ _,by omega⟩
  rw [straight f (q := r) (fun j => .inr ⟨qr j,rp j⟩),one f i (.inr ri) eq]
  exact .join (.step i hp hr (.inr ri) eq) (lower f hr hq qr)
termination_by ∑ j, p j

theorem attain (f : ι → Line) (hp : Legal m p) (hq : Legal m q) :
    Walk m f p q (distance f p q) := by
  let r := p ⊓ q
  have hr : Legal m r := ⟨hp.1.inf hq.1,fun i => (min_le_left _ _).trans (hp.2 i)⟩
  have straight' : distance f p q = distance f p r + distance f r q :=
    straight f fun i => by change _ ≤ min _ _ ∧ _ ∨ _ ≤ min _ _ ∧ _; simp [r]; omega
  have up := turn (lower (-f) hq hr inf_le_right)
  rw [neg_neg,backwards] at up
  rw [straight']
  exact .join (lower f hp hr inf_le_left) up

theorem minimum (f : ι → Line) (hp : Legal m p) (hq : Legal m q) :
    IsLeast {a | Walk m f p q a} (distance f p q) :=
  ⟨attain f hp hq,fun _ h => bound h⟩

theorem free (f : ι → Line) (hp : Legal m p) (hq : Legal m q) :
    Walk m f p q 0 ↔ ∀ i, cost (f i) (p i) (q i) = 0 := by
  have h : distance f p q = 0 ↔ ∀ i, cost (f i) (p i) (q i) = 0 := by
    simp [distance]
  rw [← h]
  exact ⟨fun w => Nat.eq_zero_of_le_zero (bound w),fun e => e ▸ attain f hp hq⟩

#print axioms climb
#print axioms swap
#print axioms minimum
#print axioms free
end Holonics.Friction
