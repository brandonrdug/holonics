/- Pure Lean 4 core (zero Mathlib imports, zero sorry, zero custom axioms).
   Integrates Astra's Phase 9 consultation Witness theorems with Stage 9.A
   production receiver-equivalence, incidence-separation, and post-rest exit
   conservation invariants. -/
set_option autoImplicit false

namespace HolonicsResearch.HNN.ReceiverWitness

/-- A finite list of resolved witnesses. A censored window is not a return. -/
def fiber {X R : Type} [DecidableEq R] (π : X → R) (m : X → Nat) (r : R) : List X → Nat
  | [] => 0
  | x :: xs => (if π x = r then m x else 0) + fiber π m r xs

/-- Lifting a role-only potential onto physical paths commutes with summing to that role. -/
theorem push_potential {X R : Type} [DecidableEq R] (π : X → R) (m : X → Nat)
    (v : R → Nat) (r : R) (xs : List X) :
    fiber π (fun x => m x * v (π x)) r xs = fiber π m r xs * v r := by
  induction xs with
  | nil => simp [fiber]
  | cons x xs ih =>
    by_cases h : π x = r <;> simp [fiber, ih, h, Nat.add_mul]

/-- Reweighting a role leaves all within-role conditional spelling odds invariant. -/
theorem conditional_odds {X R : Type} (π : X → R) (m : X → Nat)
    (v : R → Nat) (x y : X) (h : π x = π y) :
    (m x * v (π x)) * m y = (m y * v (π y)) * m x := by
  rw [h]
  ac_rfl

/-- Reference list of observed competing deadlines in actual opportunity ticks.
    A return must beat the competing deadline; ties go to the competitor. -/
def survivors (t : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => (if t < d then 1 else 0) + survivors t ds

/-- Competing-deadline survival counts are monotonically nonincreasing in age. -/
theorem decreasing (s t : Nat) (h : s ≤ t) (ds : List Nat) :
    survivors t ds ≤ survivors s ds := by
  induction ds with
  | nil => simp [survivors]
  | cons d ds ih =>
    simp only [survivors]
    split <;> split <;> omega

/-- Positive scaled linear kernels (integer Dirichlet weights, nonnegative clock masks)
    satisfy exact raw-score additivity under concatenation. -/
def score (k : Nat → Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => k d + score k ds

theorem glue (k : Nat → Nat) (a b : List Nat) :
    score k (a ++ b) = score k a + score k b := by
  induction a with
  | nil => simp [score]
  | cons d ds ih => simp [score, ih, Nat.add_assoc]

/-- Flat 1-cell reserve per live port can shift an untouched cumulative boundary
    when an unrelated exit splits: (5,1,2) -> (5,1,1,1) at W = 65536 moves 40959 -> 40958. -/
def endpoint (w n i s z : Nat) := i + (w - n) * s / z

theorem moved_digit :
    endpoint 65536 3 1 5 8 = 40959 ∧ endpoint 65536 4 1 5 8 = 40958 ∧
    endpoint 65536 3 2 6 8 = 49151 ∧ endpoint 65536 4 2 6 8 = 49151 := by decide

theorem insufficient_arc (a b w : Nat) (ha : 0 < a) (hb : 0 < b) (hw : w = 1) :
    a + b ≠ w := by omega

/-- Coordinates in order 000, 001, 010, 011, 100, 101, 110, 111.
    Preserving all three pairwise count tables fixes the twelve axis-parallel line sums,
    leaving exactly one free joint parity coordinate t*(1,-1,-1,1,-1,1,1,-1). -/
def lines (a b c d e f g h : Int) : Prop :=
  a + b = 0 ∧ c + d = 0 ∧ e + f = 0 ∧ g + h = 0 ∧
  a + c = 0 ∧ b + d = 0 ∧ e + g = 0 ∧ f + h = 0 ∧
  a + e = 0 ∧ b + f = 0 ∧ c + g = 0 ∧ d + h = 0

theorem one_missing_coordinate (a b c d e f g h : Int) :
    lines a b c d e f g h ↔
    b = -a ∧ c = -a ∧ d = a ∧ e = -a ∧ f = a ∧ g = a ∧ h = -a := by
  unfold lines
  omega

/-- Equal pair counts can have completely disjoint joint supports (even vs odd parity). -/
theorem parity : lines 1 (-1) (-1) 1 (-1) 1 1 (-1) := by
  rw [one_missing_coordinate]
  decide

/-- Any product of three pairwise potentials obeys the exact even/odd parity-product identity. -/
theorem pair_product (a b c d e f g h i j k l : Nat) :
    (a * e * i) * (b * f * l) * (c * h * j) * (d * g * k) =
    (a * f * j) * (b * e * k) * (c * g * i) * (d * h * l) := by ac_rfl

/-- Literal-first boundary-prefix lookup: projected identity never overrides a live literal witness. -/
def resolveIdentity {R : Type} (lit proj : Option R) : Option R :=
  match lit with
  | some r => some r
  | none => proj

theorem literal_precedes_projection {R : Type} (r : R) (proj : Option R) :
    resolveIdentity (some r) proj = some r := rfl

theorem projection_fires_only_when_literal_absent {R : Type} (proj : Option R) :
    resolveIdentity none proj = proj := rfl

/-- Four-way opening incidence tag for unary projection keys (causal.h). -/
inductive ContactTag where
  | absent
  | repeatSelf
  | sharedPair
  | separate
  deriving DecidableEq

/-- Incidence evaluation relative to a single active actor and a live same-opening pair (a, b). -/
def pairContact {R : Type} [DecidableEq R] (actor cand a b : R) : ContactTag :=
  if actor = cand then ContactTag.repeatSelf
  else if (a = actor ∧ b = cand) ∨ (b = actor ∧ a = cand) then ContactTag.sharedPair
  else ContactTag.separate

/-- Exchanging who acts in a live pair (a, b) strictly separates the unary incidence key:
    the actor maps to repeatSelf while the partner maps to sharedPair. -/
theorem incidence_separates_swap {R : Type} [DecidableEq R] (a b : R) (hne : a ≠ b) :
    pairContact a a a b = ContactTag.repeatSelf ∧
    pairContact a b a b = ContactTag.sharedPair ∧
    pairContact b b a b = ContactTag.repeatSelf ∧
    pairContact b a a b = ContactTag.sharedPair ∧
    pairContact a a a b ≠ pairContact a b a b := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [pairContact]
  · simp [pairContact, hne]
  · simp [pairContact]
  · simp [pairContact, Ne.symm hne]
  · simp [pairContact, hne]

/-- Exact 3-class post-rest exit budget conservation (space, break, other) with carried phase:
    when other-class weight is zero, zero budget leaks to glued non-boundary continuations
    while the total conserved budget equals `rem`. -/
def exitBudgets (rem m0 m1 m2 : Nat) : Nat × Nat × Nat :=
  let tot := m0 + m1 + m2
  if tot = 0 then (0, 0, 0)
  else
    let d0 := m0 * rem
    let b0 := d0 / tot
    let p0 := d0 % tot
    let d1 := m1 * rem + p0
    let b1 := d1 / tot
    let p1 := d1 % tot
    let d2 := m2 * rem + p1
    let b2 := d2 / tot
    (b0, b1, b2)

theorem exit_budgets_zero_other (rem m0 m1 : Nat) (hpos : 0 < m0 + m1) :
    let (b0, b1, b2) := exitBudgets rem m0 m1 0
    b2 = 0 ∧ b0 + b1 + b2 = rem := by
  have hne : m0 + m1 ≠ 0 := by omega
  simp only [exitBudgets, Nat.add_zero, hne, ite_false, Nat.zero_mul, Nat.zero_add]
  have hlt : (m1 * rem + (m0 * rem) % (m0 + m1)) % (m0 + m1) < m0 + m1 := Nat.mod_lt _ hpos
  have h0 : m0 * rem = (m0 + m1) * (m0 * rem / (m0 + m1)) + (m0 * rem) % (m0 + m1) :=
    (Nat.div_add_mod _ _).symm
  have h1 : m1 * rem + (m0 * rem) % (m0 + m1) =
      (m0 + m1) * ((m1 * rem + (m0 * rem) % (m0 + m1)) / (m0 + m1)) +
      (m1 * rem + (m0 * rem) % (m0 + m1)) % (m0 + m1) :=
    (Nat.div_add_mod _ _).symm
  have hsum : (m0 + m1) * rem = m0 * rem + m1 * rem := Nat.add_mul m0 m1 rem
  have hdiv0 : ((m1 * rem + (m0 * rem) % (m0 + m1)) % (m0 + m1)) / (m0 + m1) = 0 :=
    Nat.div_eq_of_lt hlt
  have hmod0 : (m1 * rem + (m0 * rem) % (m0 + m1)) % (m0 + m1) = 0 := by
    have hcomb : (m0 + m1) * rem =
        (m0 + m1) * (m0 * rem / (m0 + m1) + (m1 * rem + (m0 * rem) % (m0 + m1)) / (m0 + m1)) +
        (m1 * rem + (m0 * rem) % (m0 + m1)) % (m0 + m1) := by
      rw [Nat.mul_add]
      omega
    have hrem : ((m0 + m1) * rem) % (m0 + m1) = 0 := Nat.mul_mod_right (m0 + m1) rem
    rw [hcomb, Nat.mul_add_mod] at hrem
    rwa [Nat.mod_eq_of_lt hlt] at hrem
  refine ⟨hdiv0, ?_⟩
  rw [hdiv0, Nat.add_zero]
  have hcomb : (m0 + m1) * rem =
      (m0 + m1) * (m0 * rem / (m0 + m1) + (m1 * rem + (m0 * rem) % (m0 + m1)) / (m0 + m1)) := by
    rw [Nat.mul_add]
    omega
  exact (Nat.mul_left_cancel hpos hcomb).symm

#print axioms push_potential
#print axioms conditional_odds
#print axioms one_missing_coordinate
#print axioms literal_precedes_projection
#print axioms projection_fires_only_when_literal_absent
#print axioms incidence_separates_swap
#print axioms exit_budgets_zero_other

end HolonicsResearch.HNN.ReceiverWitness
