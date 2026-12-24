/-
  Pitch-clock lattices: (1) torsion-freeness and non-splitting, (2) gauge-invariant holonomy.
  Core Lean only: no imports, no `sorry`, no custom axioms.
-/

set_option autoImplicit false

namespace PitchClock

abbrev Pitch := Int × Int × Int
abbrev State := Pitch × Int

abbrev origin : State := ((0, 0, 0), 0)

/-- Scalar multiple `n • (p, t)`. -/
abbrev smul (n : Int) (x : State) : State :=
  ((n * x.1.1, n * x.1.2.1, n * x.1.2.2), n * x.2)

/-- `(p, t) ~ (p + k*h, t + k*M)` for some integer `k`. -/
def Rel (h : Pitch) (M : Nat) (x y : State) : Prop :=
  ∃ k : Int,
    y.1.1 = x.1.1 + k * h.1 ∧
    y.1.2.1 = x.1.2.1 + k * h.2.1 ∧
    y.1.2.2 = x.1.2.2 + k * h.2.2 ∧
    y.2 = x.2 + k * (M : Int)

theorem rel_refl (h : Pitch) (M : Nat) (x : State) : Rel h M x x := by
  refine ⟨0, ?_, ?_, ?_, ?_⟩ <;> omega

theorem rel_symm {h : Pitch} {M : Nat} {x y : State}
    (H : Rel h M x y) : Rel h M y x := by
  obtain ⟨k, h1, h2, h3, h4⟩ := H
  refine ⟨-k, ?_, ?_, ?_, ?_⟩ <;> rw [Int.neg_mul] <;> omega

theorem rel_trans {h : Pitch} {M : Nat} {x y z : State}
    (H : Rel h M x y) (K : Rel h M y z) : Rel h M x z := by
  obtain ⟨k, h1, h2, h3, h4⟩ := H
  obtain ⟨l, k1, k2, k3, k4⟩ := K
  refine ⟨k + l, ?_, ?_, ?_, ?_⟩ <;> rw [Int.add_mul] <;> omega

def clockSetoid (h : Pitch) (M : Nat) : Setoid State :=
  ⟨Rel h M, ⟨rel_refl h M, rel_symm, rel_trans⟩⟩

/-! ### (1) Torsion-freeness and non-splitting -/

theorem cancel {n a b j k : Int} (hn : n ≠ 0) (hk : k = n * j)
    (H : 0 = n * a + k * b) : 0 = a + j * b := by
  subst hk
  have e : n * (a + j * b) = 0 := by
    rw [Int.mul_add, ← Int.mul_assoc]
    exact H.symm
  exact ((Int.mul_eq_zero.mp e).resolve_left hn).symm

/-- The quotient is torsion-free: `n • x ~ 0` with `n ≠ 0` forces `x ~ 0`. -/
theorem torsion_free (h : Pitch) (M : Nat) (hh : h.2.2 = 1 ∨ h.2.2 = -1)
    (n : Int) (hn : n ≠ 0) (x : State)
    (H : Rel h M (smul n x) origin) : Rel h M x origin := by
  obtain ⟨k, h1, h2, h3, h4⟩ : ∃ k : Int,
      0 = n * x.1.1 + k * h.1 ∧
      0 = n * x.1.2.1 + k * h.2.1 ∧
      0 = n * x.1.2.2 + k * h.2.2 ∧
      0 = n * x.2 + k * (M : Int) := H
  obtain ⟨j, hk⟩ : ∃ j : Int, k = n * j := by
    have h3' := h3
    rcases hh with e | e <;> rw [e] at h3'
    · exact ⟨-x.1.2.2, by rw [Int.mul_neg]; omega⟩
    · exact ⟨x.1.2.2, by omega⟩
  exact ⟨j, cancel hn hk h1, cancel hn hk h2, cancel hn hk h3, cancel hn hk h4⟩

/-- No non-trivial class is killed by the clock modulus `M`. -/
theorem no_order_M (h : Pitch) (M : Nat) (hM : 2 ≤ M)
    (hh : h.2.2 = 1 ∨ h.2.2 = -1) (x : State)
    (H : Rel h M (smul (M : Int) x) origin) : Rel h M x origin :=
  torsion_free h M hh (M : Int) (by omega) x H

/-- The same statement, phrased in the actual quotient type. -/
theorem no_order_M_quotient (h : Pitch) (M : Nat) (hM : 2 ≤ M)
    (hh : h.2.2 = 1 ∨ h.2.2 = -1) (x : State)
    (H : Quotient.mk (clockSetoid h M) (smul (M : Int) x)
       = Quotient.mk (clockSetoid h M) origin) :
    Quotient.mk (clockSetoid h M) x = Quotient.mk (clockSetoid h M) origin :=
  Quotient.sound (s := clockSetoid h M)
    (no_order_M h M hM hh x (Quotient.exact (s := clockSetoid h M) H))

/-- A splitting of `0 → ℤ³ → G → ℤ/M → 0` amounts to a lift `x` of the generator
    `1 : ℤ/M` (clock coordinate `≡ 1 mod M`) satisfying `M • x ~ 0`. -/
def Splits (h : Pitch) (M : Nat) : Prop :=
  ∃ x : State, Rel h M (smul (M : Int) x) origin ∧ ∃ c : Int, x.2 = 1 + c * (M : Int)

theorem not_splits (h : Pitch) (M : Nat) (hM : 2 ≤ M)
    (hh : h.2.2 = 1 ∨ h.2.2 = -1) : ¬ Splits h M := by
  intro hs
  obtain ⟨x, H, c, hc⟩ := hs
  obtain ⟨j, _, _, _, hj⟩ := no_order_M h M hM hh x H
  have hj' : 0 = x.2 + j * (M : Int) := hj
  have e : (M : Int) * (-(c + j)) = 1 := by
    rw [Int.mul_neg, Int.mul_comm, Int.add_mul]
    omega
  have d : (M : Int) ∣ 1 := ⟨-(c + j), e.symm⟩
  have hle : (M : Int) ≤ 1 := Int.le_of_dvd (by decide) d
  omega

/-- The syntonic comma `81/80 = 2^(-4) * 3^4 * 5^(-1)`. -/
def comma : Pitch := (-4, 4, -1)

theorem comma_no_order_M (M : Nat) (hM : 2 ≤ M) (x : State)
    (H : Rel comma M (smul (M : Int) x) origin) : Rel comma M x origin :=
  no_order_M comma M hM (Or.inr rfl) x H

theorem comma_not_splits (M : Nat) (hM : 2 ≤ M) : ¬ Splits comma M :=
  not_splits comma M hM (Or.inr rfl)

/-! ### (2) Discrete Stokes: holonomy is coboundary-invariant -/

/-- `holonomy A n = A 0 + A 1 + ... + A (n-1)`. -/
def holonomy (A : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => holonomy A n + A n

/-- Shift of `A` by the discrete coboundary of `phi`. -/
def gauge (A phi : Nat → Int) : Nat → Int :=
  fun i => A i + phi (i + 1) - phi i

/-- Open-path Stokes formula: only the boundary terms survive. -/
theorem holonomy_gauge (A phi : Nat → Int) (n : Nat) :
    holonomy (gauge A phi) n = holonomy A n + phi n - phi 0 := by
  induction n with
  | zero =>
    change (0 : Int) = 0 + phi 0 - phi 0
    omega
  | succ n ih =>
    change holonomy (gauge A phi) n + (A n + phi (n + 1) - phi n)
      = holonomy A n + A n + phi (n + 1) - phi 0
    omega

/-- On a closed loop (`phi n = phi 0`) the holonomy is gauge invariant. -/
theorem holonomy_invariant (A phi : Nat → Int) (n : Nat) (hcyc : phi n = phi 0) :
    holonomy (gauge A phi) n = holonomy A n := by
  rw [holonomy_gauge]
  omega

#print axioms holonomy_gauge
#print axioms holonomy_invariant

end PitchClock
