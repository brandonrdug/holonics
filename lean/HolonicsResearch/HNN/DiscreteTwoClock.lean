/-
  Exact two-clock return-delay partition polynomials and phase quadrature.
  Core Lean 4 only: no imports, no `sorry`, no custom axioms.
  Note: no Lean toolchain was available in the authoring session, so this
  file has not been machine-checked yet.
-/

namespace ReturnDelay

/-! ## (1) Homogeneous integer partition polynomial -/

/-- `Z T paths p q = ∑ w * p^tau * q^(T - tau)`, i.e. `q^T * ∑ w * (p/q)^tau`. -/
def Z (T : Nat) : List (Nat × Nat) → Nat → Nat → Nat
  | [], _, _ => 0
  | (w, tau) :: rest, p, q => w * p ^ tau * q ^ (T - tau) + Z T rest p q

/-- Every path has positive weight and delay at most the horizon `T`. -/
def Valid (T : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | (w, tau) :: rest => (0 < w ∧ tau ≤ T) ∧ Valid T rest

/-- `Z` is homogeneous of degree `T`, so comparisons depend only on `p/q`. -/
theorem Z_homogeneous (T k p q : Nat) :
    ∀ paths : List (Nat × Nat), Valid T paths →
      Z T paths (k * p) (k * q) = k ^ T * Z T paths p q
  | [], _ => by simp [Z]
  | (w, tau) :: rest, h => by
    have h' : (0 < w ∧ tau ≤ T) ∧ Valid T rest := h
    have ih := Z_homogeneous T k p q rest h'.2
    have hk : k ^ T = k ^ tau * k ^ (T - tau) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le h'.1.2]
    have key : w * (k ^ tau * p ^ tau) * (k ^ (T - tau) * q ^ (T - tau))
        = k ^ tau * k ^ (T - tau) * (w * p ^ tau * q ^ (T - tau)) := by
      ac_rfl
    show w * (k * p) ^ tau * (k * q) ^ (T - tau) + Z T rest (k * p) (k * q)
        = k ^ T * (w * p ^ tau * q ^ (T - tau) + Z T rest p q)
    rw [ih, Nat.mul_pow, Nat.mul_pow, key, ← hk, Nat.mul_add]

/-! ## (2) Common-delay shift cancellation -/

/-- Add a common delay `c` to every path. -/
def shift (c : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (w, tau) :: rest => (w, tau + c) :: shift c rest

theorem valid_shift (T c : Nat) :
    ∀ paths : List (Nat × Nat), Valid T paths → Valid (T + c) (shift c paths)
  | [], _ => True.intro
  | (w, tau) :: rest, h => by
    have h' : (0 < w ∧ tau ≤ T) ∧ Valid T rest := h
    show (0 < w ∧ tau + c ≤ T + c) ∧ Valid (T + c) (shift c rest)
    exact ⟨⟨h'.1.1, Nat.add_le_add_right h'.1.2 c⟩, valid_shift T c rest h'.2⟩

/-- A common shift multiplies the partition polynomial by exactly `p^c`. -/
theorem Z_shift (T c p q : Nat) :
    ∀ paths : List (Nat × Nat),
      Z (T + c) (shift c paths) p q = p ^ c * Z T paths p q
  | [] => by simp [Z, shift]
  | (w, tau) :: rest => by
    have ih := Z_shift T c p q rest
    have hsub : T + c - (tau + c) = T - tau := by omega
    have key : w * (p ^ tau * p ^ c) * q ^ (T - tau)
        = p ^ c * (w * p ^ tau * q ^ (T - tau)) := by
      ac_rfl
    show w * p ^ (tau + c) * q ^ (T + c - (tau + c)) + Z (T + c) (shift c rest) p q
        = p ^ c * (w * p ^ tau * q ^ (T - tau) + Z T rest p q)
    rw [hsub, ih, Nat.pow_add, key, Nat.mul_add]

theorem pow_pos_of_pos (p : Nat) (hp : 0 < p) : ∀ c : Nat, 0 < p ^ c
  | 0 => by simp
  | c + 1 => by
    rw [Nat.pow_succ]
    exact Nat.mul_pos (pow_pos_of_pos p hp c) hp

/-- A delay common to both populations cancels from every weighted comparison. -/
theorem common_delay_cancel (T c p q X Y : Nat) (A B : List (Nat × Nat))
    (hp : 0 < p) :
    Z (T + c) (shift c A) p q * X ≤ Z (T + c) (shift c B) p q * Y
      ↔ Z T A p q * X ≤ Z T B p q * Y := by
  have hpc : 0 < p ^ c := pow_pos_of_pos p hp c
  rw [Z_shift T c p q A, Z_shift T c p q B,
    Nat.mul_assoc (p ^ c) (Z T A p q) X, Nat.mul_assoc (p ^ c) (Z T B p q) Y]
  constructor
  · intro h
    exact Nat.le_of_mul_le_mul_left h hpc
  · intro h
    exact Nat.mul_le_mul (Nat.le_refl (p ^ c)) h

/-! ## (3) Exact integer double phase crossover -/

def crossA : List (Nat × Nat) := [(3, 1), (8, 3)]
def crossB : List (Nat × Nat) := [(10, 2)]

theorem cross_valid : Valid 3 crossA ∧ Valid 3 crossB := by
  simp [Valid, crossA, crossB]

/-- `z = 1/3`: 35 > 30. -/
theorem crossover_one_third : Z 3 crossA 1 3 > Z 3 crossB 1 3 := by decide

/-- `z = 2/3`: 118 < 120. -/
theorem crossover_two_thirds : Z 3 crossA 2 3 < Z 3 crossB 2 3 := by decide

/-- `z = 4/5`: 812 > 800. -/
theorem crossover_four_fifths : Z 3 crossA 4 5 > Z 3 crossB 4 5 := by decide

/-- The preferred population flips twice as the clock ratio increases. -/
theorem double_crossover :
    Z 3 crossA 1 3 > Z 3 crossB 1 3 ∧
    Z 3 crossA 2 3 < Z 3 crossB 2 3 ∧
    Z 3 crossA 4 5 > Z 3 crossB 4 5 :=
  ⟨crossover_one_third, crossover_two_thirds, crossover_four_fifths⟩

/-! ## (4) Discrete dispersion / Cauchy-Schwarz inequality -/

/-- `∑ w` -/
def mass : List (Nat × Nat) → Nat
  | [] => 0
  | (w, _) :: rest => w + mass rest

/-- `∑ w * tau` -/
def moment1 : List (Nat × Nat) → Nat
  | [] => 0
  | (w, tau) :: rest => w * tau + moment1 rest

/-- `∑ w * tau^2` -/
def moment2 : List (Nat × Nat) → Nat
  | [] => 0
  | (w, tau) :: rest => w * tau ^ 2 + moment2 rest

theorem two_mul_le_aux (t d : Nat) :
    2 * (t * (t + d)) ≤ (t + d) * (t + d) + t * t := by
  have e1 : t * (t + d) = t * t + t * d := Nat.mul_add t t d
  have e2 : (t + d) * (t + d) = t * t + t * d + (t * d + d * d) := by
    rw [Nat.mul_add (t + d) t d, Nat.add_mul t d t, Nat.add_mul t d d,
      Nat.mul_comm d t]
  rw [e1, e2]
  omega

/-- `2tu ≤ u² + t²` in `Nat`. -/
theorem two_mul_le (t u : Nat) : 2 * (t * u) ≤ u * u + t * t := by
  rcases Nat.le_total t u with h | h
  · obtain ⟨d, rfl⟩ := Nat.le.dest h
    exact two_mul_le_aux t d
  · obtain ⟨d, rfl⟩ := Nat.le.dest h
    rw [Nat.mul_comm (u + d) u, Nat.add_comm (u * u) ((u + d) * (u + d))]
    exact two_mul_le_aux u d

/-- Subtraction-free form of `0 ≤ ∑ w * (tau - t)^2`. -/
theorem cross_bound (t : Nat) :
    ∀ l : List (Nat × Nat),
      2 * (t * moment1 l) ≤ moment2 l + mass l * (t * t)
  | [] => by simp [mass, moment1, moment2]
  | (w, u) :: r => by
    have ih := cross_bound t r
    have h : w * (2 * (t * u)) ≤ w * (u * u + t * t) :=
      Nat.mul_le_mul (Nat.le_refl w) (two_mul_le t u)
    rw [Nat.mul_left_comm w 2 (t * u), Nat.mul_add w (u * u) (t * t)] at h
    have e1 : t * (w * u + moment1 r) = w * (t * u) + t * moment1 r := by
      rw [Nat.mul_add t (w * u) (moment1 r), Nat.mul_left_comm t w u]
    have e2 : (w + mass r) * (t * t) = w * (t * t) + mass r * (t * t) :=
      Nat.add_mul w (mass r) (t * t)
    show 2 * (t * (w * u + moment1 r))
        ≤ (w * u ^ 2 + moment2 r) + (w + mass r) * (t * t)
    rw [Nat.pow_two u, e1, e2]
    omega

theorem dispersion_step (w u m0 m1 m2 : Nat)
    (ih : m1 * m1 ≤ m0 * m2)
    (hc : 2 * (u * m1) ≤ m2 + m0 * (u * u)) :
    (w * u + m1) ^ 2 ≤ (w + m0) * (w * u ^ 2 + m2) := by
  have h : w * (2 * (u * m1)) ≤ w * (m2 + m0 * (u * u)) :=
    Nat.mul_le_mul (Nat.le_refl w) hc
  rw [Nat.mul_left_comm w 2 (u * m1), Nat.mul_add w m2 (m0 * (u * u))] at h
  have f1 : w * u * (w * u) = w * (w * (u * u)) := by ac_rfl
  have f2 : m1 * (w * u) = w * (u * m1) := by ac_rfl
  have f3 : w * u * m1 = w * (u * m1) := Nat.mul_assoc w u m1
  have e1 : (w * u + m1) * (w * u + m1)
      = w * (w * (u * u)) + w * (u * m1) + (w * (u * m1) + m1 * m1) := by
    rw [Nat.mul_add (w * u + m1) (w * u) m1, Nat.add_mul (w * u) m1 (w * u),
      Nat.add_mul (w * u) m1 m1, f1, f2, f3]
  have e2 : (w + m0) * (w * (u * u) + m2)
      = w * (w * (u * u)) + w * (m0 * (u * u)) + (w * m2 + m0 * m2) := by
    rw [Nat.mul_add (w + m0) (w * (u * u)) m2, Nat.add_mul w m0 (w * (u * u)),
      Nat.add_mul w m0 m2, Nat.mul_left_comm m0 w (u * u)]
  rw [Nat.pow_two (w * u + m1), Nat.pow_two u, e1, e2]
  omega

/-- `(∑ w * tau)^2 ≤ (∑ w) * (∑ w * tau^2)`: nonnegative delay variance. -/
theorem dispersion :
    ∀ l : List (Nat × Nat), moment1 l ^ 2 ≤ mass l * moment2 l
  | [] => by decide
  | (w, u) :: r => by
    have ih := dispersion r
    rw [Nat.pow_two (moment1 r)] at ih
    show (w * u + moment1 r) ^ 2 ≤ (w + mass r) * (w * u ^ 2 + moment2 r)
    exact dispersion_step w u (mass r) (moment1 r) (moment2 r) ih (cross_bound u r)

/-! ## (5) Gaussian integers and 4-beat phase quadrature -/

/-- `(a, b)` represents `a + b*i`. -/
abbrev Gauss := Int × Int

def gadd (x y : Gauss) : Gauss := (x.1 + y.1, x.2 + y.2)

def gmul (x y : Gauss) : Gauss :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

def gpow (z : Gauss) : Nat → Gauss
  | 0 => (1, 0)
  | n + 1 => gmul (gpow z n) z

/-- `∑ w * z^tau` over the Gaussian integers. -/
def evalGauss : List (Nat × Nat) → Gauss → Gauss
  | [], _ => (0, 0)
  | (w, tau) :: rest, z =>
    gadd (gmul (Int.ofNat w, 0) (gpow z tau)) (evalGauss rest z)

/-- The quarter-turn unit `i`. -/
def gi : Gauss := (0, 1)

def quadA : List (Nat × Nat) := [(1, 1), (1, 3)]
def quadB : List (Nat × Nat) := [(2, 2)]

theorem gi_sq : gmul gi gi = ((-1, 0) : Gauss) := by decide

theorem gi_four_beat : gpow gi 4 = ((1, 0) : Gauss) := by decide

/-- Complete destructive cancellation. -/
theorem quadA_cancels : evalGauss quadA gi = ((0, 0) : Gauss) := by decide

/-- Complete reinforcement. -/
theorem quadB_reinforces : evalGauss quadB gi = ((-2, 0) : Gauss) := by decide

theorem quad_same_mass : mass quadA = 2 ∧ mass quadB = 2 := by decide

theorem quad_same_exposure : moment1 quadA = 4 ∧ moment1 quadB = 4 := by decide

/-- Equal mass and equal exposure, yet separated by phase at the quarter turn. -/
theorem phase_quadrature_separation :
    (mass quadA = 2 ∧ mass quadB = 2) ∧
    (moment1 quadA = 4 ∧ moment1 quadB = 4) ∧
    evalGauss quadA gi = ((0, 0) : Gauss) ∧
    evalGauss quadB gi = ((-2, 0) : Gauss) :=
  ⟨quad_same_mass, quad_same_exposure, quadA_cancels, quadB_reinforces⟩

end ReturnDelay

/-! ## Axiom audit -/

#print axioms ReturnDelay.Z_homogeneous
#print axioms ReturnDelay.valid_shift
#print axioms ReturnDelay.Z_shift
#print axioms ReturnDelay.common_delay_cancel
#print axioms ReturnDelay.cross_valid
#print axioms ReturnDelay.crossover_one_third
#print axioms ReturnDelay.crossover_two_thirds
#print axioms ReturnDelay.crossover_four_fifths
#print axioms ReturnDelay.double_crossover
#print axioms ReturnDelay.cross_bound
#print axioms ReturnDelay.dispersion
#print axioms ReturnDelay.quadA_cancels
#print axioms ReturnDelay.quadB_reinforces
#print axioms ReturnDelay.phase_quadrature_separation
