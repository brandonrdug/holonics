/-
  Bounded-memory compression bounds for binary policy admission mixtures,
  adjacent retention-count bin merging, and right-censoring invariance.
  Pure Lean 4 core (Init/Nat): zero Mathlib imports, zero sorry, zero custom axioms.
-/

namespace BoundedAdmission

/-! ### Part 1: Fixed-Grid O(M) Exact Integer Mixture Dominance -/

/-- Exact integer weight of grid point `j / M` across a list of episodes `(p_i, q_i)`
    scaled by `M` at each episode to avoid fractions:
    `∏ ((M - j) * p_i + j * q_i)`. -/
def gridWeight (M j : Nat) : List (Nat × Nat) → Nat
  | [] => 1
  | (p, q) :: rest => ((M - j) * p + j * q) * gridWeight M j rest

/-- Sum of `f 0 + f 1 + ... + f k` in `Nat`. -/
def sumUpTo : Nat → (Nat → Nat) → Nat
  | 0, f => f 0
  | k + 1, f => sumUpTo k f + f (k + 1)

/-- Total unnormalized fixed-grid mixture mass over `j = 0 .. M`. -/
def gridTotal (M : Nat) (eps : List (Nat × Nat)) : Nat :=
  sumUpTo M (fun j => gridWeight M j eps)

theorem term_le_sumUpTo : ∀ (k j : Nat) (f : Nat → Nat),
    j ≤ k → f j ≤ sumUpTo k f
  | 0, j, f, hj => by
    have h0 : j = 0 := by omega
    subst h0
    exact Nat.le_refl _
  | k + 1, j, f, hj => by
    unfold sumUpTo
    by_cases h : j = k + 1
    · subst h
      exact Nat.le_add_left _ _
    · have hj' : j ≤ k := by omega
      exact Nat.le_trans (term_le_sumUpTo k j f hj') (Nat.le_add_right _ _)

/-- Exact O(M)-memory dominance: every grid point `j ≤ M` is bounded by the
    uniform fixed-grid mixture `gridTotal M eps` (ideal excess code length ≤ ln(M+1)
    with constant O(M) memory, independent of episode count `n`). -/
theorem grid_dominance (M j : Nat) (eps : List (Nat × Nat)) (hj : j ≤ M) :
    gridWeight M j eps ≤ gridTotal M eps :=
  term_le_sumUpTo M j (fun i => gridWeight M i eps) hj

theorem sumUpTo_scale : ∀ (k c : Nat) (f : Nat → Nat),
    sumUpTo k (fun i => c * f i) = c * sumUpTo k f
  | 0, _, _ => rfl
  | k + 1, c, f => by
    unfold sumUpTo
    rw [sumUpTo_scale k c f, Nat.mul_add]

theorem sumUpTo_congr : ∀ (k : Nat) (f g : Nat → Nat),
    (∀ i, i ≤ k → f i = g i) → sumUpTo k f = sumUpTo k g
  | 0, f, g, h => h 0 (Nat.le_refl 0)
  | k + 1, f, g, h => by
    unfold sumUpTo
    rw [sumUpTo_congr k f g (fun i hi => h i (Nat.le_succ_of_le hi)), h (k + 1) (Nat.le_refl _)]

/-- Exact convexity of a single episode linear mixture: for any rational weight `a / D`
    lying in `[j / M, (j + 1) / M]`, the scaled episode likelihood lies in the interval
    bounded by the two adjacent grid points `j` and `j + 1`. -/
theorem grid_bracket_single (M j D a p q : Nat)
    (hj : j + 1 ≤ M) (hlo : j * D ≤ a * M) (hhi : a * M ≤ (j + 1) * D) :
    let wj := (M - j) * p + j * q
    let wj1 := (M - (j + 1)) * p + (j + 1) * q
    let wa := M * ((D - a) * p + a * q)
    (q ≥ p → D * wj ≤ wa ∧ wa ≤ D * wj1) ∧
    (p ≥ q → D * wj1 ≤ wa ∧ wa ≤ D * wj) := by
  have ha : a ≤ D := by
    have h1 : a * M ≤ M * D := Nat.le_trans hhi (Nat.mul_le_mul_right D hj)
    rw [Nat.mul_comm M D] at h1
    have hM : 0 < M := by omega
    exact Nat.le_of_mul_le_mul_right h1 hM
  have h1 : D * ((M - j) * p + j * q) = D * M * p - D * j * p + D * j * q := by
    rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib]
  have h2 : M * ((D - a) * p + a * q) = M * D * p - M * a * p + M * a * q := by
    rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib]
  have h3 : D * ((M - (j + 1)) * p + (j + 1) * q) =
      D * M * p - D * (j + 1) * p + D * (j + 1) * q := by
    rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib]
  dsimp only
  rw [h1, h2, h3]
  have hDM : D * M = M * D := Nat.mul_comm D M
  have hjD : D * j = j * D := Nat.mul_comm D j
  have haM : M * a = a * M := Nat.mul_comm M a
  have hj1D : D * (j + 1) = (j + 1) * D := Nat.mul_comm D (j + 1)
  rw [hDM, hjD, haM, hj1D]
  have hjp : j * D * p ≤ M * D * p :=
    Nat.mul_le_mul_right p (Nat.mul_le_mul_right D (Nat.le_of_succ_le hj))
  have hap : a * M * p ≤ M * D * p :=
    Nat.mul_le_mul_right p (by rw [Nat.mul_comm M D]; exact Nat.mul_le_mul_right M ha)
  have hj1p : (j + 1) * D * p ≤ M * D * p :=
    Nat.mul_le_mul_right p (Nat.mul_le_mul_right D hj)
  constructor
  · intro hqp
    have hlo_d : j * D * (q - p) ≤ a * M * (q - p) := Nat.mul_le_mul_right (q - p) hlo
    have hhi_d : a * M * (q - p) ≤ (j + 1) * D * (q - p) := Nat.mul_le_mul_right (q - p) hhi
    have eq_sub : ∀ x, x * p ≤ M * D * p → M * D * p - x * p + x * q = M * D * p + x * (q - p) := by
      intro x hx
      have hxp : x * p ≤ x * q := Nat.mul_le_mul_left x hqp
      rw [Nat.mul_sub_left_distrib]
      omega
    rw [eq_sub (j * D) hjp, eq_sub (a * M) hap, eq_sub ((j + 1) * D) hj1p]
    exact ⟨Nat.add_le_add_left hlo_d _, Nat.add_le_add_left hhi_d _⟩
  · intro hpq
    have hlo_d : j * D * (p - q) ≤ a * M * (p - q) := Nat.mul_le_mul_right (p - q) hlo
    have hhi_d : a * M * (p - q) ≤ (j + 1) * D * (p - q) := Nat.mul_le_mul_right (p - q) hhi
    have eq_sub : ∀ x, x * p ≤ M * D * p → M * D * p - x * p + x * q = M * D * p - x * (p - q) := by
      intro x hx
      have hxq : x * q ≤ x * p := Nat.mul_le_mul_left x hpq
      rw [Nat.mul_sub_left_distrib]
      omega
    rw [eq_sub (j * D) hjp, eq_sub (a * M) hap, eq_sub ((j + 1) * D) hj1p]
    exact ⟨Nat.sub_le_sub_left hhi_d _, Nat.sub_le_sub_left hlo_d _⟩

/-! ### Part 2: Right-Censoring Invariance -/

/-- Appending a right-censored episode `(s, s)` with equal survival mass `s` under
    both policies multiplies every grid weight `j ≤ M` by the exact same scalar `M * s`. -/
theorem censoring_scales_weight (M j s : Nat) (eps : List (Nat × Nat)) (hj : j ≤ M) :
    gridWeight M j ((s, s) :: eps) = (M * s) * gridWeight M j eps := by
  show ((M - j) * s + j * s) * gridWeight M j eps = (M * s) * gridWeight M j eps
  have h : (M - j) * s + j * s = M * s := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hj]
  rw [h]

/-- Consequently, `gridTotal` scales by the exact same scalar `M * s`. -/
theorem censoring_scales_total (M s : Nat) (eps : List (Nat × Nat)) :
    gridTotal M ((s, s) :: eps) = (M * s) * gridTotal M eps := by
  unfold gridTotal
  rw [← sumUpTo_scale M (M * s) (fun j => gridWeight M j eps)]
  exact sumUpTo_congr M _ _ (fun j hj => censoring_scales_weight M j s eps hj)

/-- Exact cross-multiplied posterior invariance under right-censoring:
    for `M > 0` and `s > 0`, every pairwise comparison of grid posterior weights
    is identically unchanged when an equal-survival censored episode `(s, s)` arrives. -/
theorem censoring_ratio_invariant (M j1 j2 s X Y : Nat) (eps : List (Nat × Nat))
    (hM : 0 < M) (hs : 0 < s) (hj1 : j1 ≤ M) (hj2 : j2 ≤ M) :
    gridWeight M j1 ((s, s) :: eps) * X ≤ gridWeight M j2 ((s, s) :: eps) * Y ↔
    gridWeight M j1 eps * X ≤ gridWeight M j2 eps * Y := by
  rw [censoring_scales_weight M j1 s eps hj1, censoring_scales_weight M j2 s eps hj2]
  have hMs : 0 < M * s := Nat.mul_pos hM hs
  rw [Nat.mul_assoc (M * s), Nat.mul_assoc (M * s)]
  exact Nat.mul_le_mul_left_iff hMs

/-! ### Part 3: Adjacent Retention-Count Bin Merging & Predictive Gate Error Bound -/

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- Merge adjacent count bins `(a, b) ↦ a + b` (preserving trailing unpaired bin). -/
def mergePairs : List Nat → List Nat
  | [] => []
  | [x] => [x]
  | x :: y :: rest => (x + y) :: mergePairs rest

/-- Exact conservation of total retention mass under adjacent bin merging. -/
theorem mergePairs_conserves_sum : ∀ l : List Nat,
    listSum (mergePairs l) = listSum l
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
    change (x + y) + listSum (mergePairs rest) = x + (y + listSum rest)
    rw [mergePairs_conserves_sum rest, Nat.add_assoc]

/-- Each merged pair upper-bounds both constituent bins and is at most `2 * max x y`. -/
theorem mergePair_local_bound (x y : Nat) :
    x ≤ x + y ∧ y ≤ x + y ∧ x + y ≤ 2 * max x y := by
  constructor
  · exact Nat.le_add_right x y
  · constructor
    · exact Nat.le_add_left y x
    · have hx : x ≤ max x y := Nat.le_max_left x y
      have hy : y ≤ max x y := Nat.le_max_right x y
      omega

/-- Exact predictive gate numerator `∑_{k=0}^n (k + 1) * R k` of `AdmissionCounts`. -/
def gateNum (n : Nat) (R : Nat → Nat) : Nat :=
  sumUpTo n (fun k => (k + 1) * R k)

/-- Total mass `∑_{k=0}^n R k` of `AdmissionCounts`. -/
def gateDen (n : Nat) (R : Nat → Nat) : Nat :=
  sumUpTo n R

/-- Merge adjacent retention bins `m` and `m + 1` down into bin `m` (`R_down`)
    or up into bin `m + 1` (`R_up`). -/
def mergeDown (R : Nat → Nat) (m : Nat) (k : Nat) : Nat :=
  if k = m then R m + R (m + 1)
  else if k = m + 1 then 0
  else R k

def mergeUp (R : Nat → Nat) (m : Nat) (k : Nat) : Nat :=
  if k = m then 0
  else if k = m + 1 then R m + R (m + 1)
  else R k

theorem sumUpTo_update : ∀ (n m : Nat) (f g : Nat → Nat),
    m + 1 ≤ n →
    (∀ k, k ≠ m → k ≠ m + 1 → g k = f k) →
    sumUpTo n g + f m + f (m + 1) = sumUpTo n f + g m + g (m + 1)
  | 0, m, _, _, hm, _ => by omega
  | n + 1, m, f, g, hm, hsame => by
    unfold sumUpTo
    by_cases htop : n + 1 = m + 1
    · have hnm : n = m := by omega
      subst hnm
      cases n with
      | zero =>
        unfold sumUpTo
        omega
      | succ n' =>
        unfold sumUpTo
        have heq : sumUpTo n' g = sumUpTo n' f :=
          sumUpTo_congr n' g f (fun k hk => hsame k (by omega) (by omega))
        rw [heq]
        omega
    · have hm' : m + 1 ≤ n := by omega
      have ih := sumUpTo_update n m f g hm' hsame
      have hlast : g (n + 1) = f (n + 1) := hsame (n + 1) (by omega) htop
      rw [hlast]
      omega

/-- Merging adjacent bins `(m, m + 1)` down into `m` conserves total mass `gateDen`
    identically and decreases `gateNum` by **exact** amount `R (m + 1)`!
    Hence the predictive share `θ̂_n = gateNum / ((n + 2) * gateDen)` changes by
    at most `R (m + 1) / ((n + 2) * gateDen)`. -/
theorem mergeDown_exact_error (n m : Nat) (R : Nat → Nat) (hm : m + 1 ≤ n) :
    gateDen n (mergeDown R m) = gateDen n R ∧
    gateNum n (mergeDown R m) + R (m + 1) = gateNum n R := by
  constructor
  · unfold gateDen
    have h := sumUpTo_update n m R (mergeDown R m) hm (by
      intro k hk1 hk2; simp [mergeDown, hk1, hk2])
    have hm0 : mergeDown R m m = R m + R (m + 1) := by simp [mergeDown]
    have hm1 : mergeDown R m (m + 1) = 0 := by simp [mergeDown]
    rw [hm0, hm1] at h
    omega
  · unfold gateNum
    have h := sumUpTo_update n m (fun k => (k + 1) * R k)
      (fun k => (k + 1) * mergeDown R m k) hm (by
        intro k hk1 hk2; simp [mergeDown, hk1, hk2])
    have hm0 : (m + 1) * mergeDown R m m = (m + 1) * (R m + R (m + 1)) := by
      simp [mergeDown]
    have hm1 : (m + 1 + 1) * mergeDown R m (m + 1) = 0 := by simp [mergeDown]
    rw [hm0, hm1, Nat.mul_add] at h
    have hstep : (m + 1 + 1) * R (m + 1) = (m + 1) * R (m + 1) + R (m + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [hstep] at h
    omega

/-- Symmetrically, merging `(m, m + 1)` up into `m + 1` conserves `gateDen`
    identically and increases `gateNum` by **exact** amount `R m`. -/
theorem mergeUp_exact_error (n m : Nat) (R : Nat → Nat) (hm : m + 1 ≤ n) :
    gateDen n (mergeUp R m) = gateDen n R ∧
    gateNum n (mergeUp R m) = gateNum n R + R m := by
  constructor
  · unfold gateDen
    have h := sumUpTo_update n m R (mergeUp R m) hm (by
      intro k hk1 hk2; simp [mergeUp, hk1, hk2])
    have hm0 : mergeUp R m m = 0 := by simp [mergeUp]
    have hm1 : mergeUp R m (m + 1) = R m + R (m + 1) := by simp [mergeUp]
    rw [hm0, hm1] at h
    omega
  · unfold gateNum
    have h := sumUpTo_update n m (fun k => (k + 1) * R k)
      (fun k => (k + 1) * mergeUp R m k) hm (by
        intro k hk1 hk2; simp [mergeUp, hk1, hk2])
    have hm0 : (m + 1) * mergeUp R m m = 0 := by simp [mergeUp]
    have hm1 : (m + 1 + 1) * mergeUp R m (m + 1) = (m + 1 + 1) * (R m + R (m + 1)) := by
      simp [mergeUp]
    rw [hm0, hm1, Nat.mul_add] at h
    have hstep : (m + 1 + 1) * R m = (m + 1) * R m + R m := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [hstep] at h
    omega

#print axioms grid_dominance
#print axioms grid_bracket_single
#print axioms censoring_scales_weight
#print axioms censoring_scales_total
#print axioms censoring_ratio_invariant
#print axioms mergePairs_conserves_sum
#print axioms mergePair_local_bound
#print axioms mergeDown_exact_error
#print axioms mergeUp_exact_error

end BoundedAdmission
