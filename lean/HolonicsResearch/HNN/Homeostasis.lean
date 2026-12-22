/-
  Discrete flux-limited oscillator balance laws on `V = Fin n`.
  Pure Lean 4 core: no imports, no `sorry`, no custom axioms.
-/

namespace FluxLimited

/-! ### Finite sums over `Fin n` -/

def fsum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, g => g 0 + fsum n (fun i => g i.succ)

theorem fsum_congr {n : Nat} {g h : Fin n → Int} (e : ∀ i, g i = h i) :
    fsum n g = fsum n h :=
  congrArg (fsum n) (funext e)

theorem fsum_zero : ∀ n : Nat, fsum n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by
    have ih := fsum_zero n
    show (0 : Int) + fsum n (fun _ => 0) = 0
    omega

/-- Sanity check: summing `1` over all vertices gives `n`. -/
theorem fsum_one : ∀ n : Nat, fsum n (fun _ => 1) = (n : Int)
  | 0 => rfl
  | n + 1 => by
    have ih := fsum_one n
    show (1 : Int) + fsum n (fun _ => 1) = ((n + 1 : Nat) : Int)
    omega

theorem fsum_add : ∀ (n : Nat) (g h : Fin n → Int),
    fsum n (fun i => g i + h i) = fsum n g + fsum n h
  | 0, _, _ => rfl
  | n + 1, g, h => by
    have ih : fsum n (fun i => g i.succ + h i.succ)
        = fsum n (fun i => g i.succ) + fsum n (fun i => h i.succ) :=
      fsum_add n (fun i => g i.succ) (fun i => h i.succ)
    show (g 0 + h 0) + fsum n (fun i => g i.succ + h i.succ)
        = (g 0 + fsum n (fun i => g i.succ)) + (h 0 + fsum n (fun i => h i.succ))
    omega

theorem fsum_sub : ∀ (n : Nat) (g h : Fin n → Int),
    fsum n (fun i => g i - h i) = fsum n g - fsum n h
  | 0, _, _ => rfl
  | n + 1, g, h => by
    have ih : fsum n (fun i => g i.succ - h i.succ)
        = fsum n (fun i => g i.succ) - fsum n (fun i => h i.succ) :=
      fsum_sub n (fun i => g i.succ) (fun i => h i.succ)
    show (g 0 - h 0) + fsum n (fun i => g i.succ - h i.succ)
        = (g 0 + fsum n (fun i => g i.succ)) - (h 0 + fsum n (fun i => h i.succ))
    omega

theorem fsum_neg : ∀ (n : Nat) (g : Fin n → Int),
    fsum n (fun i => -g i) = -fsum n g
  | 0, _ => rfl
  | n + 1, g => by
    have ih : fsum n (fun i => -g i.succ) = -fsum n (fun i => g i.succ) :=
      fsum_neg n (fun i => g i.succ)
    show -g 0 + fsum n (fun i => -g i.succ) = -(g 0 + fsum n (fun i => g i.succ))
    omega

/-- Discrete Fubini. -/
theorem fsum_comm : ∀ (n m : Nat) (g : Fin n → Fin m → Int),
    fsum n (fun i => fsum m (fun j => g i j)) = fsum m (fun j => fsum n (fun i => g i j))
  | 0, m, _ => (fsum_zero m).symm
  | n + 1, m, g => by
    have h1 : fsum m (fun j => g 0 j + fsum n (fun i => g i.succ j))
        = fsum m (fun j => g 0 j) + fsum m (fun j => fsum n (fun i => g i.succ j)) :=
      fsum_add m (fun j => g 0 j) (fun j => fsum n (fun i => g i.succ j))
    have h2 : fsum n (fun i => fsum m (fun j => g i.succ j))
        = fsum m (fun j => fsum n (fun i => g i.succ j)) :=
      fsum_comm n m (fun i j => g i.succ j)
    show fsum m (fun j => g 0 j) + fsum n (fun i => fsum m (fun j => g i.succ j))
        = fsum m (fun j => g 0 j + fsum n (fun i => g i.succ j))
    omega

/-- The double sum of an antisymmetric matrix vanishes. -/
theorem fsum_antisymm (n : Nat) (g : Fin n → Fin n → Int) (hg : ∀ u v, g u v = -g v u) :
    fsum n (fun u => fsum n (fun v => g u v)) = 0 := by
  have h1 : fsum n (fun u => fsum n (fun v => g u v))
      = fsum n (fun u => fsum n (fun v => -g v u)) :=
    fsum_congr fun u => fsum_congr fun v => hg u v
  have h2 : fsum n (fun u => fsum n (fun v => -g v u))
      = fsum n (fun u => -fsum n (fun v => g v u)) :=
    fsum_congr fun u => fsum_neg n (fun v => g v u)
  have h3 : fsum n (fun u => -fsum n (fun v => g v u))
      = -fsum n (fun u => fsum n (fun v => g v u)) :=
    fsum_neg n (fun u => fsum n (fun v => g v u))
  have h4 : fsum n (fun u => fsum n (fun v => g v u))
      = fsum n (fun u => fsum n (fun v => g u v)) :=
    fsum_comm n n (fun u v => g v u)
  omega

theorem ite_fsum (n : Nat) (c : Prop) [Decidable c] (g : Fin n → Int) :
    (if c then fsum n g else 0) = fsum n (fun v => if c then g v else 0) := by
  by_cases h : c
  · rw [if_pos h]
    exact fsum_congr fun v => (if_pos h).symm
  · have h0 : fsum n (fun v => if c then g v else 0) = fsum n (fun _ => 0) :=
      fsum_congr fun v => if_neg h
    rw [if_neg h, h0, fsum_zero]

/-! ### Dynamics -/

variable {n : Nat}

/-- Antisymmetry of the edge flux. -/
def Antisymm (f : Fin n → Fin n → Int) : Prop := ∀ u v, f u v = -f v u

/-- The zero diagonal follows from antisymmetry over `Int`. -/
theorem Antisymm.diag {f : Fin n → Fin n → Int} (hf : Antisymm f) (u : Fin n) :
    f u u = 0 := by
  have h := hf u u
  omega

def netOut (f : Fin n → Fin n → Int) (u : Fin n) : Int := fsum n (fun v => f u v)

/-- One update: `phi' u = phi u + s u - netOut f u`. -/
def step (phi s : Fin n → Int) (f : Fin n → Fin n → Int) (u : Fin n) : Int :=
  phi u + s u - netOut f u

/-! ### (1) Total phase conservation -/

theorem sum_netOut (f : Fin n → Fin n → Int) (hf : Antisymm f) :
    fsum n (netOut f) = 0 :=
  fsum_antisymm n f hf

theorem total_phase (phi s : Fin n → Int) (f : Fin n → Fin n → Int) (hf : Antisymm f) :
    fsum n (step phi s f) = fsum n phi + fsum n s := by
  have h1 : fsum n (step phi s f) = fsum n (fun u => phi u + s u) - fsum n (netOut f) :=
    fsum_sub n (fun u => phi u + s u) (netOut f)
  have h2 : fsum n (fun u => phi u + s u) = fsum n phi + fsum n s := fsum_add n phi s
  have h3 := sum_netOut f hf
  omega

/-! ### (2) Wall-flux balance on a subset -/

/-- Sum over the subset `S`. -/
def ssum (S : Fin n → Bool) (g : Fin n → Int) : Int :=
  fsum n (fun u => if S u = true then g u else 0)

def card (S : Fin n → Bool) : Int := ssum S (fun _ => 1)

def internalFlux (S : Fin n → Bool) (f : Fin n → Fin n → Int) : Int :=
  ssum S (fun u => ssum S (fun v => f u v))

/-- Boundary flux `F_S`: total flux from `S` to its complement. -/
def wallFlux (S : Fin n → Bool) (f : Fin n → Fin n → Int) : Int :=
  ssum S (fun u => ssum (fun v => !S v) (fun v => f u v))

/-- Scaled excess `n * sum_S x - card S * sum_V x`. -/
def excess (S : Fin n → Bool) (x : Fin n → Int) : Int :=
  (n : Int) * ssum S x - card S * fsum n x

theorem ssum_add (S : Fin n → Bool) (a b : Fin n → Int) :
    ssum S (fun u => a u + b u) = ssum S a + ssum S b := by
  have h1 : ssum S (fun u => a u + b u)
      = fsum n (fun u => (if S u = true then a u else 0) + (if S u = true then b u else 0)) :=
    fsum_congr fun u => by by_cases h : S u = true <;> simp [h]
  exact h1.trans (fsum_add n (fun u => if S u = true then a u else 0)
    (fun u => if S u = true then b u else 0))

theorem ssum_sub (S : Fin n → Bool) (a b : Fin n → Int) :
    ssum S (fun u => a u - b u) = ssum S a - ssum S b := by
  have h1 : ssum S (fun u => a u - b u)
      = fsum n (fun u => (if S u = true then a u else 0) - (if S u = true then b u else 0)) :=
    fsum_congr fun u => by by_cases h : S u = true <;> simp [h]
  exact h1.trans (fsum_sub n (fun u => if S u = true then a u else 0)
    (fun u => if S u = true then b u else 0))

/-- A full sum splits into the parts over `S` and its complement. -/
theorem fsum_split (S : Fin n → Bool) (g : Fin n → Int) :
    fsum n g = ssum S g + ssum (fun v => !S v) g := by
  have h1 : fsum n g = fsum n (fun v =>
      (if S v = true then g v else 0) + (if (!S v) = true then g v else 0)) :=
    fsum_congr fun v => by by_cases h : S v = true <;> simp [h]
  exact h1.trans (fsum_add n (fun v => if S v = true then g v else 0)
    (fun v => if (!S v) = true then g v else 0))

/-- Internal exchanges inside `S` cancel. -/
theorem internalFlux_zero (S : Fin n → Bool) (f : Fin n → Fin n → Int) (hf : Antisymm f) :
    internalFlux S f = 0 := by
  have h1 : internalFlux S f = fsum n (fun u => fsum n (fun v =>
      if S u = true then (if S v = true then f u v else 0) else 0)) :=
    fsum_congr fun u =>
      ite_fsum n (S u = true) (fun v => if S v = true then f u v else 0)
  have h2 : ∀ u v : Fin n,
      (if S u = true then (if S v = true then f u v else 0) else 0)
        = -(if S v = true then (if S u = true then f v u else 0) else 0) := by
    intro u v
    have h := hf u v
    by_cases hu : S u = true <;> by_cases hv : S v = true <;> simp [hu, hv] <;> omega
  exact h1.trans (fsum_antisymm n
    (fun u v => if S u = true then (if S v = true then f u v else 0) else 0) h2)

/-- The net outflow of `S` is exactly its wall flux. -/
theorem ssum_netOut (S : Fin n → Bool) (f : Fin n → Fin n → Int) (hf : Antisymm f) :
    ssum S (netOut f) = wallFlux S f := by
  have h1 : ssum S (netOut f) = ssum S (fun u =>
      ssum S (fun v => f u v) + ssum (fun v => !S v) (fun v => f u v)) :=
    congrArg (ssum S) (funext fun u => fsum_split S (fun v => f u v))
  have h2 : ssum S (fun u =>
      ssum S (fun v => f u v) + ssum (fun v => !S v) (fun v => f u v))
        = internalFlux S f + wallFlux S f :=
    ssum_add S (fun u => ssum S (fun v => f u v))
      (fun u => ssum (fun v => !S v) (fun v => f u v))
  have h3 := internalFlux_zero S f hf
  omega

theorem ssum_delta (S : Fin n → Bool) (phi s : Fin n → Int) (f : Fin n → Fin n → Int)
    (hf : Antisymm f) :
    ssum S (fun u => step phi s f u - phi u) = ssum S s - wallFlux S f := by
  have h1 : ssum S (fun u => step phi s f u - phi u) = ssum S (fun u => s u - netOut f u) :=
    congrArg (ssum S) (funext fun u => by
      show phi u + s u - netOut f u - phi u = s u - netOut f u
      omega)
  have h2 : ssum S (fun u => s u - netOut f u) = ssum S s - ssum S (netOut f) :=
    ssum_sub S s (netOut f)
  have h3 := ssum_netOut S f hf
  omega

theorem fsum_delta (phi s : Fin n → Int) (f : Fin n → Fin n → Int) (hf : Antisymm f) :
    fsum n (fun u => step phi s f u - phi u) = fsum n s := by
  have h1 : fsum n (fun u => step phi s f u - phi u) = fsum n (step phi s f) - fsum n phi :=
    fsum_sub n (step phi s f) phi
  have h2 := total_phase phi s f hf
  omega

/-- Exact scaled excess step identity. -/
theorem scaled_excess_step (S : Fin n → Bool) (phi s : Fin n → Int)
    (f : Fin n → Fin n → Int) (hf : Antisymm f) :
    (n : Int) * ssum S (fun u => step phi s f u - phi u)
        - card S * fsum n (fun u => step phi s f u - phi u)
      = ((n : Int) * ssum S s - card S * fsum n s) - (n : Int) * wallFlux S f := by
  rw [ssum_delta S phi s f hf, fsum_delta phi s f hf, Int.mul_sub]
  omega

/-- The same identity as a recurrence for the scaled excess. -/
theorem excess_step (S : Fin n → Bool) (phi s : Fin n → Int)
    (f : Fin n → Fin n → Int) (hf : Antisymm f) :
    excess S (step phi s f) = excess S phi + excess S s - (n : Int) * wallFlux S f := by
  have a : ssum S (fun u => step phi s f u - phi u) = ssum S (step phi s f) - ssum S phi :=
    ssum_sub S (step phi s f) phi
  have b : fsum n (fun u => step phi s f u - phi u) = fsum n (step phi s f) - fsum n phi :=
    fsum_sub n (step phi s f) phi
  have c := scaled_excess_step S phi s f hf
  rw [a, b, Int.mul_sub, Int.mul_sub] at c
  unfold excess
  omega

/-! ### (3) Necessity of the homeostasis cut bound -/

/-- Abstract induction: a capped outflow forces at least linear growth. -/
theorem linear_growth (E F : Nat → Int) (J N C : Int) (hN : 0 ≤ N)
    (hstep : ∀ t, E (t + 1) = E t + J - N * F t) (hF : ∀ t, F t ≤ C) (t : Nat) :
    E 0 + (t : Int) * (J - N * C) ≤ E t := by
  induction t with
  | zero => first | omega | simp
  | succ t ih =>
    have h1 := hstep t
    have h2 : N * F t ≤ N * C := Int.mul_le_mul_of_nonneg_left (hF t) hN
    have h3 : ((t + 1 : Nat) : Int) * (J - N * C)
        = (t : Int) * (J - N * C) + (J - N * C) := by
      have e : ((t + 1 : Nat) : Int) = (t : Int) + 1 := by omega
      rw [e, Int.add_mul, Int.one_mul]
    rw [h3]
    omega

/-- If the scaled supply `J_scaled = excess S s` exceeds `n * C_wall` while the wall flux
never exceeds `C_wall`, the cumulative scaled excess is at least
`t * (J_scaled - n * C_wall)`, and in particular at least `t`. -/
theorem cut_violation_growth (S : Fin n → Bool) (phi : Nat → Fin n → Int)
    (s : Fin n → Int) (f : Nat → Fin n → Fin n → Int) (C : Int)
    (hf : ∀ t, Antisymm (f t))
    (hphi : ∀ t, phi (t + 1) = step (phi t) s (f t))
    (hF : ∀ t, wallFlux S (f t) ≤ C)
    (hJ : (n : Int) * C < excess S s) (t : Nat) :
    (t : Int) * (excess S s - (n : Int) * C) ≤ excess S (phi t) - excess S (phi 0)
      ∧ (t : Int) ≤ excess S (phi t) - excess S (phi 0) := by
  have hstep : ∀ t, excess S (phi (t + 1))
      = excess S (phi t) + excess S s - (n : Int) * wallFlux S (f t) := by
    intro t
    rw [hphi t]
    exact excess_step S (phi t) s (f t) (hf t)
  have h1 : excess S (phi 0) + (t : Int) * (excess S s - (n : Int) * C)
      ≤ excess S (phi t) :=
    linear_growth (fun t => excess S (phi t)) (fun t => wallFlux S (f t))
      (excess S s) (n : Int) C (by omega) hstep hF t
  have hgap : 1 ≤ excess S s - (n : Int) * C := by omega
  have ht : (0 : Int) ≤ (t : Int) := by omega
  have h2 : (t : Int) * 1 ≤ (t : Int) * (excess S s - (n : Int) * C) :=
    Int.mul_le_mul_of_nonneg_left hgap ht
  rw [Int.mul_one] at h2
  constructor <;> omega

/-- Necessity: if the scaled excess stays bounded above, the cut bound must hold. -/
theorem homeostasis_cut_bound (S : Fin n → Bool) (phi : Nat → Fin n → Int)
    (s : Fin n → Int) (f : Nat → Fin n → Fin n → Int) (C B : Int)
    (hf : ∀ t, Antisymm (f t))
    (hphi : ∀ t, phi (t + 1) = step (phi t) s (f t))
    (hF : ∀ t, wallFlux S (f t) ≤ C)
    (hB : ∀ t, excess S (phi t) ≤ B) :
    excess S s ≤ (n : Int) * C := by
  by_cases hJ : (n : Int) * C < excess S s
  · have h1 := (cut_violation_growth S phi s f C hf hphi hF hJ
      ((B - excess S (phi 0)).toNat + 1)).2
    have h2 := hB ((B - excess S (phi 0)).toNat + 1)
    omega
  · omega

end FluxLimited
