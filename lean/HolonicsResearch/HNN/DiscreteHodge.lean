/-
  Discrete Hodge orthogonality and oriented circulation on V = Fin n.
  Core Lean 4 only: no imports, no sorry, no custom axioms.
  Machine-checked via `lake build HolonicsResearch.HNN.DiscreteHodge`.
  `#print axioms` lists only Lean's standard propext / Quot.sound.
-/
set_option autoImplicit false

namespace HodgeCirculation

/-! ## Finite sums over `Fin n` -/

theorem ltUp {i n : Nat} (h : i < n) : i < n + 1 := by omega
theorem ltTop (n : Nat) : n < n + 1 := by omega

/-- Sum of an integer function over `Fin n`, peeling off the last index. -/
def fsum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => fsum n (fun i => f ⟨i.val, ltUp i.isLt⟩) + f ⟨n, ltTop n⟩

theorem fsum_succ (n : Nat) (f : Fin (n + 1) → Int) :
    fsum (n + 1) f = fsum n (fun i => f ⟨i.val, ltUp i.isLt⟩) + f ⟨n, ltTop n⟩ := rfl

/-! Small linear-arithmetic steps, stated on plain integer variables. -/

theorem step_zero {x : Int} (h : x = 0) : x + 0 = 0 := by omega
theorem step_add {x a b c d : Int} (h : x = a + b) :
    x + (c + d) = (a + c) + (b + d) := by omega
theorem step_sub {x a b c d : Int} (h : x = a - b) :
    x + (c - d) = (a + c) - (b + d) := by omega
theorem step_mul {x a b c : Int} (h : x = a * c) : x + b * c = (a + b) * c := by
  rw [Int.add_mul, h]
theorem step_comm {L R p x y : Int} (h : L = R) (h2 : y = R + p) (h3 : x = y) :
    L + p = x := by omega
theorem step_tele {x a b c : Int} (h : x = a - b) : x + (c - a) = c - b := by omega
theorem step_cancel {x a b : Int} (h : x = a - b) (hb : a = b) : x = 0 := by omega
theorem step_drop {x y p q r : Int} (s : x = y) (t : y = p - q) (u : q = r)
    (w : r = 0) : x = p := by omega
theorem step_close {x y a b : Int} (c : x = y) (t : y = a - b) (w : a = b) :
    x = 0 := by omega
theorem step_split {a b : Int} (h1 : 0 ≤ a) (h2 : 0 ≤ b) (h : a + b = 0) :
    a = 0 ∧ b = 0 := by omega
theorem step_nonneg {a b : Int} (h1 : 0 ≤ a) (h2 : 0 ≤ b) : 0 ≤ a + b := by omega
theorem eq_neg_self {a : Int} (h : a = -a) : a = 0 := by omega
theorem sub_flip (a b : Int) : a - b = -(b - a) := by omega

theorem fsum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    fsum n f = fsum n g :=
  congrArg (fsum n) (funext h)

theorem fsum_zero (n : Nat) : fsum n (fun _ => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => exact (fsum_succ k _).trans (step_zero ih)

theorem fsum_add (n : Nat) :
    ∀ f g : Fin n → Int, fsum n (fun i => f i + g i) = fsum n f + fsum n g := by
  induction n with
  | zero => intro f g; rfl
  | succ k ih =>
    intro f g
    have h := ih (fun i => f ⟨i.val, ltUp i.isLt⟩) (fun i => g ⟨i.val, ltUp i.isLt⟩)
    rw [fsum_succ, fsum_succ, fsum_succ]
    exact step_add h

theorem fsum_sub (n : Nat) :
    ∀ f g : Fin n → Int, fsum n (fun i => f i - g i) = fsum n f - fsum n g := by
  induction n with
  | zero => intro f g; rfl
  | succ k ih =>
    intro f g
    have h := ih (fun i => f ⟨i.val, ltUp i.isLt⟩) (fun i => g ⟨i.val, ltUp i.isLt⟩)
    rw [fsum_succ, fsum_succ, fsum_succ]
    exact step_sub h

theorem fsum_mul_right (n : Nat) :
    ∀ (f : Fin n → Int) (c : Int), fsum n (fun i => f i * c) = fsum n f * c := by
  induction n with
  | zero => intro f c; exact (Int.zero_mul c).symm
  | succ k ih =>
    intro f c
    have h := ih (fun i => f ⟨i.val, ltUp i.isLt⟩) c
    rw [fsum_succ, fsum_succ]
    exact step_mul h

/-- Discrete Fubini. -/
theorem fsum_comm (n m : Nat) :
    ∀ a : Fin n → Fin m → Int,
      fsum n (fun i => fsum m (fun j => a i j))
        = fsum m (fun j => fsum n (fun i => a i j)) := by
  induction n with
  | zero => intro a; exact (fsum_zero m).symm
  | succ k ih =>
    intro a
    have h := ih (fun i j => a ⟨i.val, ltUp i.isLt⟩ j)
    have h2 := fsum_add m
      (fun j => fsum k (fun i => a ⟨i.val, ltUp i.isLt⟩ j))
      (fun j => a ⟨k, ltTop k⟩ j)
    have h3 : fsum m (fun j => fsum (k + 1) (fun i => a i j))
        = fsum m (fun j =>
            fsum k (fun i => a ⟨i.val, ltUp i.isLt⟩ j) + a ⟨k, ltTop k⟩ j) :=
      fsum_congr (fun j => fsum_succ k (fun i => a i j))
    rw [fsum_succ]
    exact step_comm h h2 h3

theorem fsum_nonneg (n : Nat) :
    ∀ f : Fin n → Int, (∀ i, 0 ≤ f i) → 0 ≤ fsum n f := by
  induction n with
  | zero => intro f _; exact Int.le_refl 0
  | succ k ih =>
    intro f hf
    have h := ih (fun i => f ⟨i.val, ltUp i.isLt⟩) (fun i => hf ⟨i.val, ltUp i.isLt⟩)
    rw [fsum_succ]
    exact step_nonneg h (hf ⟨k, ltTop k⟩)

theorem fsum_eq_zero (n : Nat) :
    ∀ f : Fin n → Int, (∀ i, 0 ≤ f i) → fsum n f = 0 → ∀ i, f i = 0 := by
  induction n with
  | zero => intro f _ _ i; exact absurd i.isLt (Nat.not_lt_zero _)
  | succ k ih =>
    intro f hf hs i
    have hs' : fsum k (fun i => f ⟨i.val, ltUp i.isLt⟩) + f ⟨k, ltTop k⟩ = 0 := hs
    have h1 := fsum_nonneg k (fun i => f ⟨i.val, ltUp i.isLt⟩)
      (fun i => hf ⟨i.val, ltUp i.isLt⟩)
    have hz := step_split h1 (hf ⟨k, ltTop k⟩) hs'
    rcases Nat.lt_or_ge i.val k with hlt | hge
    · exact ih (fun i => f ⟨i.val, ltUp i.isLt⟩)
        (fun i => hf ⟨i.val, ltUp i.isLt⟩) hz.1 ⟨i.val, hlt⟩
    · have hv : i.val = k := by
        have hl := i.isLt
        omega
      have hi : i = ⟨k, ltTop k⟩ := Fin.ext hv
      rw [hi]
      exact hz.2

theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    have h2 : 0 ≤ -a * -a := Int.mul_nonneg h' h'
    rw [Int.neg_mul_neg] at h2
    exact h2

/-! ## Fluxes on a finite graph -/

abbrev Flux (n : Nat) := Fin n → Fin n → Int

/-- Outgoing marginal `∑ j, J i j`. -/
def rowSum {n : Nat} (J : Flux n) (i : Fin n) : Int := fsum n (fun j => J i j)

/-- Incoming marginal `∑ j, J j i`. -/
def colSum {n : Nat} (J : Flux n) (i : Fin n) : Int := fsum n (fun j => J j i)

/-- Balanced marginals (Kirchhoff's law at each vertex). -/
def Balanced {n : Nat} (J : Flux n) : Prop := ∀ i, rowSum J i = colSum J i

/-- Doubled symmetric part `S`. -/
def symPart {n : Nat} (J : Flux n) : Flux n := fun i j => J i j + J j i

/-- Doubled antisymmetric (solenoidal) part `A`. -/
def antiPart {n : Nat} (J : Flux n) : Flux n := fun i j => J i j - J j i

/-- Reversed flux. -/
def rev {n : Nat} (J : Flux n) : Flux n := fun i j => J j i

/-- `∑ i, ∑ j, A i j * (phi j - phi i)`. -/
def pairing {n : Nat} (A : Flux n) (phi : Fin n → Int) : Int :=
  fsum n (fun i => fsum n (fun j => A i j * (phi j - phi i)))

/-- `D(J, u) = ∑ i, ∑ j, J i j * (u j - u i) * (u j - u i)`. -/
def dissipation {n : Nat} (J : Flux n) (u : Fin n → Int) : Int :=
  fsum n (fun i => fsum n (fun j => J i j * (u j - u i) * (u j - u i)))

/-! ## (1) Hodge orthogonality -/

theorem antiPart_row_zero {n : Nat} (J : Flux n) (hJ : Balanced J) (i : Fin n) :
    fsum n (fun j => antiPart J i j) = 0 := by
  have h : fsum n (fun j => antiPart J i j) = rowSum J i - colSum J i :=
    fsum_sub n (fun j => J i j) (fun j => J j i)
  exact step_cancel h (hJ i)

theorem antiPart_col_zero {n : Nat} (J : Flux n) (hJ : Balanced J) (j : Fin n) :
    fsum n (fun i => antiPart J i j) = 0 := by
  have h : fsum n (fun i => antiPart J i j) = colSum J j - rowSum J j :=
    fsum_sub n (fun i => J i j) (fun i => J j i)
  exact step_cancel h (hJ j).symm

/-- A divergence-free matrix is orthogonal to every exact difference. -/
theorem pairing_eq_zero {n : Nat} (A : Flux n)
    (hr : ∀ i, fsum n (fun j => A i j) = 0)
    (hc : ∀ j, fsum n (fun i => A i j) = 0) (phi : Fin n → Int) :
    pairing A phi = 0 := by
  have e1 : ∀ i, fsum n (fun j => A i j * (phi j - phi i))
      = fsum n (fun j => A i j * phi j) := by
    intro i
    have s : fsum n (fun j => A i j * (phi j - phi i))
        = fsum n (fun j => A i j * phi j - A i j * phi i) :=
      fsum_congr (fun j => Int.mul_sub (A i j) (phi j) (phi i))
    have t := fsum_sub n (fun j => A i j * phi j) (fun j => A i j * phi i)
    have u := fsum_mul_right n (fun j => A i j) (phi i)
    have w : fsum n (fun j => A i j) * phi i = 0 := by
      rw [hr i, Int.zero_mul]
    exact step_drop s t u w
  have e2 : pairing A phi = fsum n (fun i => fsum n (fun j => A i j * phi j)) :=
    fsum_congr e1
  have e3 : fsum n (fun i => fsum n (fun j => A i j * phi j))
      = fsum n (fun j => fsum n (fun i => A i j * phi j)) :=
    fsum_comm n n (fun i j => A i j * phi j)
  have e4 : ∀ j, fsum n (fun i => A i j * phi j) = 0 := by
    intro j
    have w : fsum n (fun i => A i j) * phi j = 0 := by
      rw [hc j, Int.zero_mul]
    exact (fsum_mul_right n (fun i => A i j) (phi j)).trans w
  have e5 : fsum n (fun j => fsum n (fun i => A i j * phi j)) = 0 :=
    (fsum_congr e4).trans (fsum_zero n)
  exact e2.trans (e3.trans e5)

/-- **(1)** No scalar vertex potential detects balanced circulation. -/
theorem hodge_orthogonality {n : Nat} (J : Flux n) (hJ : Balanced J)
    (phi : Fin n → Int) :
    fsum n (fun i => fsum n (fun j => antiPart J i j * (phi j - phi i))) = 0 :=
  pairing_eq_zero (antiPart J) (antiPart_row_zero J hJ) (antiPart_col_zero J hJ) phi

/-- **(1')** No scalar vertex potential represents a nonzero balanced circulation:
if `A` is an exact difference, then `A = 0`. -/
theorem exact_circulation_trivial {n : Nat} (J : Flux n) (hJ : Balanced J)
    (phi : Fin n → Int) (h : ∀ i j, antiPart J i j = phi j - phi i) :
    ∀ i j, antiPart J i j = 0 := by
  have nn : ∀ i j, 0 ≤ antiPart J i j * (phi j - phi i) := by
    intro i j
    rw [← h i j]
    exact sq_nonneg _
  intro i j
  have q : fsum n (fun j => antiPart J i j * (phi j - phi i)) = 0 :=
    fsum_eq_zero n
      (fun i => fsum n (fun j => antiPart J i j * (phi j - phi i)))
      (fun i => fsum_nonneg n (fun j => antiPart J i j * (phi j - phi i)) (nn i))
      (hodge_orthogonality J hJ phi) i
  have r : antiPart J i j * (phi j - phi i) = 0 :=
    fsum_eq_zero n (fun j => antiPart J i j * (phi j - phi i)) (nn i) q j
  rw [← h i j] at r
  rcases Int.mul_eq_zero.mp r with h0 | h0
  · exact h0
  · exact h0

/-! ## (2) Reversal: same marginals, same `S`, same `D`, negated `A` -/

theorem rowSum_rev {n : Nat} (J : Flux n) (hJ : Balanced J) (i : Fin n) :
    rowSum (rev J) i = rowSum J i := (hJ i).symm

theorem colSum_rev {n : Nat} (J : Flux n) (hJ : Balanced J) (i : Fin n) :
    colSum (rev J) i = colSum J i := hJ i

theorem balanced_rev {n : Nat} (J : Flux n) (hJ : Balanced J) : Balanced (rev J) :=
  fun i => (hJ i).symm

theorem symPart_rev {n : Nat} (J : Flux n) (i j : Fin n) :
    symPart (rev J) i j = symPart J i j :=
  Int.add_comm (J j i) (J i j)

theorem antiPart_rev {n : Nat} (J : Flux n) (i j : Fin n) :
    antiPart (rev J) i j = -antiPart J i j :=
  sub_flip (J j i) (J i j)

theorem sq_flip (c a b : Int) :
    c * (a - b) * (a - b) = c * (b - a) * (b - a) := by
  rw [sub_flip a b]
  simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg]

/-- Dissipation is blind to orientation (balance is not even needed). -/
theorem dissipation_rev {n : Nat} (J : Flux n) (u : Fin n → Int) :
    dissipation (rev J) u = dissipation J u := by
  have e1 : dissipation (rev J) u
      = fsum n (fun j => fsum n (fun i => J j i * (u j - u i) * (u j - u i))) :=
    fsum_comm n n (fun i j => J j i * (u j - u i) * (u j - u i))
  have e2 : fsum n (fun j => fsum n (fun i => J j i * (u j - u i) * (u j - u i)))
      = dissipation J u :=
    fsum_congr (fun j => fsum_congr (fun i => sq_flip (J j i) (u j) (u i)))
  exact e1.trans e2

/-- **(2)** Exact dissipation symmetry under flux reversal. The last clause says the
negation is strict: wherever circulation is nonzero, reversal changes it. -/
theorem reversal_symmetry {n : Nat} (J : Flux n) (hJ : Balanced J) :
    (∀ i, rowSum (rev J) i = rowSum J i) ∧
    (∀ i, colSum (rev J) i = colSum J i) ∧
    Balanced (rev J) ∧
    (∀ i j, symPart (rev J) i j = symPart J i j) ∧
    (∀ u : Fin n → Int, dissipation (rev J) u = dissipation J u) ∧
    (∀ i j, antiPart (rev J) i j = -antiPart J i j) ∧
    (∀ i j, antiPart J i j ≠ 0 → antiPart (rev J) i j ≠ antiPart J i j) :=
  ⟨rowSum_rev J hJ, colSum_rev J hJ, balanced_rev J hJ, symPart_rev J,
    dissipation_rev J, antiPart_rev J,
    fun i j h0 h1 => h0 (eq_neg_self (h1.symm.trans (antiPart_rev J i j)))⟩

/-! ## (3) Loop holonomy -/

/-- Cyclic successor `(k + 1) mod m`. -/
def nextIdx {m : Nat} (hm : 1 ≤ m) (k : Fin m) : Fin m :=
  ⟨(k.val + 1) % m, Nat.mod_lt _ hm⟩

theorem telescope (g : Nat → Int) (m : Nat) :
    fsum m (fun k => g (k.val + 1) - g k.val) = g m - g 0 := by
  induction m with
  | zero => exact (Int.sub_self (g 0)).symm
  | succ k ih => exact (fsum_succ k _).trans (step_tele ih)

/-- **(3)** Exact differences have zero holonomy around every closed loop. -/
theorem loop_holonomy {n m : Nat} (hm : 1 ≤ m) (v : Fin m → Fin n)
    (phi : Fin n → Int) :
    fsum m (fun k => phi (v (nextIdx hm k)) - phi (v k)) = 0 := by
  have hk : ∀ k : Fin m,
      phi (v k) = phi (v ⟨k.val % m, Nat.mod_lt _ hm⟩) := by
    intro k
    have e : k = ⟨k.val % m, Nat.mod_lt _ hm⟩ :=
      Fin.ext (Nat.mod_eq_of_lt k.isLt).symm
    exact congrArg (fun x => phi (v x)) e
  have c : fsum m (fun k => phi (v (nextIdx hm k)) - phi (v k))
      = fsum m (fun k => phi (v ⟨(k.val + 1) % m, Nat.mod_lt _ hm⟩)
          - phi (v ⟨k.val % m, Nat.mod_lt _ hm⟩)) :=
    fsum_congr (fun k => congrArg (fun z => phi (v (nextIdx hm k)) - z) (hk k))
  have t : fsum m (fun k => phi (v ⟨(k.val + 1) % m, Nat.mod_lt _ hm⟩)
          - phi (v ⟨k.val % m, Nat.mod_lt _ hm⟩))
      = phi (v ⟨m % m, Nat.mod_lt _ hm⟩) - phi (v ⟨0 % m, Nat.mod_lt _ hm⟩) :=
    telescope (fun j => phi (v ⟨j % m, Nat.mod_lt _ hm⟩)) m
  have w : phi (v ⟨m % m, Nat.mod_lt _ hm⟩) = phi (v ⟨0 % m, Nat.mod_lt _ hm⟩) := by
    have e : (⟨m % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨0 % m, Nat.mod_lt _ hm⟩ :=
      Fin.ext ((Nat.mod_self m).trans (Nat.zero_mod m).symm)
    exact congrArg (fun x => phi (v x)) e
  exact step_close c t w

/-! ## (4) The directed 3-cycle `0 → 1 → 2 → 0` -/

def cyc3 : Flux 3 := fun i j => if j.val = (i.val + 1) % 3 then 1 else 0

theorem cyc3_balanced : Balanced cyc3 := by
  have h : ∀ i : Fin 3, rowSum cyc3 i = colSum cyc3 i := by decide
  exact h

theorem cyc3_circulation : antiPart cyc3 0 1 = 1 := by decide

theorem cyc3_rev_circulation : antiPart (rev cyc3) 0 1 = -1 := by decide

/-- **(4)** `cyc3` and its reversal share marginals and all dissipations,
yet carry opposite nonzero circulation. -/
theorem cyc3_example :
    Balanced cyc3 ∧
    Balanced (rev cyc3) ∧
    (∀ i, rowSum (rev cyc3) i = rowSum cyc3 i) ∧
    (∀ i, colSum (rev cyc3) i = colSum cyc3 i) ∧
    (∀ u : Fin 3 → Int, dissipation (rev cyc3) u = dissipation cyc3 u) ∧
    antiPart cyc3 0 1 = 1 ∧
    antiPart (rev cyc3) 0 1 = -1 ∧
    antiPart cyc3 0 1 ≠ antiPart (rev cyc3) 0 1 :=
  ⟨cyc3_balanced, balanced_rev cyc3 cyc3_balanced,
    rowSum_rev cyc3 cyc3_balanced, colSum_rev cyc3 cyc3_balanced,
    dissipation_rev cyc3, cyc3_circulation, cyc3_rev_circulation, by decide⟩

end HodgeCirculation

#print axioms HodgeCirculation.hodge_orthogonality
#print axioms HodgeCirculation.exact_circulation_trivial
#print axioms HodgeCirculation.dissipation_rev
#print axioms HodgeCirculation.reversal_symmetry
#print axioms HodgeCirculation.loop_holonomy
#print axioms HodgeCirculation.cyc3_example
