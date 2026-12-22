/-
  Safe compression versus irreversible merging in finite weighted transition systems.

  Core Lean only: no imports, no `sorry`, no custom axioms.
  Note: this file was written without access to a Lean toolchain, so it has not
  been compiled. The `#print axioms` commands at the end audit each main theorem.
  `Classical.choice` is expected where a quotient kernel is chosen from fibres.
-/

namespace QuotientCausality

/-! ## Finite sums over `Fin n` -/

/-- Sum of `F` over `Fin n`. -/
def fsum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, F => F 0 + fsum n (fun i => F i.succ)

theorem fsum_zero (F : Fin 0 → Nat) : fsum 0 F = 0 := rfl

theorem fsum_succ (n : Nat) (F : Fin (n + 1) → Nat) :
    fsum (n + 1) F = F 0 + fsum n (fun i => F i.succ) := rfl

theorem fsum_congr (n : Nat) {F G : Fin n → Nat} (h : ∀ i, F i = G i) :
    fsum n F = fsum n G :=
  congrArg (fsum n) (funext h)

theorem fsum_eq_zero : ∀ (n : Nat) (F : Fin n → Nat), (∀ i, F i = 0) → fsum n F = 0
  | 0, _, _ => rfl
  | n + 1, F, h => by
    have h0 : F 0 = 0 := h 0
    have h1 : fsum n (fun i => F i.succ) = 0 :=
      fsum_eq_zero n (fun i => F i.succ) (fun i => h i.succ)
    rw [fsum_succ]
    omega

theorem fsum_add : ∀ (n : Nat) (F G : Fin n → Nat),
    fsum n (fun i => F i + G i) = fsum n F + fsum n G
  | 0, _, _ => rfl
  | n + 1, F, G => by
    have ih : fsum n (fun i => F i.succ + G i.succ)
        = fsum n (fun i => F i.succ) + fsum n (fun i => G i.succ) :=
      fsum_add n (fun i => F i.succ) (fun i => G i.succ)
    show (F 0 + G 0) + fsum n (fun i => F i.succ + G i.succ)
        = (F 0 + fsum n (fun i => F i.succ)) + (G 0 + fsum n (fun i => G i.succ))
    omega

/-- A sum supported at a single point `e` equals its value at `e`. -/
theorem fsum_single : ∀ (n : Nat) (G : Fin n → Nat) (e : Fin n),
    (∀ d, d ≠ e → G d = 0) → fsum n G = G e
  | 0, _, e, _ => e.elim0
  | n + 1, G, e, hG => by
    rw [fsum_succ]
    cases e using Fin.cases with
    | zero =>
      have h1 : fsum n (fun i => G i.succ) = 0 :=
        fsum_eq_zero n (fun i => G i.succ) (fun i => hG i.succ (Fin.succ_ne_zero i))
      omega
    | succ j =>
      have h0 : G 0 = 0 := hG 0 (fun h => Fin.succ_ne_zero j h.symm)
      have h1 : fsum n (fun i => G i.succ) = G j.succ :=
        fsum_single n (fun i => G i.succ) j
          (fun d hd => hG d.succ (fun h => hd (Fin.succ_inj.mp h)))
      omega

/-- Fibre decomposition: a weighted sum of a function factoring through `f`
    can be computed fibre by fibre. -/
theorem fsum_fiber {c : Nat} (h : Fin c → Nat) :
    ∀ (n : Nat) (a : Fin n → Nat) (f : Fin n → Fin c),
      fsum n (fun y => a y * h (f y))
        = fsum c (fun d => fsum n (fun y => if f y = d then a y else 0) * h d)
  | 0, a, f => by
    have h0 : fsum c (fun d => fsum 0 (fun y => if f y = d then a y else 0) * h d) = 0 :=
      fsum_eq_zero c _ (fun d => by simp only [fsum_zero, Nat.zero_mul])
    exact h0.symm
  | n + 1, a, f => by
    have ih : fsum n (fun y => a y.succ * h (f y.succ))
        = fsum c (fun d =>
            fsum n (fun y => if f y.succ = d then a y.succ else 0) * h d) :=
      fsum_fiber h n (fun y => a y.succ) (fun y => f y.succ)
    have hs : fsum c (fun d => (if f 0 = d then a 0 else 0) * h d) = a 0 * h (f 0) := by
      refine Eq.trans
        (fsum_single c (fun d => (if f 0 = d then a 0 else 0) * h d) (f 0) ?_) ?_
      · intro d hd
        have hne : ¬ f 0 = d := fun e => hd e.symm
        show (if f 0 = d then a 0 else 0) * h d = 0
        rw [if_neg hne, Nat.zero_mul]
      · show (if f 0 = f 0 then a 0 else 0) * h (f 0) = a 0 * h (f 0)
        rw [if_pos rfl]
    have hsplit :
        fsum c (fun d => fsum (n + 1) (fun y => if f y = d then a y else 0) * h d)
          = fsum c (fun d => (if f 0 = d then a 0 else 0) * h d)
            + fsum c (fun d =>
                fsum n (fun y => if f y.succ = d then a y.succ else 0) * h d) := by
      refine Eq.trans (fsum_congr c ?_)
        (fsum_add c (fun d => (if f 0 = d then a 0 else 0) * h d)
          (fun d => fsum n (fun y => if f y.succ = d then a y.succ else 0) * h d))
      intro d
      show fsum (n + 1) (fun y => if f y = d then a y else 0) * h d
          = (if f 0 = d then a 0 else 0) * h d
            + fsum n (fun y => if f y.succ = d then a y.succ else 0) * h d
      rw [fsum_succ, Nat.add_mul]
    have e : fsum (n + 1) (fun y => a y * h (f y))
        = a 0 * h (f 0) + fsum n (fun y => a y.succ * h (f y.succ)) := rfl
    rw [e, hsplit, hs, ih]

/-! ## (1) Kernels and multi-step script responses -/

/-- Exact integer transition weights: source, label, target. -/
abbrev Kernel (n m : Nat) := Fin n → Fin m → Fin n → Nat

variable {n m c : Nat}

/-- Response of state `x` to the script `w`, read out by the terminal observable `g`. -/
def eval (K : Kernel n m) (g : Fin n → Nat) : List (Fin m) → Fin n → Nat
  | [], x => g x
  | i :: w, x => fsum n (fun y => K x i y * eval K g w y)

/-- One-step coarse exit mass: total weight from `x` under `i` into the fibre over `d`. -/
def mass (K : Kernel n m) (f : Fin n → Fin c) (x : Fin n) (i : Fin m) (d : Fin c) : Nat :=
  fsum n (fun y => if f y = d then K x i y else 0)

/-! ## (2) Observational equivalence and safe compression -/

/-- Agreement on all finite scripts and all coarse terminal observables. -/
def ObsEq (K : Kernel n m) (obs : Fin n → Fin c) (x y : Fin n) : Prop :=
  ∀ (w : List (Fin m)) (g : Fin c → Nat), eval K (g ∘ obs) w x = eval K (g ∘ obs) w y

/-- Local one-step lumpability. -/
def Lumpable (K : Kernel n m) (f : Fin n → Fin c) : Prop :=
  ∀ (x x' : Fin n) (i : Fin m) (d : Fin c), f x = f x' → mass K f x i d = mass K f x' i d

/-- `Q` reproduces every one-step coarse mass of `K` on the merged state space. -/
def IsQuotientKernel (K : Kernel n m) (f : Fin n → Fin c) (Q : Kernel c m) : Prop :=
  ∀ (x : Fin n) (i : Fin m) (d : Fin c), Q (f x) i d = mass K f x i d

/-- A quotient kernel reproduces all multi-step coarse responses exactly. -/
theorem eval_quotient {K : Kernel n m} {f : Fin n → Fin c} {Q : Kernel c m}
    (hQ : IsQuotientKernel K f Q) (g : Fin c → Nat) :
    ∀ (w : List (Fin m)) (x : Fin n), eval Q g w (f x) = eval K (g ∘ f) w x
  | [], _ => rfl
  | i :: w, x => by
    have e1 : eval Q g (i :: w) (f x)
        = fsum c (fun d => Q (f x) i d * eval Q g w d) := rfl
    have e2 : fsum c (fun d => Q (f x) i d * eval Q g w d)
        = fsum c (fun d => mass K f x i d * eval Q g w d) :=
      fsum_congr c (fun d => by rw [hQ x i d])
    have e3 : eval K (g ∘ f) (i :: w) x
        = fsum n (fun y => K x i y * eval K (g ∘ f) w y) := rfl
    have e4 : fsum n (fun y => K x i y * eval K (g ∘ f) w y)
        = fsum n (fun y => K x i y * eval Q g w (f y)) :=
      fsum_congr n (fun y => by rw [eval_quotient hQ g w y])
    have e5 : fsum n (fun y => K x i y * eval Q g w (f y))
        = fsum c (fun d => mass K f x i d * eval Q g w d) :=
      fsum_fiber (eval Q g w) n (K x i) f
    exact e1.trans (e2.trans ((e3.trans (e4.trans e5)).symm))

/-- Lumpability yields an exact quotient kernel. -/
theorem exists_quotient_of_lumpable {K : Kernel n m} {f : Fin n → Fin c}
    (hL : Lumpable K f) : ∃ Q : Kernel c m, IsQuotientKernel K f Q := by
  have key : ∀ e : Fin c, ∃ q : Fin m → Fin c → Nat,
      ∀ x : Fin n, f x = e → ∀ i d, q i d = mass K f x i d := by
    intro e
    by_cases h : ∃ z, f z = e
    · obtain ⟨z, hz⟩ := h
      exact ⟨fun i d => mass K f z i d,
        fun x hx i d => hL z x i d (hz.trans hx.symm)⟩
    · exact ⟨fun _ _ => 0, fun x hx => (h ⟨x, hx⟩).elim⟩
  exact ⟨fun e => Classical.choose (key e),
    fun x => Classical.choose_spec (key (f x)) x rfl⟩

/-- **Safe Compression Theorem.** Under one-step lumpability, merged states are
    observationally equivalent for all scripts and all coarse observables. -/
theorem safe_compression {K : Kernel n m} {f : Fin n → Fin c}
    (hL : Lumpable K f) {x x' : Fin n} (hx : f x = f x') : ObsEq K f x x' := by
  obtain ⟨Q, hQ⟩ := exists_quotient_of_lumpable hL
  intro w g
  rw [← eval_quotient hQ g w x, ← eval_quotient hQ g w x', hx]

/-- Lumpability is exactly the condition for an exact quotient kernel to exist. -/
theorem lumpable_iff_exists_quotient (K : Kernel n m) (f : Fin n → Fin c) :
    Lumpable K f ↔ ∃ Q : Kernel c m, IsQuotientKernel K f Q := by
  constructor
  · intro hL
    exact exists_quotient_of_lumpable hL
  · intro hE
    obtain ⟨Q, hQ⟩ := hE
    intro x x' i d hx
    rw [← hQ x i d, ← hQ x' i d, hx]

/-! ## (3) Irreversibility of unlumpable merging -/

/-- Indicator observable of a coarse state. -/
def indicator (d : Fin c) : Fin c → Nat := fun e => if e = d then 1 else 0

/-- Coarse exit masses are one-step responses to indicator observables. -/
theorem eval_indicator (K : Kernel n m) (f : Fin n → Fin c)
    (x : Fin n) (i : Fin m) (d : Fin c) :
    eval K (indicator d ∘ f) [i] x = mass K f x i d := by
  have h : fsum n (fun y => K x i y * (if f y = d then 1 else 0))
      = fsum n (fun y => if f y = d then K x i y else 0) :=
    fsum_congr n (fun y => by
      by_cases hy : f y = d
      · simp only [if_pos hy, Nat.mul_one]
      · simp only [if_neg hy, Nat.mul_zero])
  exact h

/-- `Q` matches the true one-step response of `x` for every label and coarse observable. -/
def MatchesOneStep (K : Kernel n m) (f : Fin n → Fin c) (Q : Kernel c m) (x : Fin n) : Prop :=
  ∀ (i : Fin m) (g : Fin c → Nat), eval Q g [i] (f x) = eval K (g ∘ f) [i] x

/-- **Irreversibility of Unlumpable Merging Theorem** (response form). No kernel on the
    merged space matches the one-step responses of both `x` and `y`. -/
theorem irreversible_merge {K : Kernel n m} {f : Fin n → Fin c} {x y : Fin n}
    (hf : f x = f y) (hne : ∃ i d, mass K f x i d ≠ mass K f y i d) :
    ¬ ∃ Q : Kernel c m, MatchesOneStep K f Q x ∧ MatchesOneStep K f Q y := by
  intro hE
  obtain ⟨Q, hx, hy⟩ := hE
  obtain ⟨i, d, hd⟩ := hne
  apply hd
  rw [← eval_indicator K f x i d, ← eval_indicator K f y i d,
    ← hx i (indicator d), ← hy i (indicator d), hf]

/-- The same obstruction stated directly on coarse transition weights. -/
theorem irreversible_merge_mass {K : Kernel n m} {f : Fin n → Fin c} {x y : Fin n}
    (hf : f x = f y) (hne : ∃ i d, mass K f x i d ≠ mass K f y i d) :
    ¬ ∃ Q : Kernel c m,
        (∀ i d, Q (f x) i d = mass K f x i d) ∧ (∀ i d, Q (f y) i d = mass K f y i d) := by
  intro hE
  obtain ⟨Q, hx, hy⟩ := hE
  obtain ⟨i, d, hd⟩ := hne
  apply hd
  rw [← hx i d, ← hy i d, hf]

/-- A coarse mass gap is a genuine observable distinction. -/
theorem not_obsEq_of_gap {K : Kernel n m} {f : Fin n → Fin c} {x y : Fin n}
    (hne : ∃ i d, mass K f x i d ≠ mass K f y i d) : ¬ ObsEq K f x y := by
  intro h
  obtain ⟨i, d, hd⟩ := hne
  apply hd
  rw [← eval_indicator K f x i d, ← eval_indicator K f y i d]
  exact h [i] (indicator d)

/-- Exact dichotomy: merging along `f` is observationally lossless iff `f` is lumpable. -/
theorem lumpable_iff_obsEq (K : Kernel n m) (f : Fin n → Fin c) :
    Lumpable K f ↔ ∀ x y : Fin n, f x = f y → ObsEq K f x y := by
  constructor
  · intro hL x y hxy
    exact safe_compression hL hxy
  · intro H x x' i d hx
    rw [← eval_indicator K f x i d, ← eval_indicator K f x' i d]
    exact H x x' hx [i] (indicator d)

/-- Any side information `τ` that repairs the one-step responses must separate `x` and `y`:
    the lost distinction has to be re-injected from outside the merged state. -/
theorem reinjection_must_separate {T : Type} {K : Kernel n m} {f : Fin n → Fin c}
    {x y : Fin n} (hf : f x = f y) (hne : ∃ i d, mass K f x i d ≠ mass K f y i d)
    (τ : Fin n → T) (Q : Fin c → T → Fin m → Fin c → Nat)
    (hx : ∀ i d, Q (f x) (τ x) i d = mass K f x i d)
    (hy : ∀ i d, Q (f y) (τ y) i d = mass K f y i d) : τ x ≠ τ y := by
  intro ht
  obtain ⟨i, d, hd⟩ := hne
  apply hd
  rw [← hx i d, ← hy i d, hf, ht]

/-- Conversely, one re-injected bit suffices for the one-step responses of a pair. -/
theorem one_bit_reinjection (K : Kernel n m) (f : Fin n → Fin c) (x y : Fin n) :
    ∃ Q : Fin c → Bool → Fin m → Fin c → Nat,
      (∀ i d, Q (f x) true i d = mass K f x i d) ∧
      (∀ i d, Q (f y) false i d = mass K f y i d) :=
  ⟨fun _ t i d => cond t (mass K f x i d) (mass K f y i d),
    fun _ _ => rfl, fun _ _ => rfl⟩

/-! ## (4) Explicit four-state witness

Labels `i : Fin 4` encode pairs (intervention `i / 2`, delay `i % 2`).
State 0 exits to `2` when intervention XOR delay is 0, and to `3` otherwise.
State 1 does the opposite. States 2 and 3 are absorbing.
Degree and every one- and two-way marginal agree; only the joint law differs. -/

/-- Total outgoing weight over all labels and targets. -/
def degree (K : Kernel n m) (x : Fin n) : Nat :=
  fsum m (fun i => fsum n (fun y => K x i y))

/-- Marginal count of the label component `κ` at value `t`. -/
def labelCount {k : Nat} (K : Kernel n m) (κ : Fin m → Fin k) (x : Fin n) (t : Fin k) : Nat :=
  fsum m (fun i => if κ i = t then fsum n (fun y => K x i y) else 0)

/-- Two-way marginal of the label component `κ` and the coarse exit. -/
def labelExitCount {k : Nat} (K : Kernel n m) (f : Fin n → Fin c) (κ : Fin m → Fin k)
    (x : Fin n) (t : Fin k) (d : Fin c) : Nat :=
  fsum m (fun i => if κ i = t then mass K f x i d else 0)

def actionOf (i : Fin 4) : Fin 2 := ⟨i.val / 2, by have := i.isLt; omega⟩

def delayOf (i : Fin 4) : Fin 2 := ⟨i.val % 2, by omega⟩

/-- Intervention XOR delay. -/
def parity (i : Fin 4) : Nat := (i.val / 2 + i.val % 2) % 2

def witnessK : Kernel 4 4 := fun x i y =>
  if (x.val = 0 ∧ y.val = 2 + parity i)
      ∨ (x.val = 1 ∧ y.val = 3 - parity i)
      ∨ (2 ≤ x.val ∧ y.val = x.val)
  then 1 else 0

/-- Merges states 0 and 1, keeping the exits 2 and 3 distinct. -/
def mergeMap (x : Fin 4) : Fin 3 := ⟨x.val - 1, by have := x.isLt; omega⟩

theorem witness_merged : mergeMap 0 = mergeMap 1 := by decide +kernel

theorem witness_degree : degree witnessK 0 = 4 ∧ degree witnessK 1 = 4 := by
  decide +kernel

theorem witness_delay :
    ∀ t : Fin 2, labelCount witnessK delayOf 0 t = 2 ∧ labelCount witnessK delayOf 1 t = 2 := by
  decide +kernel

theorem witness_action :
    ∀ t : Fin 2, labelCount witnessK actionOf 0 t = 2 ∧ labelCount witnessK actionOf 1 t = 2 := by
  decide +kernel

theorem witness_delay_exit : ∀ (t : Fin 2) (d : Fin 3),
    labelExitCount witnessK mergeMap delayOf 0 t d
      = labelExitCount witnessK mergeMap delayOf 1 t d := by
  decide +kernel

theorem witness_action_exit : ∀ (t : Fin 2) (d : Fin 3),
    labelExitCount witnessK mergeMap actionOf 0 t d
      = labelExitCount witnessK mergeMap actionOf 1 t d := by
  decide +kernel

theorem witness_gap :
    ∃ (i : Fin 4) (d : Fin 3), mass witnessK mergeMap 0 i d ≠ mass witnessK mergeMap 1 i d :=
  ⟨0, 1, by decide +kernel⟩

/-- **Finite witness.** States 0 and 1 have equal total degree and equal marginal delay
    counts, yet merging them is strictly irreversible. -/
theorem witness_strictly_irreversible :
    mergeMap 0 = mergeMap 1
    ∧ degree witnessK 0 = degree witnessK 1
    ∧ (∀ t : Fin 2, labelCount witnessK delayOf 0 t = labelCount witnessK delayOf 1 t)
    ∧ ¬ Lumpable witnessK mergeMap
    ∧ ¬ ObsEq witnessK mergeMap 0 1
    ∧ ¬ ∃ Q : Kernel 3 4,
        MatchesOneStep witnessK mergeMap Q 0 ∧ MatchesOneStep witnessK mergeMap Q 1 := by
  refine ⟨witness_merged, witness_degree.1.trans witness_degree.2.symm,
    fun t => (witness_delay t).1.trans (witness_delay t).2.symm, ?_,
    not_obsEq_of_gap witness_gap, irreversible_merge witness_merged witness_gap⟩
  intro hL
  obtain ⟨i, d, hd⟩ := witness_gap
  exact hd (hL 0 1 i d witness_merged)

/-! ## Axiom audit -/

#print axioms eval_quotient
#print axioms safe_compression
#print axioms lumpable_iff_exists_quotient
#print axioms lumpable_iff_obsEq
#print axioms irreversible_merge
#print axioms irreversible_merge_mass
#print axioms not_obsEq_of_gap
#print axioms reinjection_must_separate
#print axioms one_bit_reinjection
#print axioms witness_delay_exit
#print axioms witness_action_exit
#print axioms witness_strictly_irreversible

end QuotientCausality
