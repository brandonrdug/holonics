/-
  Core Lean only: no imports, no `sorry`, no custom axioms.
  Formalizes two-sided Boolean context equivalence and unsigned two-rail chiral
  Dyck stack balance for the delimiter guard in src/ring/ring.c and src/simplex/simplex.c.
-/
set_option autoImplicit false

/-! ## 1. Two-sided Boolean context equivalence -/

namespace Ctx

/-- Two letters are equivalent when no left or right context separates them. -/
def ctxEquiv {n : Nat} (left right : Fin n → Fin n → Bool) (a b : Fin n) : Prop :=
  (∀ x, left a x = left b x) ∧ (∀ x, right a x = right b x)

theorem ctxEquiv_refl {n : Nat} (left right : Fin n → Fin n → Bool) (a : Fin n) :
    ctxEquiv left right a a :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem ctxEquiv_symm {n : Nat} {left right : Fin n → Fin n → Bool} {a b : Fin n}
    (h : ctxEquiv left right a b) : ctxEquiv left right b a :=
  ⟨fun x => (h.1 x).symm, fun x => (h.2 x).symm⟩

theorem ctxEquiv_trans {n : Nat} {left right : Fin n → Fin n → Bool} {a b c : Fin n}
    (h₁ : ctxEquiv left right a b) (h₂ : ctxEquiv left right b c) :
    ctxEquiv left right a c :=
  ⟨fun x => (h₁.1 x).trans (h₂.1 x), fun x => (h₁.2 x).trans (h₂.2 x)⟩

theorem ctxEquiv_equivalence {n : Nat} (left right : Fin n → Fin n → Bool) :
    Equivalence (ctxEquiv left right) :=
  ⟨fun a => ctxEquiv_refl left right a,
   fun h => ctxEquiv_symm h,
   fun h₁ h₂ => ctxEquiv_trans h₁ h₂⟩

/-- A bijection of the alphabet, given with its two-sided inverse. -/
structure Bij (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ a, toFun (invFun a) = a

/-- Relabel a support predicate along a bijection. -/
def transport {n : Nat} (σ : Bij n) (P : Fin n → Fin n → Bool) : Fin n → Fin n → Bool :=
  fun a x => P (σ.invFun a) (σ.invFun x)

theorem transport_apply {n : Nat} (σ : Bij n) (P : Fin n → Fin n → Bool) (a x : Fin n) :
    transport σ P (σ.toFun a) (σ.toFun x) = P a x := by
  have ha := σ.left_inv a
  have hx := σ.left_inv x
  change P (σ.invFun (σ.toFun a)) (σ.invFun (σ.toFun x)) = P a x
  rw [ha, hx]

/-- Any bijection intertwining two pairs of supports preserves and reflects `ctxEquiv`. -/
theorem ctxEquiv_intertwine {n : Nat} (σ : Bij n) {L R L' R' : Fin n → Fin n → Bool}
    (hL : ∀ a x, L' (σ.toFun a) (σ.toFun x) = L a x)
    (hR : ∀ a x, R' (σ.toFun a) (σ.toFun x) = R a x) (a b : Fin n) :
    ctxEquiv L' R' (σ.toFun a) (σ.toFun b) ↔ ctxEquiv L R a b := by
  constructor
  · intro h
    exact ⟨fun x => (hL a x).symm.trans ((h.1 (σ.toFun x)).trans (hL b x)),
           fun x => (hR a x).symm.trans ((h.2 (σ.toFun x)).trans (hR b x))⟩
  · intro h
    refine ⟨fun y => ?_, fun y => ?_⟩
    · have key : L' (σ.toFun a) (σ.toFun (σ.invFun y))
          = L' (σ.toFun b) (σ.toFun (σ.invFun y)) :=
        (hL a (σ.invFun y)).trans ((h.1 (σ.invFun y)).trans (hL b (σ.invFun y)).symm)
      rewrite [σ.right_inv y] at key
      exact key
    · have key : R' (σ.toFun a) (σ.toFun (σ.invFun y))
          = R' (σ.toFun b) (σ.toFun (σ.invFun y)) :=
        (hR a (σ.invFun y)).trans ((h.2 (σ.invFun y)).trans (hR b (σ.invFun y)).symm)
      rewrite [σ.right_inv y] at key
      exact key

/-- Context equivalence is invariant under relabelling by any bijection. -/
theorem ctxEquiv_transport {n : Nat} (σ : Bij n) (left right : Fin n → Fin n → Bool)
    (a b : Fin n) :
    ctxEquiv (transport σ left) (transport σ right) (σ.toFun a) (σ.toFun b)
      ↔ ctxEquiv left right a b :=
  ctxEquiv_intertwine σ (transport_apply σ left) (transport_apply σ right) a b

end Ctx

/-! ## 2. Unsigned two-rail Dyck words with an explicit stack -/

namespace Dyck

/-- `(true, i)` opens kind `i`; `(false, i)` closes kind `i`. -/
abbrev Delim (k : Nat) := Bool × Fin k

/-- Process one delimiter; `none` signals an underflow or a kind mismatch. -/
def stepStack {k : Nat} (s : List (Fin k)) (d : Delim k) : Option (List (Fin k)) :=
  match d with
  | (true, i) => some (i :: s)
  | (false, i) =>
    match s with
    | [] => none
    | j :: t => if i = j then some t else none

/-- Process a word starting from a given stack. -/
def run {k : Nat} : List (Delim k) → List (Fin k) → Option (List (Fin k))
  | [], s => some s
  | d :: w, s => (stepStack s d).bind (run w)

/-- The word can be processed from stack `s` without failure. -/
def validFrom {k : Nat} (s : List (Fin k)) (w : List (Delim k)) : Prop :=
  ∃ t, run w s = some t

/-- The word takes the empty stack back to the empty stack. -/
def balanced {k : Nat} (w : List (Delim k)) : Prop :=
  run w [] = some []

/-- Opener rail. -/
def up {k : Nat} : Delim k → Nat
  | (true, _) => 1
  | (false, _) => 0

/-- Closer rail. -/
def down {k : Nat} : Delim k → Nat
  | (true, _) => 0
  | (false, _) => 1

/-- Number of openers. -/
def opens {k : Nat} : List (Delim k) → Nat
  | [] => 0
  | d :: w => up d + opens w

/-- Number of closers. -/
def closes {k : Nat} : List (Delim k) → Nat
  | [] => 0
  | d :: w => down d + closes w

theorem bind_split {α β : Type} {o : Option α} {f : α → Option β} {b : β}
    (h : o.bind f = some b) : ∃ a, o = some a ∧ f a = some b := by
  cases o with
  | none =>
    have e : (none : Option β) = some b := h
    cases e
  | some a => exact ⟨a, rfl, h⟩

theorem run_cons_some {k : Nat} {s t : List (Fin k)} {d : Delim k} {w : List (Delim k)}
    (h : stepStack s d = some t) : run (d :: w) s = run w t := by
  change (stepStack s d).bind (run w) = run w t
  rewrite [h]
  rfl

theorem run_append {k : Nat} (u v : List (Delim k)) (s : List (Fin k)) :
    run (u ++ v) s = (run u s).bind (run v) := by
  induction u generalizing s with
  | nil => rfl
  | cons d u ih =>
    change (stepStack s d).bind (run (u ++ v))
      = ((stepStack s d).bind (run u)).bind (run v)
    cases stepStack s d with
    | none => rfl
    | some t => exact ih t

/-- One step conserves stack height plus openers against closers. -/
theorem step_balance {k : Nat} {s t : List (Fin k)} {d : Delim k}
    (h : stepStack s d = some t) : s.length + up d = t.length + down d := by
  obtain ⟨b, i⟩ := d
  cases b with
  | true =>
    have e : i :: s = t := Option.some.inj h
    subst e
    rfl
  | false =>
    cases s with
    | nil =>
      have e : (none : Option (List (Fin k))) = some t := h
      cases e
    | cons j s =>
      by_cases hij : i = j
      · have e : stepStack (j :: s) (false, i) = some s := by simp [stepStack, hij]
        have e₂ : s = t := Option.some.inj (e.symm.trans h)
        subst e₂
        rfl
      · have e : stepStack (j :: s) (false, i) = none := by simp [stepStack, hij]
        have e₂ : (none : Option (List (Fin k))) = some t := e.symm.trans h
        cases e₂

/-- Exact conservation law for a whole run, stated in `Nat`. -/
theorem run_balance {k : Nat} (w : List (Delim k)) :
    ∀ (s t : List (Fin k)), run w s = some t →
      s.length + opens w = t.length + closes w := by
  induction w with
  | nil =>
    intro s t h
    have e : s = t := Option.some.inj h
    subst e
    rfl
  | cons d w ih =>
    intro s t h
    have h' : (stepStack s d).bind (run w) = some t := h
    obtain ⟨u, hu, hr⟩ := bind_split h'
    have h₁ := step_balance hu
    have h₂ := ih u t hr
    change s.length + (up d + opens w) = t.length + (down d + closes w)
    omega

theorem valid_prefix {k : Nat} {s : List (Fin k)} {p q : List (Delim k)}
    (h : validFrom s (p ++ q)) : validFrom s p := by
  obtain ⟨t, ht⟩ := h
  have ht' : (run p s).bind (run q) = some t := (run_append p q s).symm.trans ht
  obtain ⟨u, hu, _⟩ := bind_split ht'
  exact ⟨u, hu⟩

theorem balanced_valid {k : Nat} {w : List (Delim k)} (h : balanced w) :
    validFrom [] w :=
  ⟨[], h⟩

/-- At each prefix, the opener surplus is exactly the current stack height. -/
theorem prefix_conservation {k : Nat} {p q : List (Delim k)}
    (h : validFrom [] (p ++ q)) :
    ∃ t, run p [] = some t ∧ opens p = closes p + t.length := by
  obtain ⟨t, ht⟩ := valid_prefix h
  have e : 0 + opens p = t.length + closes p := run_balance p [] t ht
  exact ⟨t, ht, by omega⟩

/-- Every prefix of a balanced word has at least as many openers as closers. -/
theorem prefix_balance {k : Nat} {p w : List (Delim k)}
    (h : balanced w) (hp : p <+: w) : closes p ≤ opens p := by
  obtain ⟨q, rfl⟩ := hp
  obtain ⟨t, _, e⟩ := prefix_conservation (balanced_valid h)
  omega

/-- A balanced word has equal opener and closer counts. -/
theorem balanced_counts {k : Nat} {w : List (Delim k)} (h : balanced w) :
    opens w = closes w := by
  have e : 0 + opens w = 0 + closes w := run_balance w [] [] h
  omega

theorem balanced_append {k : Nat} {u v : List (Delim k)}
    (hu : balanced u) (hv : balanced v) : balanced (u ++ v) := by
  have hu' : run u [] = some [] := hu
  change run (u ++ v) [] = some []
  rewrite [run_append, hu']
  exact hv

/-- Concatenating balanced words gives a valid, balanced word with equal counts. -/
theorem concat_valid_balanced {k : Nat} {u v : List (Delim k)}
    (hu : balanced u) (hv : balanced v) :
    validFrom [] (u ++ v) ∧ balanced (u ++ v) ∧ opens (u ++ v) = closes (u ++ v) :=
  have h := balanced_append hu hv
  ⟨balanced_valid h, h, balanced_counts h⟩

/-! ### Matched-pair cancellation -/

theorem run_pair {k : Nat} (i : Fin k) (v : List (Delim k)) (t : List (Fin k)) :
    run ((true, i) :: (false, i) :: v) t = run v t := by
  have e₁ : stepStack t (true, i) = some (i :: t) := rfl
  have e₂ : stepStack (i :: t) (false, i) = some t := by simp [stepStack]
  exact (run_cons_some e₁).trans (run_cons_some e₂)

/-- Deleting an adjacent matched pair anywhere leaves the stack action unchanged. -/
theorem run_cancel {k : Nat} (i : Fin k) (u v : List (Delim k)) (s : List (Fin k)) :
    run (u ++ (true, i) :: (false, i) :: v) s = run (u ++ v) s := by
  have e : run ((true, i) :: (false, i) :: v) = run v := funext fun t => run_pair i v t
  rw [run_append, run_append, e]

/-! ### The monoid of balanced words -/

abbrev Word (k : Nat) := { w : List (Delim k) // balanced w }

def one {k : Nat} : Word k := ⟨[], rfl⟩

def mul {k : Nat} (a b : Word k) : Word k :=
  ⟨a.1 ++ b.1, balanced_append a.2 b.2⟩

theorem one_mul {k : Nat} (a : Word k) : mul one a = a :=
  Subtype.ext (List.nil_append a.1)

theorem mul_one {k : Nat} (a : Word k) : mul a one = a :=
  Subtype.ext (List.append_nil a.1)

theorem mul_assoc {k : Nat} (a b c : Word k) : mul (mul a b) c = mul a (mul b c) :=
  Subtype.ext (List.append_assoc a.1 b.1 c.1)

theorem mul_left_cancel {k : Nat} {a b c : Word k} (h : mul a b = mul a c) : b = c := by
  have e : a.1 ++ b.1 = a.1 ++ c.1 := congrArg Subtype.val h
  exact Subtype.ext (List.append_cancel_left e)

theorem mul_right_cancel {k : Nat} {a b c : Word k} (h : mul a c = mul b c) : a = b := by
  have e : a.1 ++ c.1 = b.1 ++ c.1 := congrArg Subtype.val h
  exact Subtype.ext (List.append_cancel_right e)

end Dyck

#print axioms Ctx.ctxEquiv_equivalence
#print axioms Ctx.ctxEquiv_intertwine
#print axioms Ctx.ctxEquiv_transport
#print axioms Dyck.run_balance
#print axioms Dyck.prefix_conservation
#print axioms Dyck.prefix_balance
#print axioms Dyck.concat_valid_balanced
#print axioms Dyck.run_cancel
#print axioms Dyck.mul_assoc
#print axioms Dyck.mul_left_cancel
#print axioms Dyck.mul_right_cancel
