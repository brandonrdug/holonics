import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# What can a partially observed return teach?

There is one index per eligible observation, even when several live
openings could have produced it. A completion can record origin, actor,
operation, destination and exit. Release can be a separate completion.
The bounds are on *past evidence*, without a stationarity assumption.
The extrema for different questions need not occur together.
-/

set_option autoImplicit false

namespace Holonics.ContinuationEvidence
noncomputable section
open Classical Finset

variable {I Ω Y : Type*}

/-- Still possible completions of an observed prefix. An empty support
is a representation error. Keep an explicit outside alternative when needed. -/
structure Support (I Ω : Type*) where
  holds : I → Ω → Prop
  live : ∀ i, ∃ x, holds i x

def Allows (s : Support I Ω) (choose : I → Ω) : Prop :=
  ∀ i, s.holds i (choose i)

def project (s : Support I Ω) (q : Ω → Y) : Support I Y where
  holds i y := ∃ x, s.holds i x ∧ q x = y
  live i := by
    obtain ⟨x,hx⟩ := s.live i
    exact ⟨q x, x, hx, rfl⟩

variable [Fintype I] (w : I → ℕ) (s : Support I Ω) (H : Ω → Prop)

def mass (u : I → ℕ) (P : I → Prop) := ∑ i, if P i then u i else 0

def lower := mass w (fun i => ∀ x, s.holds i x → H x)
def upper := mass w (fun i => ∃ x, s.holds i x ∧ H x)
def actual (f : I → Ω) := mass w (fun i => H (f i))

theorem mono {P Q : I → Prop} (h : ∀ i, P i → Q i) : mass w P ≤ mass w Q := by
  apply sum_le_sum
  intro i _
  by_cases p : P i
  · simp [p, h i p]
  · simp [p]

theorem bounds {f : I → Ω} (hf : Allows s f) :
    lower w s H ≤ actual w H f ∧ actual w H f ≤ upper w s H :=
  ⟨mono w (fun i h => h _ (hf i)), mono w (fun i h => ⟨_, hf i, h⟩)⟩

/-- These bounds are attainable separately when choices at distinct
observations are free. Correlated choices can only narrow the interval. -/
theorem sharp :
    (∃ f, Allows s f ∧ actual w H f = lower w s H) ∧
    (∃ f, Allows s f ∧ actual w H f = upper w s H) := by
  constructor
  · have step : ∀ i, ∃ x, s.holds i x ∧ (H x → ∀ y, s.holds i y → H y) := by
      intro i
      by_cases h : ∃ y, s.holds i y ∧ ¬ H y
      · obtain ⟨y,hy,hn⟩ := h
        exact ⟨y,hy,fun he => (hn he).elim⟩
      · obtain ⟨x,hx⟩ := s.live i
        exact ⟨x,hx,fun _ y hy => by
          by_contra hn
          exact h ⟨y,hy,hn⟩⟩
    let f := fun i => choose (step i)
    have hf : Allows s f := fun i => (choose_spec (step i)).1
    exact ⟨f,hf,le_antisymm (mono w (fun i => (choose_spec (step i)).2)) (bounds w s H hf).1⟩
  · have step : ∀ i, ∃ x, s.holds i x ∧ ((∃ y, s.holds i y ∧ H y) → H x) := by
      intro i
      by_cases h : ∃ y, s.holds i y ∧ H y
      · obtain ⟨y,hy,he⟩ := h
        exact ⟨y,hy,fun _ => he⟩
      · obtain ⟨x,hx⟩ := s.live i
        exact ⟨x,hx,fun he => (h he).elim⟩
    let f := fun i => choose (step i)
    have hf : Allows s f := fun i => (choose_spec (step i)).1
    exact ⟨f,hf,le_antisymm (bounds w s H hf).2 (mono w (fun i => (choose_spec (step i)).2))⟩

/-- Learning another part of an observation narrows both ends. -/
theorem refinement (t : Support I Ω) (h : ∀ i x, t.holds i x → s.holds i x) :
    lower w s H ≤ lower w t H ∧ upper w t H ≤ upper w s H := by
  refine ⟨mono w (fun i hs x hx => hs x (h i x hx)), mono w ?_⟩
  rintro i ⟨x,hx,he⟩
  exact ⟨x,h i x hx,he⟩

/-- Projection commutes with both bounds. The actor may be certain
before we can distinguish two different openings with that actor. -/
theorem projection (q : Ω → Y) (A : Y → Prop) :
    lower w (project s q) A = lower w s (A ∘ q) ∧
    upper w (project s q) A = upper w s (A ∘ q) := by
  constructor
  · unfold lower
    apply congrArg (mass w)
    funext i
    apply propext
    constructor
    · exact fun h x hx => h (q x) ⟨x,hx,rfl⟩
    · rintro h _ ⟨x,hx,rfl⟩
      exact h x hx
  · unfold upper
    apply congrArg (mass w)
    funext i
    apply propext
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,ha⟩
      exact ⟨x,hx,ha⟩
    · rintro ⟨x,hx,ha⟩
      exact ⟨q x,⟨x,hx,rfl⟩,ha⟩

/-- Competing alternatives divide a common exposure exactly once.
Ambiguous mass contributes to neither lower bound twice. -/
theorem complement : lower w s H + upper w s (fun x => ¬ H x) = ∑ i, w i := by
  unfold lower upper mass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have h : (∃ x, s.holds i x ∧ ¬ H x) ↔ ¬ ∀ x, s.holds i x → H x := by simp
  simp only [h]
  by_cases h' : ∀ x, s.holds i x → H x
  · rw [if_pos h', if_neg (not_not.mpr h'), add_zero]
  · rw [if_neg h', if_pos h', zero_add]

/-- A floor is safe under every still plausible attribution exactly
when the forced mass pays it. No choice of an owner is required. -/
theorem guard_iff (floor : ℕ) :
    floor ≤ lower w s H ↔ ∀ f, Allows s f → floor ≤ actual w H f := by
  constructor
  · exact fun h f hf => le_trans h (bounds w s H hf).1
  · intro h
    obtain ⟨f, hf, he⟩ := (sharp w s H).1
    rw [← he]
    exact h f hf

/-- Two candidate completions share an actor but differ in origin.
The first coordinate is the actor and the second is the origin. -/
def oneActor : Support I (Bool × Bool) where
  holds _ x := x.1 = true
  live _ := ⟨(true,false), rfl⟩

theorem actor_before_origin :
    lower w oneActor (fun x => x.1 = true) = ∑ i, w i ∧
    lower w oneActor (fun x => x.2 = true) = 0 ∧
    upper w oneActor (fun x => x.2 = true) = ∑ i, w i := by
  have ha : ∀ i : I, ∀ x, oneActor.holds i x → x.1 = true := fun _ _ h => h
  have hn : ∀ i : I, ¬ ∀ x, oneActor.holds i x → x.2 = true :=
    fun _ h => Bool.false_ne_true (h (true,false) rfl)
  have hy : ∀ i : I, ∃ x, oneActor.holds i x ∧ x.2 = true :=
    fun _ => ⟨(true,true),rfl,rfl⟩
  refine ⟨sum_congr rfl (fun i _ => if_pos (ha i)), ?_,
    sum_congr rfl (fun i _ => if_pos (hy i))⟩
  exact sum_eq_zero (fun i _ => if_neg (hn i))

#print axioms guard_iff
#print axioms actor_before_origin

#print axioms bounds
#print axioms sharp
#print axioms refinement
#print axioms projection
#print axioms complement
end
end Holonics.ContinuationEvidence
