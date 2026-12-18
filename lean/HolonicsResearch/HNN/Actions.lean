import Mathlib.Logic.Function.Iterate
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic

/-!
# Which changes can travel together?

An observed change in one coordinate proposes a map of response states.
Orders of independent changes are equivalent if the corresponding squares
close everywhere. Conversely a failed square distinguishes two orders at
some state. An observation of a correction at one point determines all
its images on that orbit *if* the correction commutes with the moves.
The compatibility test below states exactly the hypothesis needed for
such an extension on a transitive orbit.
-/

namespace Holonics.Actions

variable {I X : Type*}

/-- Moves are read in the order heard. An element of I names both the
coordinate and its value relative to a particular origin. -/
def walk (a : I → X → X) (x : X) : List I → X
  | [] => x
  | i::w => walk a (a i x) w

theorem append (a : I → X → X) (x : X) (u v : List I) :
    walk a x (u ++ v) = walk a (walk a x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons i u ih => exact ih (a i x)

def Closed (a : I → X → X) : Prop := ∀ i j, Function.Commute (a i) (a j)

variable {a : I → X → X}

/-- I may be the subtype of just the moves participating in this
question. Independent of any later numerical encoding of their names. -/
theorem permuted (h : Closed a) {u v : List I} (p : u.Perm v) (x : X) :
    walk a x u = walk a x v := by
  induction p generalizing x with
  | nil => rfl
  | cons i _ ih => exact ih (a i x)
  | swap i j w =>
    simp only [walk]
    rw [h i j x]
  | trans _ _ ih ih' => exact (ih x).trans (ih' x)

theorem order_iff : Closed a ↔
    ∀ (u v : List I), u.Perm v → ∀ x, walk a x u = walk a x v := by
  constructor
  · exact fun _ => fun _ _ p x => permuted ‹Closed a› p x
  · intro h i j x
    exact h _ _ (List.Perm.swap i j []) x

/-- A controlled change has been observed with every possible incoming
state. Any two maps fitting those observations must agree everywhere. -/
theorem identified {b : I → X → X} (seen : I → X → X → Prop)
    (covered : ∀ i x, ∃ y, seen i x y)
    (ha : ∀ i x y, seen i x y → a i x = y)
    (hb : ∀ i x y, seen i x y → b i x = y) :
    a = b := by
  funext i x
  obtain ⟨y,h⟩ := covered i x
  exact (ha i x y h).trans (hb i x y h).symm

/-- If the law of composition really holds along the queried route,
each observed edge transports the result through another corner. -/
theorem completion {Z : Type*} (site : I → Z → Z) (response : Z → X)
    (h : ∀ i z, response (site i z) = a i (response z))
    (z : Z) (w : List I) :
    response (walk site z w) = walk a (response z) w := by
  induction w generalizing z with
  | nil => rfl
  | cons i w ih => simp only [walk,ih,h]

def Preserves (a : I → X → X) (f : X → X) : Prop :=
  ∀ i, Function.Commute f (a i)

/-- Commuting with single changes suffices for every finite continuation. -/
theorem carry {f : X → X} (h : Preserves a f) (x : X) (w : List I) :
    f (walk a x w) = walk a (f x) w :=
  completion a f h x w

/-- Given the image y of the anchor x, two routes to the same state
must give the same image. This condition concerns the two anchors.
It does not require the moves to commute. -/
def Compatible (a : I → X → X) (x y : X) : Prop :=
  ∀ u v, walk a x u = walk a x v → walk a y u = walk a y v

def Covers (a : I → X → X) (x : X) : Prop :=
  ∀ z, ∃ w, walk a x w = z

theorem determined {f g : X → X} {x : X}
    (hf : Preserves a f) (hg : Preserves a g) (e : f x = g x)
    (w : List I) : f (walk a x w) = g (walk a x w) := by
  rw [carry hf,carry hg,e]

theorem extends_iff {x y : X} (hc : Covers a x) :
    Compatible a x y ↔ ∃! f : X → X, Preserves a f ∧ f x = y := by
  constructor
  · intro h
    choose route reaches using hc
    let f : X → X := fun z => walk a y (route z)
    have along (w : List I) : f (walk a x w) = walk a y w := h _ w (reaches _)
    have hf : Preserves a f := by
      intro i z
      have q := along (route z ++ [i])
      rw [append,append,reaches] at q
      exact q
    have hx : f x = y := along []
    refine ⟨f,⟨hf,hx⟩,?_⟩
    rintro g ⟨hg,e⟩
    funext z
    have e0 := determined hg hf (e.trans hx.symm) (route z)
    rw [reaches] at e0
    exact e0
  · rintro ⟨f,⟨hf,rfl⟩,_⟩ u v e
    rw [← carry hf,← carry hf,e]

/-- On a commutative orbit any reachable image yields such a map.
A single route to that image acts on every other state. -/
theorem route_preserves (h : Closed a) (w : List I) :
    Preserves a (fun z => walk a z w) := by
  intro i z
  have p := permuted h (List.perm_append_comm (l₁ := [i]) (l₂ := w)) z
  rw [append,append] at p
  exact p

theorem one_image (h : Closed a) {x : X} (hc : Covers a x) (y : X) :
    ∃! f : X → X, Preserves a f ∧ f x = y := by
  obtain ⟨w,rfl⟩ := hc y
  refine ⟨_,⟨route_preserves h w,rfl⟩,?_⟩
  rintro g ⟨hg,hx⟩
  funext z
  obtain ⟨u,rfl⟩ := hc z
  exact determined hg (route_preserves h w) hx u

/-- If applying the correction before and after the other changes
gives two answers, no order-blind reader can agree with both. -/
theorem order_matters {x : X} {f : X → X} {w : List I}
    (h : f (walk a x w) ≠ walk a (f x) w) (prediction : X) :
    prediction ≠ f (walk a x w) ∨ prediction ≠ walk a (f x) w := by
  by_contra! bad
  exact h (bad.1.symm.trans bad.2)

#print axioms order_iff
#print axioms identified
#print axioms completion
#print axioms extends_iff
#print axioms one_image
#print axioms order_matters

end Holonics.Actions
