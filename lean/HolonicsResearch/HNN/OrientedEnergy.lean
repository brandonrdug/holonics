import HolonicsResearch.HNN.OrderedContact
import Mathlib.Tactic

/-!
# A Hermitian completion of ordered area

For every earlier and later step form the row x + i y. Summing its
conjugate outer product gives a real simultaneous contact and an
imaginary ordered contact. This file uses only the two integral parts.
Both are independent of the cuts used for reading the path.

No complex matrix is needed for the bound. Twice the determinant of
a two-channel Gram matrix is a sum over pairs of rows of the squared
moduli of their minors.
-/

namespace Holonics.OrientedEnergy
open OrderedContact

variable {ι : Type*}
abbrev Row (ι : Type*) := ι → ℤ
abbrev Couplet (ι : Type*) := Row ι × Row ι

/-- Ordered pairs of distinct occurrences. -/
def earlier : List (Row ι) → List (Couplet ι)
  | [] => []
  | x::xs => xs.map (fun y => (x,y)) ++ earlier xs

def moment (xs : List (Row ι)) (a b : ι) : ℤ :=
  (xs.map (fun x => x a * x b)).sum

def real (p : Couplet ι) (a b : ι) := p.1 a * p.1 b + p.2 a * p.2 b
def imag (p : Couplet ι) (a b : ι) := p.1 a * p.2 b - p.2 a * p.1 b

def re (ps : List (Couplet ι)) (a b : ι) := (ps.map fun p => real p a b).sum
def im (ps : List (Couplet ι)) (a b : ι) := (ps.map fun p => imag p a b).sum

theorem first (x : Row ι) (xs : List (Row ι)) (a b : ι) :
    re (xs.map (fun y => (x,y))) a b = xs.length * (x a*x b) + moment xs a b ∧
    im (xs.map (fun y => (x,y))) a b =
      x a*(read xs).mass b - x b*(read xs).mass a := by
  induction xs with
  | nil => simp [re,im,moment,one]
  | cons y xs ih =>
    simp only [re,im,moment,List.map_cons,List.sum_cons,read_cons,join,atom,
      List.length_cons,Nat.cast_add,Nat.cast_one] at *
    rw [ih.1,ih.2]
    unfold real imag
    constructor <;> ring

/-- A diagonal count and a wedge sum suffice. No array of pairs need
be materialised. The expression also holds for a path of length zero. -/
theorem complete (xs : List (Row ι)) (a b : ι) :
    re (earlier xs) a b = (xs.length - 1 : ℤ) * moment xs a b ∧
    im (earlier xs) a b = (read xs).area a b := by
  induction xs with
  | nil => simp [earlier,re,im,moment,one]
  | cons x xs ih =>
    have h := first x xs a b
    simp only [re,im,moment,earlier,List.map_append,List.sum_append,List.map_cons,
      List.sum_cons,read_cons,join,atom,List.length_cons,Nat.cast_add,Nat.cast_one] at *
    rw [h.1,h.2,ih.1,ih.2]
    constructor <;> ring

theorem conjugation (xs : List (Row ι)) (a b : ι) :
    re (earlier xs.reverse) a b = re (earlier xs) a b ∧
    im (earlier xs.reverse) a b = -im (earlier xs) a b := by
  rw [(complete _ _ _).1,(complete _ _ _).1,(complete _ _ _).2,(complete _ _ _).2]
  simp [moment, read_reverse, mirror]

/-- Two real components of the alternating product of complex rows. -/
def minor (p q : Couplet ι) (a b : ι) : ℤ :=
  (p.1 a*q.1 b - p.2 a*q.2 b - p.1 b*q.1 a + p.2 b*q.2 a)^2 +
  (p.1 a*q.2 b + p.2 a*q.1 b - p.1 b*q.2 a - p.2 b*q.1 a)^2

theorem one_minor (p q : Couplet ι) (a b : ι) :
    minor p q a b = real p a a * real q b b + real p b b * real q a a
    - 2*(real p a b * real q a b + imag p a b * imag q a b) := by
  unfold minor real imag
  ring

theorem one_row (p : Couplet ι) (qs : List (Couplet ι)) (a b : ι) :
    (qs.map (fun q => minor p q a b)).sum =
    real p a a * re qs b b + real p b b * re qs a a
    - 2*(real p a b * re qs a b + imag p a b * im qs a b) := by
  induction qs with
  | nil => simp [re,im]
  | cons q qs ih =>
    simp only [re,im,List.map_cons,List.sum_cons] at *
    rw [ih,one_minor]
    ring

theorem minors (ps qs : List (Couplet ι)) (a b : ι) :
    (ps.map (fun p => (qs.map (fun q => minor p q a b)).sum)).sum =
    re ps a a * re qs b b + re ps b b * re qs a a
    - 2*(re ps a b * re qs a b + im ps a b * im qs a b) := by
  induction ps with
  | nil => simp [re,im]
  | cons p ps ih =>
    simp only [re,im,List.map_cons,List.sum_cons] at *
    rw [ih,one_row]
    unfold re im
    ring

theorem bound (ps : List (Couplet ι)) (a b : ι) :
    re ps a b ^ 2 + im ps a b ^ 2 ≤ re ps a a * re ps b b := by
  have h : 0 ≤ (ps.map (fun p => (ps.map (fun q => minor p q a b)).sum)).sum := by
    apply List.sum_nonneg
    intro _ h
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
    apply List.sum_nonneg
    intro _ h
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp h
    unfold minor
    positivity
  rw [minors] at h
  nlinarith

/-- Area can only live in the part of a pair of channels not already
accounted for by their simultaneous contact. -/
theorem budget (xs : List (Row ι)) (a b : ι) :
    (read xs).area a b ^ 2 ≤
      (xs.length - 1 : ℤ)^2 * (moment xs a a * moment xs b b - moment xs a b ^ 2) := by
  have h := bound (earlier xs) a b
  rw [(complete _ _ _).1,(complete _ _ _).2,(complete _ _ _).1,(complete _ _ _).1] at h
  linarith

#print axioms complete
#print axioms conjugation
#print axioms budget
end Holonics.OrientedEnergy
