import Holonics.Foundation.TransportWord
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# What a second ordered contact retains

The integer passage in `src/transport`. A join carries an exterior product across its cut.
It admits both a coarse receiver and a receiver pointed at a particular occurrence.
The first is provably insufficient for a return address. The second recovers the entire
following census without dividing an odd number by two.

The contrast of a finite rectangle is the numerator used before a path is read. Its kernel
is exactly the independent shifts of the two axes, even over integers.
-/

namespace Holonics.OrderedContact

open Holonics.Foundation.Chronology

variable {ι : Type*}

@[ext] structure Passage (ι : Type*) where
  mass : ι → ℤ
  area : ι → ι → ℤ

def one : Passage ι := ⟨fun _ => 0, fun _ _ => 0⟩
def atom (x : ι → ℤ) : Passage ι := ⟨x, fun _ _ => 0⟩

def join (p q : Passage ι) : Passage ι where
  mass i := p.mass i + q.mass i
  area i j := p.area i j + q.area i j + (p.mass i * q.mass j - p.mass j * q.mass i)

@[simp] theorem join_one (p : Passage ι) : join p one = p := by
  ext <;> simp [join, one]

@[simp] theorem one_join (p : Passage ι) : join one p = p := by
  ext <;> simp [join, one]

theorem join_assoc (p q r : Passage ι) : join (join p q) r = join p (join q r) := by
  ext <;> simp only [join] <;> ring

/-- Right-to-left application of the framework's generators prepends the earlier step. -/
def read (w : List (ι → ℤ)) : Passage ι :=
  transportWord (fun x => join (atom x)) w one

@[simp] theorem read_cons (x : ι → ℤ) (w : List (ι → ℤ)) :
    read (x :: w) = join (atom x) (read w) := rfl

@[simp] theorem read_nil : read ([] : List (ι → ℤ)) = one := rfl

/-- Arbitrary cuts and any parenthesisation give the same exact integer state. -/
theorem read_append (v w : List (ι → ℤ)) :
    read (v ++ w) = join (read v) (read w) := by
  induction v with
  | nil => simp
  | cons x v ih => simp [ih, join_assoc]

/-- Running the same events in reverse order preserves mass and reverses handedness. -/
def mirror (p : Passage ι) : Passage ι :=
  ⟨p.mass, fun i j => -p.area i j⟩

theorem read_reverse (w : List (ι → ℤ)) : read w.reverse = mirror (read w) := by
  induction w with
  | nil => ext <;> simp [one, mirror]
  | cons x w ih =>
    rw [List.reverse_cons, read_append, ih, read_cons, read_cons, read_nil, join_one]
    ext <;> simp only [atom, mirror, join] <;> ring

/-- Orientation alone cannot implement last-in first-out. The collision is independent of
the two symbols' encodings, and persists with any common continuation. -/
theorem nested_collision (a b : ι → ℤ) (w : List (ι → ℤ)) :
    read ([a,b,b,a] ++ w) = read ([b,a,a,b] ++ w) := by
  have h : read [a,b,b,a] = read [b,a,a,b] := by
    ext <;> simp only [read_cons, read_nil, one, atom, join] <;> ring
  rw [read_append, read_append, h]

/-- Reserve coordinate u for one occurrence only. Its row is the directed census used
in `live.c`. The original label can be carried at another coordinate of x. -/
theorem pointed_row (p q : Passage ι) (x : ι → ℤ) (u j : ι)
    (hp : p.mass u = 0) (hq : q.mass u = 0) (ha : p.area u j = 0)
    (hb : q.area u j = 0) (hx : x u = 1) :
    (join (join p (atom x)) q).area u j = q.mass j - p.mass j := by
  simp only [join, atom, ha, hb, hp, hq, hx]
  ring

theorem suffix_twice (p q : Passage ι) (x : ι → ℤ) (u j : ι)
    (hp : p.mass u = 0) (hq : q.mass u = 0) (ha : p.area u j = 0)
    (hb : q.area u j = 0) (hx : x u = 1) :
    let r := join (join p (atom x)) q
    r.mass j - x j + r.area u j = 2 * q.mass j := by
  dsimp only
  rw [pointed_row p q x u j hp hq ha hb hx]
  simp only [join, atom]
  ring

/-! ## The contrast of the two receivers -/

variable {T D : Type*} [Fintype T] [Fintype D]

def contrast (x : T → D → ℤ) (i : T) (j : D) : ℤ :=
  ∑ k : T, ∑ l : D, (x i j - x i l - x k j + x k l)

/-- This form needs only row, column and total sums, as in the implementation. -/
theorem contrast_fast (x : T → D → ℤ) (i : T) (j : D) :
    contrast x i j = Fintype.card T * (Fintype.card D * x i j - ∑ l, x i l)
      - Fintype.card D * (∑ k, x k j) + ∑ k, ∑ l, x k l := by
  simp [contrast, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, mul_sub]

theorem shift_invariant (x : T → D → ℤ) (a : T → ℤ) (b : D → ℤ) :
    contrast (fun i j => x i j + a i + b j) = contrast x := by
  funext i j
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- No other integer signal is lost before taking areas and releasing precision. -/
theorem contrast_kernel [Nonempty T] [Nonempty D] (x : T → D → ℤ) :
    contrast x = 0 ↔ ∃ a : T → ℤ, ∃ b : D → ℤ, ∀ i j, x i j = a i + b j := by
  constructor
  · intro h
    obtain ⟨k⟩ := ‹Nonempty T›
    obtain ⟨l⟩ := ‹Nonempty D›
    refine ⟨fun i => x i l, fun j => x k j - x k l, ?_⟩
    intro i j
    have hn : (Fintype.card T : ℤ) * Fintype.card D ≠ 0 :=
      mul_ne_zero (by exact_mod_cast Fintype.card_ne_zero) (by exact_mod_cast Fintype.card_ne_zero)
    apply mul_left_cancel₀ hn
    apply sub_eq_zero.mp
    calc
      _ = contrast x i j - contrast x i l - contrast x k j + contrast x k l := by
        simp only [contrast_fast]
        ring
      _ = 0 := by simp [h]
  · rintro ⟨a, b, h⟩
    have e : x = fun i j => (0 : ℤ) + a i + b j := by funext i j; simp [h]
    rw [e, shift_invariant]
    funext i j
    simp [contrast]

/-! ## The return that follows a wrong prediction -/

/-- One unit of response travels to the clamped port for each unit taken from its rival.
The least deposit that covers a nonnegative shortfall `d` must survive both divisions.
This statement concerns the chosen pair only. Another rival can pass them. -/
def deposit (d scale self : ℕ) : ℕ :=
  ((d+1)/2 * scale + self - 1) / self

theorem least_deposit {scale self : ℕ} (hs : 0 < scale) (hk : 0 < self) (d m : ℕ) :
    deposit d scale self ≤ m ↔ d ≤ 2 * (m*self / scale) := by
  unfold deposit
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hk, Nat.succ_mul]
  have g : (d+1)/2 ≤ m*self / scale ↔ (d+1)/2 * scale ≤ m*self :=
    Nat.le_div_iff_mul_le hs
  omega

/-! ## Remembering a return beyond a second contact -/

/-- The outside receiver sees an occurrence, a departure or a return. A departure
preserves the state at its cut. A matching return restores that state, including its
earlier suspended passages. The assignment of letters to these actions is a hypothesis. -/
inductive Event (ι α : Type*)
  | stay (x : α)
  | leave (i : ι)
  | back (i : ι)

variable {α : Type*} [DecidableEq ι]

structure State (ι α : Type*) where
  here : List α
  below : List (ι × List α)

def act (s : State ι α) : Event ι α → State ι α
  | .stay x => {s with here := x :: s.here}
  | .leave i => ⟨[], (i, s.here) :: s.below⟩
  | .back i => match s.below with
    | (j, prev) :: rest => if i = j then ⟨prev, rest⟩ else s
    | [] => s

/-- A passage without a return across its own cut. Interior symbols are unrestricted.
Its last two constructors admit any finite number of nested and successive excursions. -/
inductive Interior : List (Event ι α) → Prop
  | nil : Interior []
  | step {w} (x : α) : Interior w → Interior (.stay x :: w)
  | nest {v w} (i : ι) : Interior v → Interior w →
      Interior (.leave i :: (v ++ .back i :: w))

theorem interior_preserves {w : List (Event ι α)} (h : Interior w) (s : State ι α) :
    (w.foldl act s).below = s.below := by
  induction h generalizing s with
  | nil => rfl
  | step x _ ih => exact ih (act s (.stay x))
  | nest i _ _ inner rest =>
    simp only [List.foldl_cons, List.foldl_append, rest]
    simp [act, inner]

/-- Once the pair identification is right, the outside receiver is exactly unchanged
by the interruption, independently of the learned covector and the depth. -/
theorem restored {w : List (Event ι α)} (h : Interior w) (i : ι) (s : State ι α) :
    (Event.leave i :: (w ++ [.back i])).foldl act s = s := by
  simp only [List.foldl_cons, List.foldl_append, List.foldl_nil]
  simp [act, interior_preserves h]

/-! ## A bound on individual contacts does not bound coherent feedback

A sixteen-port, zero-diagonal example for the proposed lateral cap. In units of 1/8
every off-diagonal magnitude is one. The polarity vector is an eigenvector.
The integer witness uses the same gain on a diode-compatible ray. -/

def lateral (s : Fin 16 → ℤ) (i j : Fin 16) : ℤ :=
  if i = j then 0 else s i * s j

theorem coherent_gain (s : Fin 16 → ℤ) (unit : ∀ j, s j * s j = 1) (i : Fin 16) :
    ∑ j, lateral s i j * s j = 15 * s i := by
  have h (j) : lateral s i j * s j = s i - if j = i then s i else 0 := by
    by_cases e : j = i
    · simp [e, lateral]
    · simp [lateral, Ne.symm e, e, mul_assoc, unit j]
  simp_rw [h]
  simp [Finset.sum_sub_distrib]
  ring

/-- On the allowed ray up to saturation the target is at least the current magnitude.
The shift toward zero in a half step is therefore natural division. -/
def halfStep (m : ℕ) : ℕ := m + (min 4096 (15 * 512 * m / 4096) - m) / 2

theorem coherent_counterexample :
    halfStep 0 = 0 ∧ halfStep 8 = 11 ∧ halfStep 4096 = 4096 := by decide

#print axioms coherent_gain
#print axioms least_deposit
#print axioms restored
#print axioms read_append
#print axioms pointed_row
#print axioms nested_collision
#print axioms contrast_kernel

end Holonics.OrderedContact
