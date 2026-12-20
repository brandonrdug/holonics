import Mathlib.Tactic

/-!
# Which parts of a teaching turn can meet?

Place k holds the bytes from floor(kN/M) to floor((k+1)N/M),
excluding the latter. A mark m separates a request and reply.
Only the place containing the last request byte can retain pairs.

For two ordered sources, the number taken from each determines the
byte offset independently of the past interleaving. An excluded join
also needs to know which source came last. Reduce the search to the
best reachable score at each such state, including negative scores
and states that cannot be reached.
-/

namespace Holonics.Placement
open Finset

def place (N M m : ℕ) := (m*M-1)/N
def edge (N M i : ℕ) := i*N/M

theorem address {N M m : ℕ} (hm : 0 < m) (he : m ≤ N) (hp : 0 < M) :
    let i := place N M m
    i < M ∧ edge N M i < m ∧ m ≤ edge N M (i+1) := by
  intro i
  have hn : 0 < N := by omega
  have p : 0 < m*M := by positivity
  have lo : i*N ≤ m*M-1 := Nat.div_mul_le_self _ _
  have hi : m*M-1 < (i+1)*N := (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self i)
  have mN := Nat.mul_le_mul_right M he
  rw [Nat.mul_comm N M] at mN
  exact ⟨(Nat.div_lt_iff_lt_mul hn).mpr (by omega),
    (Nat.div_lt_iff_lt_mul hp).mpr (by omega),
    (Nat.le_div_iff_mul_le hp).mpr (by omega)⟩

def pairs (p q m a b : ℕ) :=
  (Ico (m-p) m ∩ Ico a b) ×ˢ (Ico m (m+q) ∩ Ico a b)

theorem area {p q m a b : ℕ} (hp : p ≤ m) (left : a < m) (right : m ≤ b) :
    (pairs p q m a b).card = min p (m-a) * min q (b-m) := by
  have f : Ico (m-p) m ∩ Ico a b = Ico (max (m-p) a) m := by
    ext; simp only [mem_inter,mem_Ico]; omega
  have g : Ico m (m+q) ∩ Ico a b = Ico m (min (m+q) b) := by
    ext; simp only [mem_inter,mem_Ico]; omega
  rw [pairs,card_product,f,g,Nat.card_Ico,Nat.card_Ico]
  congr 1 <;> omega

theorem elsewhere {N M m : ℕ} (hm : 0 < m) (he : m ≤ N) (hp : 0 < M)
    (p q j : ℕ) (hj : j ≠ place N M m) :
    pairs p q m (edge N M j) (edge N M (j+1)) = ∅ := by
  have pos := address hm he hp
  have mono : Monotone (edge N M) :=
    fun _ _ h => Nat.div_le_div_right (Nat.mul_le_mul_right _ h)
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨u,v⟩ pair
  simp only [pairs,mem_product,mem_inter,mem_Ico] at pair
  rcases lt_or_gt_of_ne hj with le|gt
  · have a := mono (show j+1 ≤ place N M m from le)
    omega
  · have a := mono (show place N M m+1 ≤ j from gt)
    omega

def scalar (limit area swaps : ℕ) : ℤ := (limit+1 : ℤ) * area - swaps

/-- A lexicographic comparison of area and distance to the original
order has an additive score. The program never forms this product. -/
theorem compare {limit v w s t : ℕ} (hs : s ≤ limit) (ht : t ≤ limit) :
    scalar limit v s < scalar limit w t ↔ v < w ∨ (v=w ∧ t<s) := by
  unfold scalar
  rcases lt_trichotomy v w with le|e|gt
  · have a := Nat.mul_le_mul_left limit (show v+1 ≤ w from le)
    zify at a
    exact iff_of_true (by linarith) (.inl le)
  · subst v; simp
  · have a := Nat.mul_le_mul_left limit (show w+1 ≤ v from gt)
    zify at a
    exact iff_of_false (by linarith) (by omega)

inductive Last where
  | start | first | second
  deriving DecidableEq

open Last

/-- The field at (i,j) is evaluated after i and j records. It knows
both candidate predecessor identities. A forbidden edge has no score. -/
structure Grid where
  a : ℕ → ℕ → Last → Option ℤ
  b : ℕ → ℕ → Last → Option ℤ

inductive Path (g : Grid) : ℕ → ℕ → Last → ℤ → Prop
  | nil : Path g 0 0 start 0
  | takeA {i j h x y} : Path g i j h x → g.a i j h = some y → Path g (i+1) j first (x+y)
  | takeB {i j h x y} : Path g i j h x → g.b i j h = some y → Path g i (j+1) second (x+y)

def better : Option ℤ → Option ℤ → Option ℤ
  | none, y => y
  | x, none => x
  | some x, some y => some (max x y)

def extend (fromHere step : Option ℤ) : Option ℤ := do
  let x ← fromHere
  let y ← step
  return x+y

def best (v : Last → Option ℤ) := better (v start) (better (v first) (v second))

def value (g : Grid) (i j : ℕ) (k : Last) : Option ℤ :=
  match k,i,j with
  | start,0,0 => some 0
  | first,m+1,n => best (fun h => extend (value g m n h) (g.a m n h))
  | second,m,n+1 => best (fun h => extend (value g m n h) (g.b m n h))
  | _,_,_ => none
termination_by i+j

def Wins (P : ℤ → Prop) : Option ℤ → Prop
  | none => ∀ x, ¬P x
  | some x => P x ∧ ∀ y, P y → y ≤ x

theorem choose {P Q : ℤ → Prop} {a b : Option ℤ} (ha : Wins P a) (hb : Wins Q b) :
    Wins (fun x => P x ∨ Q x) (better a b) := by
  cases a <;> cases b <;> simp only [Wins,better] at *
  · exact fun x e => e.elim (ha x) (hb x)
  · exact ⟨.inr hb.1,fun y e => e.elim (fun h => (ha y h).elim) (hb.2 y)⟩
  · exact ⟨.inl ha.1,fun y e => e.elim (ha.2 y) (fun h => (hb y h).elim)⟩
  · rename_i a b
    constructor
    · rcases le_total a b with h|h
      · rw [max_eq_right h];exact .inr hb.1
      · rw [max_eq_left h];exact .inl ha.1
    · exact fun y e => e.elim (fun h => le_max_of_le_left (ha.2 y h))
        (fun h => le_max_of_le_right (hb.2 y h))

theorem collect {P : Last → ℤ → Prop} {v : Last → Option ℤ}
    (h : ∀ k, Wins (P k) (v k)) : Wins (fun x => ∃ k, P k x) (best v) := by
  have eq : (fun x => ∃ k, P k x) = (fun x => P start x ∨ P first x ∨ P second x) := by
    funext x; apply propext
    constructor
    · rintro ⟨k,hk⟩; cases k <;> simp [hk]
    · rintro (a|b|c)
      · exact ⟨_,a⟩
      · exact ⟨_,b⟩
      · exact ⟨_,c⟩
  rw [eq]
  exact choose (h start) (choose (h first) (h second))

theorem advance {P : ℤ → Prop} {a : Option ℤ} (ha : Wins P a) (e : Option ℤ) :
    Wins (fun z => ∃ x y, P x ∧ e = some y ∧ z = x+y) (extend a e) := by
  cases e with
  | none => cases a <;> simp [Wins,extend]
  | some y =>
    cases a with
    | none =>
      rintro _ ⟨x,_,px,_⟩
      exact ha x px
    | some x =>
      change P x ∧ ∀ z, P z → z ≤ x at ha
      refine ⟨⟨x,y,ha.1,rfl,rfl⟩,?_⟩
      rintro _ ⟨z,w,pz,h,rfl⟩
      have he := Option.some.inj h
      have hz := ha.2 z pz
      omega

theorem optimal (g : Grid) (i j : ℕ) (k : Last) : Wins (Path g i j k) (value g i j k) := by
  cases k with
  | start =>
    cases i <;> cases j <;> simp only [value,Wins]
    · exact ⟨.nil,by intro _ h; cases h; exact le_rfl⟩
    all_goals intro _ h; cases h
  | first =>
    cases i with
    | zero => simp only [value,Wins]; intro _ h; cases h
    | succ i =>
      have eq : Path g (i+1) j first =
          fun z => ∃ h x y, Path g i j h x ∧ g.a i j h = some y ∧ z = x+y := by
        funext z
        apply propext
        constructor
        · intro p
          cases p with
          | takeA a b => exact ⟨_,_,_,a,b,rfl⟩
        · rintro ⟨_,_,_,a,b,rfl⟩; exact .takeA a b
      rw [eq,value]
      exact collect (fun h => advance (optimal g i j h) _)
  | second =>
    cases j with
    | zero => simp only [value,Wins]; intro _ h; cases h
    | succ j =>
      have eq : Path g i (j+1) second =
          fun z => ∃ h x y, Path g i j h x ∧ g.b i j h = some y ∧ z = x+y := by
        funext z
        apply propext
        constructor
        · intro p
          cases p with
          | takeB a b => exact ⟨_,_,_,a,b,rfl⟩
        · rintro ⟨_,_,_,a,b,rfl⟩; exact .takeB a b
      rw [eq,value]
      exact collect (fun h => advance (optimal g i j h) _)
termination_by i+j

theorem result (g : Grid) (i j : ℕ) :
    Wins (fun z => ∃ k, Path g i j k z) (best (value g i j)) :=
  collect (optimal g i j)

/-! ### The part of a score that can change a choice

Subtract an arbitrary vertex potential. On an allowed path it telescopes.
This works even with predecessor-dependent exclusions. If costs themselves
are independent of the previous source, strip off first the cost of all A,
then all B. What remains on each A edge is the sum of the elementary swap
differences below it. This reference path may itself be forbidden.
-/

def shift (d : ℕ → ℕ → ℤ) (g : Grid) : Grid where
  a i j k := (g.a i j k).map (fun z => z + d i j - d (i+1) j)
  b i j k := (g.b i j k).map (fun z => z + d i j - d i (j+1))

theorem telescope {g : Grid} {i j k z} (d : ℕ → ℕ → ℤ) (p : Path g i j k z) :
    Path (shift d g) i j k (z + d 0 0 - d i j) := by
  induction p with
  | nil => simpa using (Path.nil (g := shift d g))
  | @takeA i j h x y _ hy ih =>
    rw [show x+y+d 0 0-d (i+1) j = x+d 0 0-d i j+(y+d i j-d (i+1) j) by ring]
    exact .takeA ih (by simp [shift,hy])
  | @takeB i j h x y _ hy ih =>
    rw [show x+y+d 0 0-d i (j+1) = x+d 0 0-d i j+(y+d i j-d i (j+1)) by ring]
    exact .takeB ih (by simp [shift,hy])

theorem equivalent {g : Grid} {i j k z} (d : ℕ → ℕ → ℤ) :
    Path (shift d g) i j k (z + d 0 0 - d i j) ↔ Path g i j k z := by
  have inv : shift (-d) (shift d g) = g := by
    cases g with
    | mk a b =>
      simp only [shift, Grid.mk.injEq]
      constructor
      · funext x y h; cases a x y h <;> simp; ring
      · funext x y h; cases b x y h <;> simp; ring
  refine ⟨fun h => ?_,telescope d⟩
  have q := telescope (-d) h
  rw [inv,show z + d 0 0 - d i j + (-d) 0 0 - (-d) i j = z by simp; ring] at q
  exact q

abbrev Field := ℕ → ℕ → ℤ
abbrev Allow := ℕ → ℕ → Last → Bool

def weigh (a b : Field) (u v : Allow) : Grid where
  a i j k := if u i j k then some (a i j) else none
  b i j k := if v i j k then some (b i j) else none

def base (a b : Field) (i j : ℕ) :=
  (∑ s ∈ range i, a s 0) + ∑ t ∈ range j, b i t

/-- B before A, less A before B. -/
def curl (a b : Field) (i j : ℕ) :=
  b i j + a i (j+1) - a i j - b (i+1) j

def strip (a b : Field) (i j : ℕ) := ∑ t ∈ range j, curl a b i t

theorem reduced (a b : Field) (u v : Allow) :
    shift (base a b) (weigh a b u v) = weigh (strip a b) 0 u v := by
  have h (i j : ℕ) : a i j + base a b i j - base a b (i+1) j = strip a b i j := by
    induction j with
    | zero => simp [strip,base,sum_range_succ]; ring
    | succ j =>
      unfold base strip at *
      rw [sum_range_succ _ j,sum_range_succ _ j,sum_range_succ _ j]
      unfold curl at *
      linarith
  simp only [shift,weigh,Grid.mk.injEq]
  constructor
  · funext i j k; cases hu : u i j k <;> simp [h]
  · funext i j k; cases hv : v i j k <;> simp [base,sum_range_succ]; ring

theorem squareSum (a b : Field) (u v : Allow) (i j : ℕ) (k : Last) (z : ℤ) :
    Path (weigh a b u v) i j k z ↔
      Path (weigh (strip a b) 0 u v) i j k (z - base a b i j) := by
  simpa only [reduced,show base a b 0 0 = 0 by simp [base],add_zero] using
    (equivalent (g := weigh a b u v) (i := i) (j := j) (k := k) (z := z) (base a b)).symm

#print axioms address
#print axioms area
#print axioms elsewhere
#print axioms compare
#print axioms result
#print axioms squareSum
end Holonics.Placement
