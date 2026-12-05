import Mathlib

/-!
# A state sum is cut along its wires: a region's terminals sum to its boundary, a displaced supply saves by it, and a tree's sum is held as one row a wire

[proved-standard] The source is the record of December 5
(`research/records/2026-12-05_A_SUM_OVER_EVERY_LABELING_IS_HELD_AS_ONE_ROW_A_WIRE_ON_A_TREE_OF_CONTACTS_A_GRID_HAS_NO_SHORT_SUM_AND_A_GAIN_ONCE_A_STEP_AGAINST_A_COST_ONCE_A_PAIR_STOPS_AT_THE_SQUARE_ROOT.md`,
§2 and §3), which reads OpenAI's *Paths, trees and grids separate Valiant's hierarchy* (November 24, 2026) on the
objects. A state sum places a table at every site and a label of `q` states on every wire; a labeling selects one entry
a site, and the sum runs over every labeling. The paper prices a tensor by where its wires end, and its lower bounds
rest on three elementary facts this module holds.

What is proved.

1. **A region's terminals sum to its boundary** (`terminal_eq_sum`, `terminal_sq`, `sum_terminal_sq`). Each wire has an
   axis of its own, its tail at `+1` and its head at `−1`. The ends a region `C` holds sum, on each axis, to `0` for a
   wire inside `C` or outside it and to `±1` for a wire that crosses, so the squared length of the sum is the number of
   crossing wires: `Σ_e a_C(e)² = |∂C|` (the paper's (3.3)). The integers suffice; no root is taken.
2. **A supply displaced toward its region's boundary saves by it** (`displaced_supply_saving`). With `s² = |∂C|`,
   `w` a wire's width, `e` the wires in all and `ρ` the width of the bridge a term needs across its cut, the
   displacement `λ = s/(4e)` changes the price by at most `−λ(ws − ρ) + ewλ²`, and for `ρ ≤ ws/2` that is at most
   `−ws²/(16e)`. Read from the other side (`bridge_exceeds_half`): where no placement may undercut the whole by more
   than a penalty `P < ws²/(16e)`, the bridge is wider than `ws/2`. This is the arithmetic of the paper's Lemma 3.2:
   a gain linear in the displacement against a cost quadratic in it.
3. **A tree's state sum is held as one row a wire** (`sum_weight`). On a binary tree of independent tables, the sum
   over every labeling of the wires below a site, for each state `a` of the wire above it, equals the row
   `held t a = Σ_(b, c) X a b c · held l b · held r c` computed from the two rows below. The labelings number
   `q ^ wires` (`card_labeling`); the rows cost `q³` products a site.
4. **The row is the whole of what the site above can read, and no less** (`held_congr_left`, `held_separates_left`).
   Two subtrees with one row are interchangeable under every table above; over a domain, two subtrees with different
   rows are told apart by some table above, where the sibling's row is not zero. The row is the quotient of the
   subtree sufficient for every future above it.

Limits. Nothing here is the paper's lower bound: the Euclidean price, its sum rule and its closedness are not stated,
so neither `VP ≠ VNP` nor any separation is proved or assumed. Statement 2 is the inequality between the numbers, with
the price's behaviour under displacement taken as its hypothesis in `bridge_exceeds_half`. Statement 3 is for binary
trees; a site of more wires is a composition of these.

The computational object is the helical pair interaction: a wire is a pair contact's shared label, a site's table its
constitution read at the contact, and a held row the face a part shows the part above it. Of the winding guide's six
general objects this touches faces and placement (terminals and supplies are placed), the tube (a row passed along a
wire) and the tower thread (the tree of parts); the helix, the pair and cell holonomy stay attached.

Consumers: atlas `receiver.region-terminals-sum-to-boundary`, `receiver.displaced-supply-saving`,
`holarchy.tree-sum-held-row`; the level's held state as an operand between levels (`docs/THE_LEVEL.md`).

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Holonics.Computation.StateSumCut

open Finset

/-! ## 1. A region's terminals sum to its boundary -/

section Boundary

variable {V E : Type*} [DecidableEq V]

/-- [proved-standard] The terminal sum of a region on a wire's own axis: the wire's tail stands at `+1` and its head
at `−1`, and the region holds the ends that lie in it. -/
def terminal (s t : E → V) (C : Finset V) (e : E) : ℤ :=
  (if s e ∈ C then 1 else 0) - (if t e ∈ C then 1 else 0)

/-- [proved-standard] **A region's terminal sum is the sum of its sites'.** -/
theorem terminal_eq_sum (s t : E → V) (C : Finset V) (e : E) :
    terminal s t C e = ∑ v ∈ C, terminal s t {v} e := by
  simp only [terminal, Finset.mem_singleton, Finset.sum_sub_distrib, Finset.sum_ite_eq]

/-- [proved-standard] **On one wire the terminal sum squares to one where the wire crosses the cut and to zero where
both ends lie on one side:** the two ends of a wire inside the region cancel. -/
theorem terminal_sq (s t : E → V) (C : Finset V) (e : E) :
    terminal s t C e ^ 2 = if (s e ∈ C ∧ t e ∉ C) ∨ (s e ∉ C ∧ t e ∈ C) then 1 else 0 := by
  unfold terminal
  by_cases hs : s e ∈ C <;> by_cases ht : t e ∈ C <;> simp [hs, ht]

/-- [proved-standard] **The squared length of a region's terminal sum is the number of wires that cross its cut**
(the paper's (3.3)). -/
theorem sum_terminal_sq [Fintype E] (s t : E → V) (C : Finset V) :
    ∑ e, terminal s t C e ^ 2 =
      ((univ.filter fun e => (s e ∈ C ∧ t e ∉ C) ∨ (s e ∉ C ∧ t e ∈ C)).card : ℤ) := by
  simp only [terminal_sq, Finset.sum_boole]

end Boundary

/-! ## 2. A displaced supply saves by the boundary -/

section Saving

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- [proved-standard] **A supply displaced by `s/(4e)` toward its region's boundary lowers the price by at least
`ws²/(16e)`** when the bridge across the cut is no wider than `ws/2`. Here `s² = |∂C|`, `w` is a wire's width and `e`
the number of wires. -/
theorem displaced_supply_saving {w e s ρ : K} (he : 0 < e) (hs : 0 ≤ s) (hρ : ρ ≤ w * s / 2) :
    -(s / (4 * e)) * (w * s - ρ) + e * w * (s / (4 * e)) ^ 2 ≤ -(w * s ^ 2 / (16 * e)) := by
  have hlam : 0 ≤ s / (4 * e) := div_nonneg hs (by positivity)
  have h1 : s / (4 * e) * (w * s / 2) ≤ s / (4 * e) * (w * s - ρ) :=
    mul_le_mul_of_nonneg_left (by linarith) hlam
  have e1 : s / (4 * e) * (w * s / 2) = w * s ^ 2 / (8 * e) := by
    field_simp
    ring
  have e2 : e * w * (s / (4 * e)) ^ 2 = w * s ^ 2 / (16 * e) := by
    field_simp
    ring
  have e3 : w * s ^ 2 / (8 * e) = 2 * (w * s ^ 2 / (16 * e)) := by
    field_simp
    ring
  rw [e1, e3] at h1
  rw [e2]
  linarith

/-- [proved-standard] **Where no placement undercuts the whole by more than `P < ws²/(16e)`, the bridge is wider than
`ws/2`.** The hypothesis `hno` is the price's lower bound at the displaced placement, the sum's penalty `P` counted. -/
theorem bridge_exceeds_half {w e s ρ P : K} (he : 0 < e) (hs : 0 ≤ s)
    (hP : P < w * s ^ 2 / (16 * e))
    (hno : -P ≤ -(s / (4 * e)) * (w * s - ρ) + e * w * (s / (4 * e)) ^ 2) :
    w * s / 2 < ρ := by
  by_contra h
  have := displaced_supply_saving (w := w) he hs (not_lt.mp h)
  linarith

end Saving

/-! ## 3. A tree's state sum is held as one row a wire -/

/-- A binary tree of independent tables with `q` states on every wire: a leaf holds a row over the wire above it, an
inner site a table over the wire above it and its two wires below. -/
inductive TableTree (q : ℕ) (R : Type) : Type
  | leaf : (Fin q → R) → TableTree q R
  | node : (Fin q → Fin q → Fin q → R) → TableTree q R → TableTree q R → TableTree q R

namespace TableTree

variable {q : ℕ} {R : Type}

/-- The labelings of the wires below a tree's top site: a state for each wire below, and a labeling below each. -/
def Labeling : TableTree q R → Type
  | leaf _ => Unit
  | node _ l r => (Fin q × Labeling l) × (Fin q × Labeling r)

/-- The labelings of a tree are finitely many. -/
instance instFintypeLabeling : (t : TableTree q R) → Fintype (Labeling t)
  | leaf _ => inferInstanceAs (Fintype Unit)
  | node _ l r =>
      haveI := instFintypeLabeling l
      haveI := instFintypeLabeling r
      inferInstanceAs (Fintype ((Fin q × Labeling l) × (Fin q × Labeling r)))

/-- The number of wires below a tree's top site. -/
def wires : TableTree q R → ℕ
  | leaf _ => 0
  | node _ l r => 2 + wires l + wires r

/-- [proved-standard] **The labelings number `q ^ wires`.** -/
theorem card_labeling : ∀ t : TableTree q R, Fintype.card (Labeling t) = q ^ wires t
  | leaf _ => by
      show Fintype.card Unit = q ^ 0
      simp
  | node _ l r => by
      show Fintype.card ((Fin q × Labeling l) × (Fin q × Labeling r)) = q ^ (2 + wires l + wires r)
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, card_labeling l,
        card_labeling r]
      ring

/-- [proved-standard] A sum over the labelings below an inner site is a sum over the two wires below and the labelings
below each. -/
theorem sum_labeling_node (X : Fin q → Fin q → Fin q → R) (l r : TableTree q R) {M : Type*} [AddCommMonoid M]
    (f : Labeling (node X l r) → M) :
    (∑ lab : Labeling (node X l r), f lab) =
      ∑ b : Fin q, ∑ u : Labeling l, ∑ c : Fin q, ∑ v : Labeling r, f ((b, u), (c, v)) := by
  have h : ∀ g : (Fin q × Labeling l) × (Fin q × Labeling r) → M,
      (∑ lab, g lab) = ∑ b : Fin q, ∑ u : Labeling l, ∑ c : Fin q, ∑ v : Labeling r, g ((b, u), (c, v)) := by
    intro g
    simp only [Fintype.sum_prod_type]
  exact h f

variable [CommSemiring R]

/-- The weight of a labeling under the state `a` of the wire above: the product of the entries it selects. -/
def weight : (t : TableTree q R) → Fin q → Labeling t → R
  | leaf x, a, _ => x a
  | node X l r, a, ((b, u), (c, v)) => X a b c * weight l b u * weight r c v

/-- The held row of a tree: for each state of the wire above, one number, computed from the two rows below. -/
def held : TableTree q R → Fin q → R
  | leaf x, a => x a
  | node X l r, a => ∑ b, ∑ c, X a b c * held l b * held r c

/-- [proved-standard] **The sum over every labeling is the held row.** -/
theorem sum_weight : ∀ (t : TableTree q R) (a : Fin q), ∑ lab : Labeling t, weight t a lab = held t a
  | leaf x, a => by
      show ∑ _lab : Unit, x a = x a
      simp
  | node X l r, a => by
      have hl := sum_weight l
      have hr := sum_weight r
      rw [sum_labeling_node X l r (fun lab => weight (node X l r) a lab)]
      show (∑ b : Fin q, ∑ u : Labeling l, ∑ c : Fin q, ∑ v : Labeling r,
          X a b c * weight l b u * weight r c v) = ∑ b, ∑ c, X a b c * held l b * held r c
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      calc ∑ u : Labeling l, ∑ v : Labeling r, X a b c * weight l b u * weight r c v
          = ∑ u : Labeling l, X a b c * weight l b u * ∑ v : Labeling r, weight r c v := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]
        _ = (∑ u : Labeling l, X a b c * weight l b u) * ∑ v : Labeling r, weight r c v := by
            rw [Finset.sum_mul]
        _ = X a b c * (∑ u : Labeling l, weight l b u) * ∑ v : Labeling r, weight r c v := by
            rw [← Finset.mul_sum]
        _ = X a b c * held l b * held r c := by rw [hl b, hr c]

/-- [proved-standard] **Two subtrees with one row are interchangeable under every table above.** -/
theorem held_congr_left (X : Fin q → Fin q → Fin q → R) {l l' : TableTree q R} (r : TableTree q R)
    (h : held l = held l') : held (node X l r) = held (node X l' r) := by
  funext a
  simp only [held, h]

end TableTree

namespace TableTree

variable {q : ℕ} {R : Type} [CommRing R] [IsDomain R]

/-- [proved-standard] **Two subtrees with different rows are told apart by some table above**, where the sibling's
row is not zero: the row is the least a subtree can show and lose nothing the site above can read. -/
theorem held_separates_left {l l' r : TableTree q R} (h : held l ≠ held l') (hr : held r ≠ 0) :
    ∃ X : Fin q → Fin q → Fin q → R, held (node X l r) ≠ held (node X l' r) := by
  classical
  obtain ⟨b, hb⟩ := Function.ne_iff.mp h
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hr
  have hc' : held r c ≠ 0 := by simpa using hc
  refine ⟨fun _ b' c' => if b' = b ∧ c' = c then 1 else 0, fun heq => ?_⟩
  have hval : ∀ t : TableTree q R, ∀ a : Fin q,
      held (node (fun _ b' c' => if b' = b ∧ c' = c then 1 else 0) t r) a = held t b * held r c := by
    intro t a
    simp only [held]
    rw [Finset.sum_eq_single b, Finset.sum_eq_single c]
    · simp
    · intro c' _ hc'; simp [hc']
    · intro hc''; exact absurd (Finset.mem_univ c) hc''
    · intro b' _ hb'
      refine Finset.sum_eq_zero fun c' _ => ?_
      simp [hb']
    · intro hb''; exact absurd (Finset.mem_univ b) hb''
  -- a tree with no state on its wires has no row to compare; `b` exists, so some state does
  have ha := congrFun heq b
  rw [hval l b, hval l' b] at ha
  exact hb (mul_right_cancel₀ hc' ha)

end TableTree

end Holonics.Computation.StateSumCut
