import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic
import HolonicsResearch.HNN.LoopPacking
import HolonicsResearch.Foundation.Play
import HolonicsResearch.Computation.InversionCascade

/-!
# Subgroup-Chain Holonomy, Commutator Descent, and Play-Wiggle Curvature

Closes the Cayley / God's Algorithm / Protein-Folding / Frustration / Play formal seam identified
across `FiniteKey`, `LoopPacking`, `GroupKeys`, `Play`, and `InversionCascade`:

1. **Thistlethwaite / Subgroup-Chain Volume & Staged-Diameter Collapse (`subgroupChain_card_eq_prod_index`, `staged_word_length_le_sum`):**
   - For any finite descending subgroup chain `H 0 ≥ H 1 ≥ … ≥ H r` (`H 0 = ⊤`, `H r = ⊥`), the
     group volume factors exactly as `Nat.card G = ∏ i < r, (H (i + 1)).relIndex (H i)` (iterating
     `FiniteKey.landmark_divides_volume` along a chain).
   - Factoring a Cayley move sequence across `r` coset-reduction stages with per-stage diameters
     `d i` bounds total move length by the **sum** `∑ i < r, d i` (which by
     `InversionCascade.additive_cascade_le_product` stays exponentially below the product volume
     `∏ i < r, d i`).
2. **Exact-Sequence Quotient–Fibre Holonomy & Frustration Split (`quotient_holds_of_holds`, `quotient_broken_le_total_broken`, `quotient_key_iff_holonomy_mem_ker`, `global_key_implies_base_and_fibre`):**
   - For any group homomorphism `q : G →* Q` and contact complex `Γ : Contacts V E` with edge
     connection `g : E → G`:
     - Any edge held in `G` is held in `Q` (`quotient_holds_of_holds`), so the count of contacts
       broken by `x : V → G` is **always at least** the count broken by `q ∘ x` in the quotient
       `Q` (`quotient_broken_le_total_broken`) — the exact lower-bound principle behind Rubik
       quotient heuristics, protein coarse-graining, and local-to-global obstructions!
     - `hol (q ∘ g) ws = q (hol g ws)` (`hol_map`): pushing a closed loop's holonomy to `Q` is
       homomorphic, so `q ∘ g` has trivial holonomy on a loop iff `hol g ws ∈ q.ker`.
     - **Commutator Descent (`commutator_mem_ker_of_comm_quotient`, `conjugate_mem_ker`):** Whenever
       the quotient `Q` is abelian (`CommGroup Q`), every commutator `a * b * a⁻¹ * b⁻¹` lands
       strictly inside `q.ker` (`q (a * b * a⁻¹ * b⁻¹) = 1`), and `q.ker` is conjugation-invariant:
       commutators and conjugates act as **higher-layer joints** that move internal fibre states
       without disturbing any settled quotient invariant!
3. **Play-Wiggle ↔ Non-Commuting Curvature Bridge (`heisenberg_commutator_eq_area`, `play_joint_wiggle_isolates_heisenberg_commutator`):**
   - Defines the discrete Heisenberg group `Heis R` (`(x, y, z) * (x', y', z') = (x + x', y + y', z + z' + x * y')`).
   - Proves the exact commutator identity `[exp(s, 0), exp(0, r)] = (0, 0, s * r)` (zero along
     single-axis probes `(s, 0)` or `(0, r)`, nonzero signed area `s * r` around the closed loop!).
   - Directly links `Play.joint_probe_reads_weave` to the Heisenberg commutator area: the balanced
     4-corner play wiggle `(±s, ±r)` reads `4 * s² * r²` times the non-commuting weave `B` while
     single-axis slopes read `0`!

No `sorry`, no custom axioms, no `native_decide`.
-/

set_option autoImplicit false

namespace Holonics.Geometry.SubgroupChainHolonomy

open Finset
open Holonics.Geometry.Frustration
open Holonics.HNN.GroupKeys
open Holonics.HNN.LoopPacking
open Holonics.Play
open Holonics.Computation.InversionCascade

/-! ## Section 1. Subgroup-Chain Volume Factorization & Staged Cayley Diameter Collapse -/

section SubgroupChain

variable {G : Type*} [Group G]

/-- **Subgroup-Chain Volume Factorization (`subgroupChain_relIndex_prod`):**
Along any descending chain of subgroups `H 0 ≥ H 1 ≥ … ≥ H r`, the relative index from `H 0` down
to `H r` equals the product of step indices `∏ i < r, (H (i + 1)).relIndex (H i)`. -/
theorem subgroupChain_relIndex_prod (H : ℕ → Subgroup G)
    (hdesc : ∀ i, H (i + 1) ≤ H i) :
    ∀ r : ℕ, (H r).relIndex (H 0) = ∏ i ∈ range r, (H (i + 1)).relIndex (H i)
  | 0 => by simp
  | r + 1 => by
      have hle : H r ≤ H 0 := by
        induction r with
        | zero => exact le_rfl
        | succ k ih => exact (hdesc k).trans ih
      rw [Finset.prod_range_succ, ← subgroupChain_relIndex_prod H hdesc r, mul_comm]
      exact (Subgroup.relIndex_mul_relIndex (H (r + 1)) (H r) (H 0) (hdesc r) hle).symm

/-- **Full Group Volume Factors Along a Thistlethwaite Chain (`subgroupChain_card_eq_prod_index`):**
When `H 0 = ⊤` and `H r = ⊥`, `Nat.card G` equals the exact product of coset sizes
`∏ i < r, (H (i + 1)).relIndex (H i)`. -/
theorem subgroupChain_card_eq_prod_index (H : ℕ → Subgroup G)
    (hdesc : ∀ i, H (i + 1) ≤ H i) {r : ℕ} (htop : H 0 = ⊤) (hbot : H r = ⊥) :
    Nat.card G = ∏ i ∈ range r, (H (i + 1)).relIndex (H i) := by
  have h := subgroupChain_relIndex_prod H hdesc r
  rw [htop, hbot, Subgroup.relIndex_top_right, Subgroup.index_bot] at h
  exact h

/-- **Staged Cayley Word-Length Ceiling (`staged_word_length_le_sum`):**
If a global move sequence `w` is concatenated from `r` stage words `stage 0, …, stage (r - 1)` each
bounded by its coset diameter `(stage i).length ≤ diam i`, then `w.length ≤ ∑ i < r, diam i`
(additive in stage diameters, vs multiplicative `∏ i < r, diam i` when unfactored!). -/
theorem staged_word_length_le_sum {α : Type*} (r : ℕ) (stage : ℕ → List α) (diam : ℕ → ℕ)
    (hbd : ∀ i < r, (stage i).length ≤ diam i) :
    ((List.ofFn fun i : Fin r => stage i.val).flatten).length ≤ ∑ i ∈ range r, diam i := by
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => hbd i.val i.isLt

/-- **Staged Coset Search Beats Multiplicative Product (`staged_word_length_le_prod`):**
Joins `staged_word_length_le_sum` directly with `InversionCascade.additive_cascade_le_product`:
for `r ≥ 1` stages with coset widths `diam i ≥ 2`, the concatenated staged word length never exceeds
`∑ diam i ≤ ∏ diam i`. -/
theorem staged_word_length_le_prod {α : Type*} {r : ℕ} (hr : 1 ≤ r)
    (stage : ℕ → List α) (diam : ℕ → ℕ)
    (hbd : ∀ i < r, (stage i).length ≤ diam i) (h2 : ∀ i < r, 2 ≤ diam i) :
    ((List.ofFn fun i : Fin r => stage i.val).flatten).length ≤ ∏ i ∈ range r, diam i :=
  (staged_word_length_le_sum r stage diam hbd).trans (additive_cascade_le_product r diam hr h2)

end SubgroupChain

/-! ## Section 2. Quotient–Fibre Holonomy, Frustration Lower Bound & Commutator Descent -/

section QuotientFibre

variable {V E G Q : Type*} [Group G] [Group Q]

/-- Pushing a contact step through a group homomorphism `q : G →* Q`. -/
lemma stepElt_comp (q : G →* Q) (g : E → G) (s : E × Bool) :
    stepElt (q ∘ g) s = q (stepElt g s) := by
  rcases s with ⟨e, _ | _⟩
  · simp [stepElt]
  · simp [stepElt]

/-- **Holonomy Commutes With Quotient Projections (`hol_map`):**
The loop holonomy of the projected connection `q ∘ g` equals `q (hol g ws)`. -/
theorem hol_map (q : G →* Q) (g : E → G) :
    ∀ ws : List (E × Bool), hol (q ∘ g) ws = q (hol g ws)
  | [] => by simp [hol]
  | s :: ws => by
      simp only [hol, hol_map q g ws, stepElt_comp, map_mul]

/-- Any contact held in the total space `G` remains held in the quotient `Q`. -/
theorem quotient_holds_of_holds (Γ : Contacts V E) (q : G →* Q) (g : E → G) (x : V → G) {e : E}
    (h : Holds Γ g x e) : Holds Γ (q ∘ g) (q ∘ x) e := by
  unfold Holds at h ⊢
  simp only [Function.comp_apply, ← map_mul, h]

/-- **Quotient Frustration Lower Bound (`quotient_broken_le_total_broken`):**
Every contact broken by `q ∘ x` in the quotient `Q` is broken by `x` in `G`, so the quotient's
broken-contact count is a certified lower bound on the total frustration (exact mathematical engine
of Rubik quotient lower bounds, coarse-grained folding bounds, and local-to-global obstructions). -/
theorem quotient_broken_le_total_broken [Fintype E] [DecidableEq G] [DecidableEq Q]
    (Γ : Contacts V E) (q : G →* Q) (g : E → G) (x : V → G) :
    (Finset.univ.filter fun e => ¬ Holds Γ (q ∘ g) (q ∘ x) e).card ≤
      (Finset.univ.filter fun e => ¬ Holds Γ g x e).card := by
  refine Finset.card_le_card ?_
  intro e he
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  intro hhold
  exact he (quotient_holds_of_holds Γ q g x hhold)

/-- **Quotient Flatness ↔ Loop Holonomy Lands Inside Kernel (`quotient_holonomy_trivial_iff_mem_ker`):**
A closed loop `ws` is unfrustrated in the quotient `Q` if and only if its total holonomy in `G`
drops into the kernel `q.ker`. -/
theorem quotient_holonomy_trivial_iff_mem_ker (q : G →* Q) (g : E → G) (ws : List (E × Bool)) :
    hol (q ∘ g) ws = 1 ↔ hol g ws ∈ q.ker := by
  rw [hol_map, MonoidHom.mem_ker]

/-- **Commutator Descent Into Fibre Kernel (`commutator_mem_ker_of_comm_quotient`):**
Whenever the quotient `Q` is abelian (`CommGroup Q`), every group commutator `a * b * a⁻¹ * b⁻¹`
in `G` maps to `1` in `Q` (drops cleanly into `q.ker`) — formalizing how Rubik commutators and
higher-layer joints act inside the unresolved fibre without disturbing settled quotient layers! -/
theorem commutator_mem_ker_of_comm_quotient {Q' : Type*} [CommGroup Q']
    (q : G →* Q') (a b : G) :
    a * b * a⁻¹ * b⁻¹ ∈ q.ker := by
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv,
    mul_right_comm (q a), mul_inv_cancel, one_mul, mul_inv_cancel]

/-- **Conjugation Preserves the Fibre Kernel (`conjugate_mem_ker`):**
For any normal subgroup `q.ker` and any setup move `c : G`, conjugating a fibre move `n ∈ q.ker`
by `c` keeps `c * n * c⁻¹ ∈ q.ker` (formalizing Rubik conjugates `C A C⁻¹`!). -/
theorem conjugate_mem_ker (q : G →* Q) {n : G} (hn : n ∈ q.ker) (c : G) :
    c * n * c⁻¹ ∈ q.ker := by
  rw [MonoidHom.mem_ker] at hn ⊢
  simp [hn]

end QuotientFibre

/-! ## Section 3. Play-Wiggle ↔ Heisenberg Non-Commuting Curvature Bridge -/

section HeisenbergPlay

/-- The discrete 3D Heisenberg group over a commutative ring `R`: two base axes `(x, y)` plus
central holonomy area `z`, with group law `(x, y, z) * (x', y', z') = (x + x', y + y', z + z' + x * y')`. -/
@[ext]
structure Heis (R : Type*) where
  x : R
  y : R
  z : R

namespace Heis

variable {R : Type*} [CommRing R]

def one : Heis R := ⟨0, 0, 0⟩
def mul (a b : Heis R) : Heis R := ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩
def inv (a : Heis R) : Heis R := ⟨-a.x, -a.y, -a.z + a.x * a.y⟩

def genX (s : R) : Heis R := ⟨s, 0, 0⟩
def genY (r : R) : Heis R := ⟨0, r, 0⟩

/-- **Exact Heisenberg Commutator Area (`heisenberg_commutator_eq_area`):**
Executing a closed loop `genX s * genY r * (genX s)⁻¹ * (genY r)⁻¹` returns the base coordinates to
`(0, 0)` while depositing exact signed holonomy curvature `s * r` in the central fibre `z`!
Single-axis loops (`r = 0` or `s = 0`) deposit `0`. -/
theorem heisenberg_commutator_eq_area (s r : R) :
    mul (mul (mul (genX s) (genY r)) (inv (genX s))) (inv (genY r)) = ⟨0, 0, s * r⟩ := by
  ext <;> simp [mul, inv, genX, genY]

end Heis

/-- **Play Joint Wiggle Isolates Non-Commuting Heisenberg Curvature (`play_joint_wiggle_isolates_heisenberg_commutator`):**
Directly connects `Holonics.Play.joint_probe_reads_weave` to `Heis.heisenberg_commutator_eq_area`:
when a response reads the central Heisenberg commutator area `z(s, r) = B * (commutator(s, r)).z`
over any background linear/diagonal terms `(c, p, q, A, C)`, single-axis play (`r = 0`) is totally
blind to `B` (`own_slope_blind_to_weave`), whereas the balanced 4-corner joint wiggle `(±s, ±r)`
reads the exact commutator weave `4 * B * s² * r²`! -/
theorem play_joint_wiggle_isolates_heisenberg_commutator (c p q A B C s r : ℝ) (hs : s ≠ 0) :
    let commZ : ℝ → ℝ → ℝ := fun u v =>
      (Heis.mul (Heis.mul (Heis.mul (Heis.genX u) (Heis.genY v))
        (Heis.inv (Heis.genX u))) (Heis.inv (Heis.genY v))).z
    (∀ u v, commZ u v = u * v) ∧
    (quad c p q A B C s r * (s * r) + quad c p q A B C (-s) r * (-s * r) +
      quad c p q A B C s (-r) * (s * -r) + quad c p q A B C (-s) (-r) * (-s * -r) =
      4 * B * (commZ s r) ^ 2) ∧
    ((quad c p q A B C s 0 - quad c p q A B C (-s) 0) / (2 * s) = p) := by
  dsimp only
  have hcomm : ∀ u v : ℝ,
      (Heis.mul (Heis.mul (Heis.mul (Heis.genX u) (Heis.genY v))
        (Heis.inv (Heis.genX u))) (Heis.inv (Heis.genY v))).z = u * v := by
    intro u v
    rw [Heis.heisenberg_commutator_eq_area]
  refine ⟨hcomm, ?_, own_slope_blind_to_weave c p q A B C s hs⟩
  rw [hcomm s r, joint_probe_reads_weave]
  ring

end HeisenbergPlay

end Holonics.Geometry.SubgroupChainHolonomy
