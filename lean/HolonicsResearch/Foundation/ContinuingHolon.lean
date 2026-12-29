import Holonics.Framework.HolonObject
import Holonics.Foundation.ContinuingTower
import Holonics.Aeon.Clock.Epoch
import HolonicsResearch.Holon.DtNTubeTower

/-!
# The Continuing Holon: Scale-Invariant Holon/Holarchy and Epoch/Aeon Unification

Closes Seam 1 of Holonics' unified ontology by joining four previously separate foundation owners
without duplicating a single definition:

1. **`ContinuingHolon Index` (`Holon.Element` + `Holon.Restriction` + `ContinuingTower`):**
   A scale-indexed family of `PortHolon`s whose scale restrictions `restrictPort : i ≤ j → Matrix ...`
   are contravariant, functorial, power-preserving Dirac morphisms (`HolonCore.IsMorphism`).
   - `scale_power_invariant`: port power is preserved identically across every scale restriction.
   - `flowTower`: forgets to a `ContinuingTower.Tower Index` on flows (`restrict = restrictPort *ᵥ ·`),
     making every continuing physical trajectory a `CompatibleSection` across all grains!
2. **DtN Elimination as Power-Preserving Restriction (`dtn_elimination_tower_kron`):**
   Wraps `DtNTubeTower.eliminationTower` + `HolonCore.kron_exact` into one theorem: eliminating
   interior stations along a Holarchy tube satisfies both `Tower` functoriality and exact boundary
   power preservation.
3. **Epoch ↔ Aeon Scale Self-Similarity (`epochTower`):**
   Formalizes nested certified tick sections (`coarse ⊆ fine`, `Aeon.Clock.Epoch.coarsen_tower`)
   as a genuine `ContinuingTower.Tower`: folding fine epochs into coarse Aeon epochs is literally
   `Tower.restrict`, proving that **Epoch and Aeon are one scale-relative continuing object**!
4. **Coalgebraic Unfolding Equivalence (`compatibleSectionEquivChain`):**
   For any `ℕ`-indexed `Tower`, a global `CompatibleSection` is canonically bijective to a
   step-by-step unfolding chain `∀ n, T.restrict (Nat.le_succ n) (s (n + 1)) = s n` — the formal
   meaning of Brandon's *"continue-able"* object!

No `sorry`, no custom axioms, no `native_decide`.
-/

set_option autoImplicit false
noncomputable section

namespace Holonics.Foundation.ContinuingHolon

open Matrix
open Holonics.HolonCore
open Holonics.Foundation.ContinuingTower
open Holonics.Aeon.Clock.Epoch
open Holonics.Holon.DtNTubeTower

/-! ## Section 1. `ContinuingHolon`: Scale-Indexed Tower of Port Holons -/

/-- A scale-indexed `ContinuingHolon` over a refinement preorder `Index`: each scale `i` holds a
`PortHolon`, and each coarsening `i ≤ j` carries a functorial port-restriction matrix that is a
power-preserving Dirac morphism (`HolonCore.IsMorphism`). -/
structure ScaleHolon (Index : Type*) [Preorder Index] where
  σ : Index → Type
  ρ : Index → Type
  extP : Index → Type
  actP : Index → Type
  [fσ : ∀ i, Fintype (σ i)]
  [fρ : ∀ i, Fintype (ρ i)]
  [fExt : ∀ i, Fintype (extP i)]
  [fAct : ∀ i, Fintype (actP i)]
  [dσ : ∀ i, DecidableEq (σ i)]
  [dρ : ∀ i, DecidableEq (ρ i)]
  [dExt : ∀ i, DecidableEq (extP i)]
  [dAct : ∀ i, DecidableEq (actP i)]
  holon : ∀ i, PortHolon ℝ (σ i) (ρ i) (extP i) (actP i)
  restrictPort : ∀ {i j : Index}, i ≤ j →
    Matrix (Ports (σ i) (ρ i) (extP i) (actP i))
           (Ports (σ j) (ρ j) (extP j) (actP j)) ℝ
  restrictPort_refl : ∀ i, restrictPort (le_refl i) = 1
  restrictPort_trans : ∀ {i j k} (hij : i ≤ j) (hjk : j ≤ k),
    restrictPort hij * restrictPort hjk = restrictPort (le_trans hij hjk)
  restrict_isMorphism : ∀ {i j} (h : i ≤ j),
    IsMorphism (restrictPort h) (holon j).D (holon i).D

attribute [instance] ScaleHolon.fσ ScaleHolon.fρ ScaleHolon.fExt
  ScaleHolon.fAct ScaleHolon.dσ ScaleHolon.dρ ScaleHolon.dExt
  ScaleHolon.dAct

namespace ScaleHolon

variable {Index : Type*} [Preorder Index] (C : ScaleHolon Index)

/-- **Scale-Invariant Power Law (`scale_power_invariant`):**
Pushing any fine bond `(f, e)` at scale `j` down to coarser scale `i ≤ j` preserves port power
identically (`HolonCore.power_pushforward`). -/
theorem scale_power_invariant {i j : Index} (h : i ≤ j)
    (f : Ports (C.σ j) (C.ρ j) (C.extP j) (C.actP j) → ℝ)
    (e : Ports (C.σ i) (C.ρ i) (C.extP i) (C.actP i) → ℝ) :
    power (C.restrictPort h *ᵥ f, e) = power (f, (C.restrictPort h)ᵀ *ᵥ e) :=
  power_pushforward (C.restrictPort h) f e

/-- Every `ScaleHolon` forgets cleanly to a `ContinuingTower.Tower` of port flows across all
scales, making any global scale-consistent flow a `CompatibleSection`! -/
def flowTower : Tower Index where
  Face i := Ports (C.σ i) (C.ρ i) (C.extP i) (C.actP i) → ℝ
  restrict h f := C.restrictPort h *ᵥ f
  restrict_refl i f := by rw [C.restrictPort_refl i, one_mulVec]
  restrict_trans hij hjk f := by rw [← C.restrictPort_trans hij hjk, mulVec_mulVec]

/-- Pushing an admitted bond down a composite scale chain `i ≤ j ≤ k` composes as a Dirac morphism
(`IsMorphism.comp`). -/
theorem restrict_comp_isMorphism {i j k : Index} (hij : i ≤ j) (hjk : j ≤ k) :
    IsMorphism (C.restrictPort hij * C.restrictPort hjk) (C.holon k).D (C.holon i).D :=
  IsMorphism.comp (C.restrict_isMorphism hjk) (C.restrict_isMorphism hij)

end ScaleHolon

/-! ## Section 2. DtN Elimination Tower + Epoch/Aeon Scale Self-Similarity -/

/-- **DtN Tube Elimination Is a Power-Preserving `Tower` Restriction (`dtn_elimination_tower_kron`):**
Joins `DtNTubeTower.eliminationTower` with `HolonCore.kron_exact`: coarsening an `n`-site Holarchy
to an `m`-site boundary (`m ≤ n`) eliminates the top `n - m` interior sites functorially while
preserving exact boundary power and extending every boundary potential. -/
theorem dtn_elimination_tower_kron {m n : ℕ} (h : m ≤ n) (L : RelationFace n) :
    (eliminationTower.restrict h L).1 = eliminateTop h L.1 ∧
    (∀ u : Fin (n - m) ⊕ Fin m → ℝ,
      (∀ i, (L.1.submatrix (siteSplit h) (siteSplit h) *ᵥ u) (Sum.inl i) = 0) →
        (boundaryBond (L.1.submatrix (siteSplit h) (siteSplit h)) u).1 =
          (eliminationTower.restrict h L).1 *ᵥ
            (boundaryBond (L.1.submatrix (siteSplit h) (siteSplit h)) u).2 ∧
        power (boundaryBond (L.1.submatrix (siteSplit h) (siteSplit h)) u) =
          u ⬝ᵥ (L.1.submatrix (siteSplit h) (siteSplit h) *ᵥ u)) ∧
    (∀ uB : Fin m → ℝ, ∃ u : Fin (n - m) ⊕ Fin m → ℝ,
      (∀ i, (L.1.submatrix (siteSplit h) (siteSplit h) *ᵥ u) (Sum.inl i) = 0) ∧
      u ∘ Sum.inr = uB) :=
  ⟨rfl, (eliminationTower_restrict_is_kron h L).1, (eliminationTower_restrict_is_kron h L).2⟩

/-- **Epoch ↔ Aeon Scale Self-Similarity (`epochTower`):**
Over the preorder of `CertifiedSection N` (`hN : 0 < N`) ordered by tick inclusion
(`coarse.ticks ⊆ fine.ticks`), `Aeon.Clock.Epoch.coarsen` forms an exact `ContinuingTower.Tower`!
Each scale `S` holds the `S.ticks.card + 1` attained epoch indices (`Fin (S.ticks.card + 1)`), and
coarsening fine epochs into a coarser Aeon's epochs is literally `Tower.restrict` — proving that
**Epoch and Aeon are one scale-relative continuing object**! -/
instance certifiedSectionPreorder (N : ℕ) : Preorder (CertifiedSection N) where
  le a b := a.ticks ⊆ b.ticks
  le_refl _ := Finset.Subset.refl _
  le_trans _ _ _ h1 h2 := h1.trans h2

def epochTower (N : ℕ) (hN : 0 < N) : Tower (CertifiedSection N) where
  Face S := Fin (S.ticks.card + 1)
  restrict {coarse fine} _h k :=
    ⟨coarsen fine.ticks coarse.ticks k.val, Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩
  restrict_refl S k := by
    apply Fin.ext
    have hk : k.val ∈ (Finset.range N).image (epochOf S.ticks) := by
      rw [epochs_attained S hN, Finset.mem_range]
      exact k.isLt
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hk
    dsimp only
    rw [← hj, ← epochOf_coarse Finset.Subset.rfl j]
  restrict_trans {coarse mid fine} h₁ h₂ k := by
    apply Fin.ext
    have hk : k.val ∈ (Finset.range N).image (epochOf fine.ticks) := by
      rw [epochs_attained fine hN, Finset.mem_range]
      exact k.isLt
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hk
    dsimp only
    rw [← hj]
    exact coarsen_tower h₂ h₁ j

/-! ## Section 3. Coalgebraic "Continue-able" Equivalence -/

/-- **Continue-able Object Equivalence (`compatibleSectionEquivChain`):**
On any `ℕ`-indexed `Tower`, a global `CompatibleSection` is canonically equivalent to a step-by-step
adjacent unfolding chain `s : ∀ n, T.Face n` with `T.restrict (Nat.le_succ n) (s (n + 1)) = s n`. -/
def compatibleSectionEquivChain (T : Tower ℕ) :
    T.CompatibleSection ≃
      { s : ∀ n, T.Face n // ∀ n, T.restrict (Nat.le_succ n) (s (n + 1)) = s n } where
  toFun sec := ⟨sec.witness, fun n => sec.compatible (Nat.le_succ n)⟩
  invFun ch :=
    { witness := ch.1
      compatible := fun {i j} hij => Tower.compatible_of_adjacent T ch.1 ch.2 hij }
  left_inv sec := by cases sec; rfl
  right_inv ch := by cases ch; rfl

end Holonics.Foundation.ContinuingHolon
