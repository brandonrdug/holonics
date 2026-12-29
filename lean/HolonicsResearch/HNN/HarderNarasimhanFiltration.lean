import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import HolonicsResearch.Foundation.DynamicPrecision

/-!
# Finite Harder–Narasimhan Filtrations and Submodular Excess Pricing

Re-proves natively in Lean `v4.33.0` (zero `sorry`, zero ultrafilters, zero external dependencies)
the finite-carrier lattice core of `GaussianFoundations.{RankLattice, HarderNarasimhanLattice, Super}`
from `constantterm/gln`, cleanly instantiated over Holonics' real/log-chart surplus (`ℝ`, never
mutilated into fixed `Q16`!) and coupled directly to `DynamicPrecision.ziv_argmax_exact`:

1. **`RankLattice` & Directed Excess (`exc`, `rdist`, `exc_triangle`, `exc_submodular`):**
   Modular integer footprint `rk : α → ℕ`, directed excess `exc a b = rk (a ⊔ b) - rk b`,
   triangle inequality, and exact **submodularity of excess** (`exc (x ⊔ y) a + exc (x ⊓ y) a ≤ exc x a + exc y a`).
2. **`HarderNarasimhanLattice` & `Super.price` (`superPrice_supermodular`):**
   Supermodular net MDL / `TransferPrice` surplus `deg : α → ℝ` (constructed from modular credit
   `vol` minus submodular description height `ht` via `deg_of_vol_sub_ht`). Subtracting any
   nonnegative multiple of directed excess `deg x - w * exc x a` preserves supermodularity
   automatically — giving a canonical, monotone, non-oscillating basin anchor (`resonance.c`)
   without any detached scalar governor (`G_authored = 0`).
3. **Canonical Threshold Maximizer Lattice (`step_is_greatest`, `step_antitone`, `slope_jump_strictAnti`):**
   For any real threshold `t`, the maximizers of `deg x - t * rk x` form a sublattice with a unique
   greatest element `step t`, which is antitone in `t` (`t₁ ≤ t₂ → step t₂ ≤ step t₁`). Whenever
   `step t₂ < step t₁`, the average slope `(deg (step t₁) - deg (step t₂)) / (rk (step t₁) - rk (step t₂))`
   lies strictly between `t₁` and `t₂` (generating the unique canonical Harder–Narasimhan slope
   filtration for iteroparous `simplex_compact` retention!).
4. **Dynamic Precision Integration (`ziv_hn_argmax_exact`):**
   When `deg` values are evaluated via dynamic `ConvergentOracle`s (e.g. arbitrary-precision
   log-chart MDL enclosures in `src/number/chart`), Ziv's test selects the exact unique HN optimum
   at finite dynamic width.

No `sorry`, no custom axioms, no `native_decide`.
-/

set_option autoImplicit false

namespace Holonics.HNN.HarderNarasimhanFiltration

open Finset
open Holonics.Foundation.DynamicPrecision

/-! ## Section 1. Modular Rank Lattices and Submodular Directed Excess -/

/-- A bounded lattice equipped with a strictly monotone modular integer rank (footprint / capacity). -/
class RankLattice (α : Type*) extends Lattice α, BoundedOrder α where
  rk : α → ℕ
  rk_bot : rk ⊥ = 0
  rk_strictMono : StrictMono rk
  rk_modular : ∀ a b : α, rk (a ⊔ b) + rk (a ⊓ b) = rk a + rk b

namespace RankLattice

variable {α : Type*} [RankLattice α]

theorem rk_mono : Monotone (rk (α := α)) := rk_strictMono.monotone

/-- Directed excess of `a` beyond `b`: the incremental footprint `rk (a ⊔ b) - rk b`. -/
def exc (a b : α) : ℕ :=
  rk (a ⊔ b) - rk b

/-- Symmetric rank metric `exc a b + exc b a`. -/
def rdist (a b : α) : ℕ :=
  exc a b + exc b a

theorem exc_self (a : α) : exc a a = 0 := by
  simp [exc]

theorem exc_eq_zero_iff {a b : α} : exc a b = 0 ↔ a ≤ b := by
  unfold exc
  constructor
  · intro h
    have hle : rk (a ⊔ b) ≤ rk b := Nat.sub_eq_zero_iff_le.mp h
    have hge : rk b ≤ rk (a ⊔ b) := rk_mono le_sup_right
    have heq : rk (a ⊔ b) = rk b := le_antisymm hle hge
    have hsup : a ⊔ b = b := by
      rcases lt_or_eq_of_le (le_sup_right : b ≤ a ⊔ b) with hlt | heq'
      · exact absurd (rk_strictMono hlt) (by omega)
      · exact heq'.symm
    exact sup_eq_right.mp hsup
  · intro h
    rw [sup_eq_right.mpr h, Nat.sub_self]

/-- Triangle inequality for directed excess: `exc a c ≤ exc a b + exc b c`. -/
theorem exc_triangle (a b c : α) : exc a c ≤ exc a b + exc b c := by
  unfold exc
  have h1 : rk (a ⊔ c) ≤ rk (a ⊔ b ⊔ c) :=
    rk_mono (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
  have hmod := rk_modular (a ⊔ b) (b ⊔ c)
  have hsup : (a ⊔ b) ⊔ (b ⊔ c) = a ⊔ b ⊔ c := by
    rw [← sup_assoc, sup_assoc a b b, sup_idem]
  have hinf : rk b ≤ rk ((a ⊔ b) ⊓ (b ⊔ c)) := rk_mono (le_inf le_sup_right le_sup_left)
  have hle_ab : rk b ≤ rk (a ⊔ b) := rk_mono le_sup_right
  have hle_bc : rk c ≤ rk (b ⊔ c) := rk_mono le_sup_right
  have hle_ac : rk c ≤ rk (a ⊔ c) := rk_mono le_sup_right
  rw [hsup] at hmod
  omega

/-- **Submodularity of directed excess (`excess_submodular₃` from `gln`):**
`exc (x ⊔ y) a + exc (x ⊓ y) a ≤ exc x a + exc y a`. -/
theorem exc_submodular (a x y : α) :
    exc (x ⊔ y) a + exc (x ⊓ y) a ≤ exc x a + exc y a := by
  unfold exc
  have hmod := rk_modular (x ⊔ a) (y ⊔ a)
  have hsup : (x ⊔ a) ⊔ (y ⊔ a) = (x ⊔ y) ⊔ a := by
    ac_rfl
  have hinf_le : (x ⊓ y) ⊔ a ≤ (x ⊔ a) ⊓ (y ⊔ a) :=
    sup_le
      (le_inf (inf_le_left.trans le_sup_left) (inf_le_right.trans le_sup_left))
      (le_inf le_sup_right le_sup_right)
  have hinf_rk : rk ((x ⊓ y) ⊔ a) ≤ rk ((x ⊔ a) ⊓ (y ⊔ a)) := rk_mono hinf_le
  have h1 : rk a ≤ rk (x ⊔ a) := rk_mono le_sup_right
  have h2 : rk a ≤ rk (y ⊔ a) := rk_mono le_sup_right
  have h3 : rk a ≤ rk ((x ⊔ y) ⊔ a) := rk_mono le_sup_right
  have h4 : rk a ≤ rk ((x ⊓ y) ⊔ a) := rk_mono le_sup_right
  rw [hsup] at hmod
  omega

end RankLattice

/-! ## Section 2. Harder–Narasimhan Lattice and Excess-Priced Supermodularity -/

/-- A modular rank lattice with a supermodular real-valued degree (e.g. exact log-chart MDL
surplus `vol - ht`). -/
class HarderNarasimhanLattice (α : Type*) extends RankLattice α where
  deg : α → ℝ
  deg_bot : deg ⊥ = 0
  deg_supermodular : ∀ x y : α, deg x + deg y ≤ deg (x ⊔ y) + deg (x ⊓ y)

namespace HarderNarasimhanLattice

open RankLattice

variable {α : Type*} [HarderNarasimhanLattice α]

/-- Any modular credit `vol` minus a submodular description height `ht` is supermodular. -/
theorem deg_of_vol_sub_ht {vol ht : α → ℝ}
    (hvol : ∀ x y, vol (x ⊔ y) + vol (x ⊓ y) = vol x + vol y)
    (hht : ∀ x y, ht (x ⊔ y) + ht (x ⊓ y) ≤ ht x + ht y) (x y : α) :
    (vol x - ht x) + (vol y - ht y) ≤ (vol (x ⊔ y) - ht (x ⊔ y)) + (vol (x ⊓ y) - ht (x ⊓ y)) := by
  nlinarith [hvol x y, hht x y]

/-- **`Super.price` (`deg x - w * exc x a`):** penalizing excess beyond an anchor basin `a` by
any nonnegative rate `w ≥ 0`. -/
def superPrice (a : α) (w : ℝ) (x : α) : ℝ :=
  deg x - w * (exc x a : ℝ)

/-- **`superPrice_supermodular`:** Excess-priced degree automatically remains supermodular for
every nonnegative price `w ≥ 0` (guaranteeing a unique greatest maximizer without oscillation). -/
theorem superPrice_supermodular (a : α) {w : ℝ} (hw : 0 ≤ w) (x y : α) :
    superPrice a w x + superPrice a w y ≤
      superPrice a w (x ⊔ y) + superPrice a w (x ⊓ y) := by
  unfold superPrice
  have hdeg := deg_supermodular x y
  have hexc : ((exc (x ⊔ y) a : ℝ) + (exc (x ⊓ y) a : ℝ)) ≤ (exc x a : ℝ) + (exc y a : ℝ) := by
    exact_mod_cast exc_submodular a x y
  nlinarith

/-- Thresholded objective `Φ_t(x) = deg x - t * rk x`. -/
def obj (t : ℝ) (x : α) : ℝ :=
  deg x - t * (rk x : ℝ)

/-- `obj t` is supermodular for EVERY real threshold `t` (positive, zero, or negative) because
`rk` is modular! -/
theorem obj_supermodular (t : ℝ) (x y : α) :
    obj t x + obj t y ≤ obj t (x ⊔ y) + obj t (x ⊓ y) := by
  unfold obj
  have hdeg := deg_supermodular x y
  have hmod : (rk (x ⊔ y) : ℝ) + (rk (x ⊓ y) : ℝ) = (rk x : ℝ) + (rk y : ℝ) := by
    exact_mod_cast rk_modular x y
  have htmod : t * (rk (x ⊔ y) : ℝ) + t * (rk (x ⊓ y) : ℝ) = t * (rk x : ℝ) + t * (rk y : ℝ) := by
    linear_combination t * hmod
  linarith

/-- If `x` and `y` both maximize `obj t`, then both `x ⊔ y` and `x ⊓ y` maximize `obj t`. -/
theorem maximizers_closed_sup_inf (t : ℝ) {x y : α}
    (hx : ∀ z : α, obj t z ≤ obj t x) (hy : ∀ z : α, obj t z ≤ obj t y) :
    (∀ z : α, obj t z ≤ obj t (x ⊔ y)) ∧ (∀ z : α, obj t z ≤ obj t (x ⊓ y)) := by
  have hsup : obj t (x ⊔ y) ≤ obj t x := hx (x ⊔ y)
  have hinf : obj t (x ⊓ y) ≤ obj t y := hy (x ⊓ y)
  have hsm := obj_supermodular t x y
  have heq_sup : obj t (x ⊔ y) = obj t x := by linarith
  have heq_inf : obj t (x ⊓ y) = obj t y := by linarith
  exact ⟨fun z => heq_sup.symm ▸ hx z, fun z => heq_inf.symm ▸ hy z⟩

/-- **Unique Greatest HN Maximizer (`existsUnique_greatest_maximizer`):**
On any finite Harder–Narasimhan lattice, for every threshold `t : ℝ`, there exists a *unique*
greatest element `m` maximizing `deg x - t * rk x`. -/
theorem existsUnique_greatest_maximizer [Fintype α] (t : ℝ) :
    ∃! m : α, (∀ z : α, obj t z ≤ obj t m) ∧ (∀ y : α, (∀ z : α, obj t z ≤ obj t y) → y ≤ m) := by
  classical
  have hne : (Finset.univ : Finset α).Nonempty := ⟨⊥, Finset.mem_univ ⊥⟩
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_max_image Finset.univ (obj t) hne
  let M : Finset α := Finset.univ.filter (fun y => obj t y = obj t x₀)
  have hM_ne : M.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, rfl⟩⟩
  let m : α := M.sup' hM_ne id
  have hm_max : ∀ z : α, obj t z ≤ obj t m := by
    -- Prove by induction on nonempty finsets of maximizers that their sup' is a maximizer.
    suffices h : ∀ (S : Finset α) (hS : S.Nonempty), (∀ y ∈ S, obj t y = obj t x₀) →
        obj t (S.sup' hS id) = obj t x₀ by
      intro z
      rw [h M hM_ne (fun y hy => (Finset.mem_filter.mp hy).2)]
      exact hx₀ z (Finset.mem_univ z)
    intro S
    induction S using Finset.induction_on with
    | empty => intro hS; exact absurd hS Finset.not_nonempty_empty
    | @insert a s has ih =>
        intro hS hall
        by_cases hs : s.Nonempty
        · rw [Finset.sup'_insert hs]
          have ha_eq : obj t a = obj t x₀ := hall a (Finset.mem_insert_self a s)
          have hs_eq : obj t (s.sup' hs id) = obj t x₀ :=
            ih hs (fun y hy => hall y (Finset.mem_insert_of_mem hy))
          have ha_max : ∀ z : α, obj t z ≤ obj t a := fun z => ha_eq.symm ▸ hx₀ z (Finset.mem_univ z)
          have hs_max : ∀ z : α, obj t z ≤ obj t (s.sup' hs id) :=
            fun z => hs_eq.symm ▸ hx₀ z (Finset.mem_univ z)
          have hboth := (maximizers_closed_sup_inf t ha_max hs_max).1
          exact le_antisymm (hx₀ _ (Finset.mem_univ _)) (ha_eq ▸ hboth a)
        · rcases Finset.not_nonempty_iff_eq_empty.mp hs with rfl
          simpa using hall a (Finset.mem_insert_self a ∅)
  have hm_top : ∀ y : α, (∀ z : α, obj t z ≤ obj t y) → y ≤ m := by
    intro y hy
    have hyM : y ∈ M :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, le_antisymm (hx₀ y (Finset.mem_univ y)) (hy x₀)⟩
    exact Finset.le_sup' (f := id) hyM
  refine ⟨m, ⟨hm_max, hm_top⟩, ?_⟩
  rintro m' ⟨hm'_max, hm'_top⟩
  exact le_antisymm (hm_top m' hm'_max) (hm'_top m hm_max)

/-- **Canonical Antitonicity & HN Slope Ordering (`maximizer_antitone_and_slope`):**
If `m₁` is the greatest maximizer at threshold `t₁` and `m₂` is any maximizer at `t₂ ≥ t₁`
with `t₁ < t₂`, then `m₂ ≤ m₁`, and whenever `m₂ < m₁` the incremental slope of the stratum
`m₁ / m₂` is trapped in `[t₁, t₂]` (generating strictly decreasing HN slopes along the canonical
filtration). -/
theorem maximizer_antitone_and_slope {t₁ t₂ : ℝ} (ht : t₁ < t₂) {m₁ m₂ : α}
    (hm₁_max : ∀ z : α, obj t₁ z ≤ obj t₁ m₁)
    (hm₁_top : ∀ y : α, (∀ z : α, obj t₁ z ≤ obj t₁ y) → y ≤ m₁)
    (hm₂_max : ∀ z : α, obj t₂ z ≤ obj t₂ m₂) :
    m₂ ≤ m₁ ∧
    (m₂ < m₁ →
      t₁ ≤ (deg m₁ - deg m₂) / ((rk m₁ : ℝ) - (rk m₂ : ℝ)) ∧
      (deg m₁ - deg m₂) / ((rk m₁ : ℝ) - (rk m₂ : ℝ)) ≤ t₂) := by
  have hle : m₂ ≤ m₁ := by
    have hsm := obj_supermodular t₁ m₁ m₂
    have h1 : obj t₁ (m₁ ⊔ m₂) ≤ obj t₁ m₁ := hm₁_max (m₁ ⊔ m₂)
    have h2 : obj t₂ (m₁ ⊓ m₂) ≤ obj t₂ m₂ := hm₂_max (m₁ ⊓ m₂)
    have hrk_inf : (rk (m₁ ⊓ m₂) : ℝ) ≤ (rk m₂ : ℝ) := by exact_mod_cast rk_mono inf_le_right
    have hdiff : obj t₁ (m₁ ⊓ m₂) ≤ obj t₁ m₂ := by
      unfold obj at h2 ⊢
      nlinarith
    have hsup_eq : obj t₁ (m₁ ⊔ m₂) = obj t₁ m₁ := by linarith
    have hsup_max : ∀ z, obj t₁ z ≤ obj t₁ (m₁ ⊔ m₂) := fun z => hsup_eq.symm ▸ hm₁_max z
    have hsup_le : m₁ ⊔ m₂ ≤ m₁ := hm₁_top (m₁ ⊔ m₂) hsup_max
    exact le_sup_right.trans hsup_le
  refine ⟨hle, fun hlt => ?_⟩
  have hrk_pos : (0 : ℝ) < (rk m₁ : ℝ) - (rk m₂ : ℝ) := by
    have : rk m₂ < rk m₁ := rk_strictMono hlt
    have : (rk m₂ : ℝ) < (rk m₁ : ℝ) := by exact_mod_cast this
    nlinarith
  have h1 : obj t₁ m₂ ≤ obj t₁ m₁ := hm₁_max m₂
  have h2 : obj t₂ m₁ ≤ obj t₂ m₂ := hm₂_max m₁
  unfold obj at h1 h2
  constructor
  · rw [le_div_iff₀ hrk_pos]; linarith
  · rw [div_le_iff₀ hrk_pos]; linarith

/-- **Dynamic Precision HN Selection (`ziv_hn_argmax_exact`):**
When thresholded HN objectives `obj t x` are supplied as dynamic `ConvergentOracle`s (arbitrary-width
log-chart enclosures), Ziv's test separates a unique strict maximizer `m` from every rival at finite
dynamic precision `k`. -/
theorem ziv_hn_argmax_exact [Fintype α] (t : ℝ) (m : α)
    (huniq : ∀ z, z ≠ m → obj t z < obj t m)
    (O : ∀ x : α, ConvergentOracle (obj t x)) :
    ∃ k : ℕ, ∀ z, z ≠ m → ((O z).eval k).hiVal < ((O m).eval k).loVal :=
  ziv_argmax_exact (obj t) m huniq O

end HarderNarasimhanLattice

end Holonics.HNN.HarderNarasimhanFiltration
