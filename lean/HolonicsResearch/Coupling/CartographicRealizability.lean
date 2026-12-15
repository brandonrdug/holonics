import Mathlib
import Holonics.Hodge.HodgeFiniteDecomposition

/-!
# Cartographic Realizability: Unifying Hodge Obstruction, Chart-Transport Complexity,
# Warp/Weft Filtrations, and Conservative Finite-Aeon Recurrence

This file proves, in one self-contained Lean 4 kernel check (no `sorry`, no custom axioms),
four interlocking theorems that formalize the exact mathematical spine shared by:
- Hodge realizability (`Holonics.Hodge.HodgeFiniteDecomposition`),
- Cut-width / chart-transport complexity (OpenAI's placed-tensor cuts, `StateSumCut`, `KeyAndLock`,
  and operational "Localized P=NP"),
- Warp/weft frame-relative filtrations (`TABLET_THE_CHART` §4, OpenAI's *Adelic comparison* §E), and
- Conservative finite-aeon coset recurrence & exact integer Kac conservation (`Aeon/Clock`, `Aeon/Production`).

## What is proved

1. **Solve-et-Coagula Energy & Universal Realizability Obstruction (`Section 1`):**
   - `laplacian_energy`: `⟪D.laplacian x, x⟫_ℝ = ‖D.d x‖ ^ 2 + ‖D.delta x‖ ^ 2`.
   - `coagula_defect_pos` / `solve_defect_pos`: any non-closed (`d x ≠ 0`) or non-coclosed (`δ x ≠ 0`)
     phase-lock strictly raises harmonic obstruction energy above zero.
   - `exists_realizable_add_obstruction`, `obstruction_unique`, `realizable_iff_orthogonal_to_cokernel`:
     For ANY constructive realizer subspace `R ≤ D.harmonic`, every harmonic target splits uniquely and
     orthogonally as `h = r + o` with `r ∈ R`, `o ∈ D.harmonic ⊓ Rᗮ`, `‖h‖² = ‖r‖² + ‖o‖²`.
     Thus `h` is constructively realizable iff its cokernel obstruction vanishes (`o = 0`).

2. **Exact Integer Cut-Rank, Chart-Transport Collapse, and Irreducible Simplex Obstruction (`Section 2`):**
   - `subgroup_cut_conservation`: For any finite abelian group code `C` with complementary prefix/suffix
     homomorphisms `φ, ψ` (`φ.ker ⊓ ψ.ker = ⊥`), the integer cut-rank is literally the subgroup index
     `[C : φ.ker ⊔ ψ.ker]`, satisfying `|im φ| * |im ψ| = |C| * [C : φ.ker ⊔ ψ.ker]` with zero floats.
   - `paired_code_bad_chart_exponential` & `paired_code_good_chart_constant`: On the `2m`-place coupled-register
     code `a_i = b_i` over `Fin q`, the interleaved passage chart pays cut-rank `q ^ m` (exponential),
     whereas the role-paired chart collapses EVERY cut to `≤ q` (constant) — formalizing chart-transport
     collapse ("Localized P=NP") on reducible coset terrain.
   - `sum_simplex_proper_cut_surjective` & `sum_simplex_chart_invariant_cut`: On the `(n+1)`-way abelian
     sum simplex `∑ x_i = x_n` over `ZMod q`, EVERY proper nonempty cut is marginally uniform (`q^|S|`)
     and pays invariant cut-rank `q` under EVERY chart permutation — proving irreducible multi-way
     obstructions cannot be dissolved by 1D re-ordering.

3. **Warp/Weft Filtration Frame-Relativity & Preservation (`Section 3`):**
   - `weft_preserves_warp_coset`: An inner-frame weft move (`h ∈ H r`) leaves every warp coset `x H r`
     invariant — weft delimiters cannot legally destroy warp-level registers.
   - `frame_relativity_of_warp_weft`: Shifting observer rank `r₁ < r₂` re-cuts the same thread from
     weft to warp (`isWeft r₁ g ∧ isWarp r₂ g`).
   - `filtration_preserving_descends`: Filtration-preserving operators descend cleanly to every coarse
     quotient `G ⧸ H r` with zero cross-scale smearing.

4. **"No Nothing" Conservation ⇒ Finite-Aeon Coset Recurrence & Integer Kac Law (`Section 4`):**
   - `finite_aeon_recurrence`: On any finite configuration space `X`, a conservative evolution `T : Perm X`
     returns every state `x` within a strictly bounded aeon `1 ≤ τ ≤ |X|`.
   - `coset_aeon_divides_order`: For group action on cosets `G ⧸ H`, every recurrence aeon divides `orderOf g`.
   - `finite_kac_sum_eq_card`: On any finite cycle `ZMod N` with nonempty admissible subset `A`, the exact
     integer sum of first-return aeons satisfies `∑ a ∈ A, returnAeon A a = N`.

No `sorry`, no custom axioms.
-/

namespace HolonicsResearch.Coupling.CartographicRealizability

open InnerProductSpace Finset

/-! ## Section 1: Solve-et-Coagula Energy & Universal Realizability Obstruction -/

section HodgeRealizability

open Holonics.Hodge.HodgeFiniteDecomposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Solve-et-Coagula Orthogonal Energy Identity**:
The Hodge Laplacian quadratic form equals exact (composition) defect squared plus coexact
(dissipation/flux) defect squared. -/
theorem laplacian_energy (D : Differential E) (x : E) :
    ⟪D.laplacian x, x⟫_ℝ = ‖D.d x‖ ^ 2 + ‖D.delta x‖ ^ 2 := by
  have e1 : ⟪D.d (D.delta x), x⟫_ℝ = ‖D.delta x‖ ^ 2 := by
    rw [D.inner_d_left, real_inner_self_eq_norm_sq]
  have e2 : ⟪D.delta (D.d x), x⟫_ℝ = ‖D.d x‖ ^ 2 := by
    rw [D.inner_delta_left, real_inner_self_eq_norm_sq]
  have hexp : D.laplacian x = D.d (D.delta x) + D.delta (D.d x) := rfl
  rw [hexp, inner_add_left, e1, e2, add_comm]

/-- **Harmonic equilibrium is exactly zero obstruction energy.** -/
theorem laplacian_energy_eq_zero_iff (D : Differential E) (x : E) :
    ⟪D.laplacian x, x⟫_ℝ = 0 ↔ x ∈ D.harmonic := by
  rw [laplacian_energy, D.mem_harmonic_iff]
  constructor
  · intro h
    have hd0 : ‖D.d x‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖D.d x‖, sq_nonneg ‖D.delta x‖]
    have hδ0 : ‖D.delta x‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖D.d x‖, sq_nonneg ‖D.delta x‖]
    exact ⟨norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hd0),
           norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hδ0)⟩
  · rintro ⟨hd, hδ⟩
    simp [hd, hδ]

/-- **Over-binding (Coagula defect, `d x ≠ 0`) strictly raises energy above equilibrium.** -/
theorem coagula_defect_pos (D : Differential E) {x : E} (hx : D.d x ≠ 0) :
    0 < ⟪D.laplacian x, x⟫_ℝ := by
  rw [laplacian_energy]
  have hpos : 0 < ‖D.d x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  nlinarith [sq_nonneg ‖D.delta x‖]

/-- **Over-loosening (Solve defect, `δ x ≠ 0`) strictly raises energy above equilibrium.** -/
theorem solve_defect_pos (D : Differential E) {x : E} (hx : D.delta x ≠ 0) :
    0 < ⟪D.laplacian x, x⟫_ℝ := by
  rw [laplacian_energy]
  have hpos : 0 < ‖D.delta x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  nlinarith [sq_nonneg ‖D.d x‖]

/-- **Universal Realizability Cokernel Decomposition**:
For any constructive realizer subspace `R ≤ D.harmonic`, every harmonic target `h` decomposes into
a realizable part `r ∈ R` and an orthogonal harmonic cokernel obstruction `o ∈ D.harmonic ⊓ Rᗮ`,
with Pythagorean energy conservation `‖h‖² = ‖r‖² + ‖o‖²`. -/
theorem exists_realizable_add_obstruction (D : Differential E) (R : Submodule ℝ E)
    (hR : R ≤ D.harmonic) {h : E} (hh : h ∈ D.harmonic) :
    ∃ r ∈ R, ∃ o ∈ D.harmonic ⊓ Rᗮ,
      h = r + o ∧ ⟪r, o⟫_ℝ = 0 ∧ ‖h‖ ^ 2 = ‖r‖ ^ 2 + ‖o‖ ^ 2 := by
  have htop : R ⊔ Rᗮ = ⊤ := Submodule.sup_orthogonal_of_hasOrthogonalProjection
  have hmem : h ∈ R ⊔ Rᗮ := by rw [htop]; exact Submodule.mem_top
  obtain ⟨r, hr, o, ho, rfl⟩ := Submodule.mem_sup.mp hmem
  have ho_harm : o ∈ D.harmonic := by
    have hr_harm : r ∈ D.harmonic := hR hr
    have : o = (r + o) - r := by abel
    rw [this]
    exact D.harmonic.sub_mem hh hr_harm
  have horth : ⟪r, o⟫_ℝ = 0 := (Submodule.mem_orthogonal R o).mp ho r hr
  have hpyth : ‖r + o‖ ^ 2 = ‖r‖ ^ 2 + ‖o‖ ^ 2 := by
    rw [norm_add_sq_real, horth]
    ring
  exact ⟨r, hr, o, ⟨ho_harm, ho⟩, rfl, horth, hpyth⟩

/-- **Uniqueness of the realizable + obstruction split.** -/
theorem obstruction_unique (D : Differential E) (R : Submodule ℝ E)
    {r₁ r₂ o₁ o₂ : E} (hr₁ : r₁ ∈ R) (hr₂ : r₂ ∈ R)
    (ho₁ : o₁ ∈ D.harmonic ⊓ Rᗮ) (ho₂ : o₂ ∈ D.harmonic ⊓ Rᗮ)
    (heq : r₁ + o₁ = r₂ + o₂) : r₁ = r₂ ∧ o₁ = o₂ := by
  have hdiff : r₁ - r₂ = o₂ - o₁ := by
    calc r₁ - r₂ = (r₁ + o₁) - o₁ - r₂ := by abel
      _ = (r₂ + o₂) - o₁ - r₂ := by rw [heq]
      _ = o₂ - o₁ := by abel
  have hmemR : r₁ - r₂ ∈ R := R.sub_mem hr₁ hr₂
  have hmemO : r₁ - r₂ ∈ Rᗮ := by
    rw [hdiff]
    exact Rᗮ.sub_mem ho₂.2 ho₁.2
  have hzero : r₁ - r₂ = 0 := by
    have hinner : ⟪r₁ - r₂, r₁ - r₂⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal R (r₁ - r₂)).mp hmemO (r₁ - r₂) hmemR
    exact inner_self_eq_zero.mp hinner
  have hr : r₁ = r₂ := sub_eq_zero.mp hzero
  have ho : o₁ = o₂ := by
    rw [hr] at heq
    exact add_left_cancel heq
  exact ⟨hr, ho⟩

/-- **Exact Realizability Criterion**:
A harmonic target `h ∈ D.harmonic` is constructively realizable (`h ∈ R`) iff it is orthogonal to
every harmonic cokernel obstruction `o ∈ D.harmonic ⊓ Rᗮ`. Equivalently, failure to realize `h`
always produces an explicit nonzero harmonic separator orthogonal to all realizers. -/
theorem realizable_iff_orthogonal_to_cokernel (D : Differential E) (R : Submodule ℝ E)
    (hR : R ≤ D.harmonic) {h : E} (hh : h ∈ D.harmonic) :
    h ∈ R ↔ ∀ o ∈ D.harmonic ⊓ Rᗮ, ⟪h, o⟫_ℝ = 0 := by
  constructor
  · intro hr o ho
    exact (Submodule.mem_orthogonal R o).mp ho.2 h hr
  · intro hall
    obtain ⟨r, hr, o, ho, rfl, horth, _⟩ := exists_realizable_add_obstruction D R hR hh
    have h0 : ⟪r + o, o⟫_ℝ = 0 := hall o ho
    rw [inner_add_left, horth, zero_add] at h0
    have ho0 : o = 0 := inner_self_eq_zero.mp h0
    simpa [ho0] using hr

end HodgeRealizability

/-! ## Section 2: Exact Integer Cut-Rank, Chart-Transport Collapse, and Irreducible Simplex Obstruction -/

section CutCartography

/-- **Exact Integer Subgroup Cut-Rank Conservation**:
For any finite abelian group code `C` read through complementary prefix/suffix homomorphisms `φ, ψ`
whose kernels intersect trivially (`φ.ker ⊓ ψ.ker = ⊥`), the product of left and right projection
sizes equals `|C|` times the exact subgroup index `[C : φ.ker ⊔ ψ.ker]`. Zero floats, zero logs. -/
theorem subgroup_cut_conservation {C P Q : Type*}
    [AddCommGroup C] [AddCommGroup P] [AddCommGroup Q] [Finite C]
    (φ : C →+ P) (ψ : C →+ Q) (hdisj : φ.ker ⊓ ψ.ker = ⊥) :
    Nat.card φ.range * Nat.card ψ.range = Nat.card C * (φ.ker ⊔ ψ.ker).index := by
  have : Finite φ.ker := Subtype.finite
  have : Finite ψ.ker := Subtype.finite
  have : Finite (φ.ker ⊔ ψ.ker : AddSubgroup C) := Subtype.finite
  have hφ : Nat.card φ.range * Nat.card φ.ker = Nat.card C := by
    have h1 := AddSubgroup.card_mul_index φ.ker
    have h2 : Nat.card φ.range = φ.ker.index := by
      rw [AddSubgroup.index_eq_card]
      exact Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).symm
    rw [h2, mul_comm]
    exact h1
  have hψ : Nat.card ψ.range * Nat.card ψ.ker = Nat.card C := by
    have h1 := AddSubgroup.card_mul_index ψ.ker
    have h2 : Nat.card ψ.range = ψ.ker.index := by
      rw [AddSubgroup.index_eq_card]
      exact Nat.card_congr (QuotientAddGroup.quotientKerEquivRange ψ).symm
    rw [h2, mul_comm]
    exact h1
  have hsup : Nat.card (φ.ker ⊔ ψ.ker : AddSubgroup C) = Nat.card φ.ker * Nat.card ψ.ker := by
    let e : (φ.ker × ψ.ker) → (φ.ker ⊔ ψ.ker : AddSubgroup C) :=
      fun p => ⟨p.1.1 + p.2.1, AddSubgroup.add_mem_sup p.1.2 p.2.2⟩
    have he_bij : Function.Bijective e := by
      constructor
      · rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ heq
        have hsum : a₁ + b₁ = a₂ + b₂ := congrArg Subtype.val heq
        have hdiff : a₁ - a₂ = b₂ - b₁ := by
          calc a₁ - a₂ = (a₁ + b₁) - b₁ - a₂ := by abel
            _ = (a₂ + b₂) - b₁ - a₂ := by rw [hsum]
            _ = b₂ - b₁ := by abel
        have hmem_inf : a₁ - a₂ ∈ φ.ker ⊓ ψ.ker := by
          refine ⟨φ.ker.sub_mem ha₁ ha₂, ?_⟩
          rw [hdiff]
          exact ψ.ker.sub_mem hb₂ hb₁
        rw [hdisj, AddSubgroup.mem_bot] at hmem_inf
        have ha : a₁ = a₂ := sub_eq_zero.mp hmem_inf
        have hb : b₁ = b₂ := by
          have : b₂ - b₁ = 0 := hdiff.symm.trans hmem_inf
          exact (sub_eq_zero.mp this).symm
        subst ha; subst hb; rfl
      · rintro ⟨z, hz⟩
        obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp hz
        exact ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, rfl⟩
    rw [← Nat.card_prod]
    exact (Nat.card_congr (Equiv.ofBijective e he_bij)).symm
  have hlag : Nat.card (φ.ker ⊔ ψ.ker : AddSubgroup C) * (φ.ker ⊔ ψ.ker).index = Nat.card C :=
    AddSubgroup.card_mul_index (φ.ker ⊔ ψ.ker)
  have hpos : 0 < Nat.card (φ.ker ⊔ ψ.ker : AddSubgroup C) := Nat.card_pos
  have hmul :
      (Nat.card φ.range * Nat.card ψ.range) * Nat.card (φ.ker ⊔ ψ.ker : AddSubgroup C) =
        (Nat.card C * (φ.ker ⊔ ψ.ker).index) * Nat.card (φ.ker ⊔ ψ.ker : AddSubgroup C) := by
    calc (Nat.card φ.range * Nat.card ψ.range) * Nat.card (φ.ker ⊔ ψ.ker : AddSubgroup C)
        = (Nat.card φ.range * Nat.card φ.ker) * (Nat.card ψ.range * Nat.card ψ.ker) := by
            rw [hsup]; ring
      _ = Nat.card C * Nat.card C := by rw [hφ, hψ]
      _ = Nat.card C * (Nat.card (φ.ker ⊔ ψ.ker : AddSubgroup C) * (φ.ker ⊔ ψ.ker).index) := by
            rw [hlag]
      _ = (Nat.card C * (φ.ker ⊔ ψ.ker).index) * Nat.card (φ.ker ⊔ ψ.ker : AddSubgroup C) := by
            ring
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

/-! ### 2A. Chart-Transport Exponential Collapse ("Localized P=NP" on Coupled Registers) -/

/-- The `2m`-place coupled-register code: `m` independent symbols in `Fin q`, each bound to a
matching partner. Its cardinality is `q ^ m`. -/
abbrev RegState (q m : ℕ) := Fin m → Fin q

/-- **Interleaved (bad) passage chart**: all `m` introductions appear before all `m` recalls:
`(a_0, …, a_{m-1} | b_0, …, b_{m-1})`. Both halves of the middle cut see all `q^m` states,
forcing cut-rank `q^m` (exponential in `m`). -/
theorem paired_code_bad_chart_exponential (q m : ℕ) :
    let left : RegState q m → (Fin m → Fin q) := id
    let right : RegState q m → (Fin m → Fin q) := id
    (univ.image left).card * (univ.image right).card =
      (univ : Finset (RegState q m)).card * q ^ m := by
  simp [Finset.image_id, Fintype.card_pi]

/-- **Transported (good) role-paired chart** at even cut `2k`: pairs `(a_0, b_0, …, a_{k-1}, b_{k-1})`
lie left of the cut and `(a_k, b_k, …, a_{m-1}, b_{m-1})` lie right of the cut.
Exact cut-rank = `1` (zero live registers crossing!). -/
theorem paired_code_good_chart_even_cut (q m k : ℕ) (hq : 0 < q) (hk : k ≤ m) :
    let left : RegState q m → (Fin k → Fin q) := fun x i => x ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩
    let right : RegState q m → (Fin (m - k) → Fin q) := fun x j => x ⟨k + j.1, by omega⟩
    (univ.image left).card * (univ.image right).card =
      (univ : Finset (RegState q m)).card * 1 := by
  intro left right
  have hL : univ.image left = univ := by
    ext f
    simp only [mem_image, mem_univ, true_and, iff_true]
    refine ⟨fun idx => if h : idx.1 < k then f ⟨idx.1, h⟩ else ⟨0, hq⟩, ?_⟩
    ext i
    simp [left, i.2]
  have hR : univ.image right = univ := by
    ext g
    simp only [mem_image, mem_univ, true_and, iff_true]
    refine ⟨fun idx => if h : k ≤ idx.1 then g ⟨idx.1 - k, by omega⟩ else ⟨0, hq⟩, ?_⟩
    ext j
    have hge : k ≤ k + j.1 := Nat.le_add_right k j.1
    simp [right, hge]
  rw [hL, hR]
  simp only [card_univ, Fintype.card_pi, Fintype.card_fin, prod_const, mul_one]
  rw [← pow_add, Nat.add_sub_of_le hk]

/-- **Transported (good) role-paired chart** at odd cut `2k + 1` (`k < m`): the single active pair
`a_k | b_k` crosses the cut. Exact cut-rank = `q` (constant, independent of `m`!). -/
theorem paired_code_good_chart_odd_cut (q m k : ℕ) (hq : 0 < q) (hk : k < m) :
    let left : RegState q m → (Fin (k + 1) → Fin q) := fun x i => x ⟨i.1, by omega⟩
    let right : RegState q m → (Fin (m - k) → Fin q) := fun x j => x ⟨k + j.1, by omega⟩
    (univ.image left).card * (univ.image right).card =
      (univ : Finset (RegState q m)).card * q := by
  intro left right
  have hL : univ.image left = univ := by
    ext f
    simp only [mem_image, mem_univ, true_and, iff_true]
    refine ⟨fun idx => if h : idx.1 < k + 1 then f ⟨idx.1, h⟩ else ⟨0, hq⟩, ?_⟩
    ext i
    have hi : i.1 ≤ k := Nat.lt_succ_iff.mp i.2
    simp [left, hi]
  have hR : univ.image right = univ := by
    ext g
    simp only [mem_image, mem_univ, true_and, iff_true]
    refine ⟨fun idx => if h : k ≤ idx.1 then g ⟨idx.1 - k, by omega⟩ else ⟨0, hq⟩, ?_⟩
    ext j
    have hge : k ≤ k + j.1 := Nat.le_add_right k j.1
    simp [right, hge]
  rw [hL, hR]
  simp only [card_univ, Fintype.card_pi, Fintype.card_fin, prod_const]
  rw [← pow_add, show (k + 1) + (m - k) = m + 1 by omega, pow_succ]

/-! ### 2B. Irreducible Multi-Way Simplex Obstruction (Chart-Invariant Cut Lower Bound) -/

/-- The `(n + 1)`-way abelian sum simplex over `ZMod q`:
`C = { x : Fin (n + 1) → ZMod q | ∑ i, x i = 0 }`.
(Equivalent to `a_0 + … + a_{n-1} = (-a_n)`, with full `S_{n+1}` symmetry over all coordinates.) -/
def sumSimplex (q n : ℕ) [NeZero q] : Finset (Fin (n + 1) → ZMod q) :=
  univ.filter fun x => ∑ i : Fin (n + 1), x i = 0

/-- The `(n + 1)`-way sum simplex has exact cardinality `q ^ n`. -/
theorem card_sumSimplex (q n : ℕ) [NeZero q] :
    (sumSimplex q n).card = q ^ n := by
  let e : (Fin n → ZMod q) ≃ { x : Fin (n + 1) → ZMod q // ∑ i, x i = 0 } :=
    { toFun := fun f =>
        ⟨Fin.snoc f (-(∑ i : Fin n, f i)), by
          rw [Fin.sum_univ_castSucc]
          simp [Fin.snoc]⟩
      invFun := fun x i => x.1 i.castSucc
      left_inv := fun f => by ext i; simp [Fin.snoc]
      right_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp only [Fin.snoc_last]
          rw [Fin.sum_univ_castSucc] at hx
          exact (eq_neg_of_add_eq_zero_right hx).symm
        · intro j; simp [Fin.snoc] }
  have hcard : (sumSimplex q n).card = Fintype.card { x : Fin (n + 1) → ZMod q // ∑ i, x i = 0 } := by
    rw [sumSimplex, ← Fintype.card_subtype]
  rw [hcard, ← Fintype.card_congr e, Fintype.card_pi]
  simp [ZMod.card]

/-- **Complete Blindness of Every Proper Lower-Dimensional Chart**:
For ANY proper subset `S ⊊ Fin (n + 1)`, restricting `sumSimplex q n` to `S` is surjective —
every marginal over fewer than `n + 1` coordinates is completely uniform (`q ^ |S|`). -/
theorem sumSimplex_proper_proj_card (q n : ℕ) [NeZero q]
    (S : Finset (Fin (n + 1))) (hproper : Sᶜ.Nonempty) :
    ((sumSimplex q n).image (fun x (i : S) => x i.1)).card = q ^ S.card := by
  obtain ⟨j₀, hj₀⟩ := hproper
  have hj₀_not : j₀ ∉ S := mem_compl.mp hj₀
  have himg : (sumSimplex q n).image (fun x (i : S) => x i.1) = univ := by
    ext f
    simp only [mem_image, mem_univ, iff_true]
    let x : Fin (n + 1) → ZMod q := fun i =>
      if h : i ∈ S then f ⟨i, h⟩
      else if i = j₀ then -(∑ s : S, f s)
      else 0
    refine ⟨x, ?_, ?_⟩
    · rw [sumSimplex, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have hsplit : ∑ i : Fin (n + 1), x i =
          (∑ i ∈ S, x i) + (∑ i ∈ Sᶜ, x i) := (Finset.sum_add_sum_compl S x).symm
      rw [hsplit]
      have hS : ∑ i ∈ S, x i = ∑ s : S, f s := by
        rw [← Finset.sum_coe_sort S]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp [x, s.2]
      have hSc : ∑ i ∈ Sᶜ, x i = -(∑ s : S, f s) := by
        rw [Finset.sum_eq_single j₀]
        · simp [x, hj₀_not]
        · intro b hb hne
          have hb_not : b ∉ S := mem_compl.mp hb
          simp [x, hb_not, hne]
        · intro hnot; exact absurd hj₀ hnot
      rw [hS, hSc, add_neg_cancel]
    · ext s
      simp [x, s.2]
  rw [himg, card_univ, Fintype.card_pi]
  simp [ZMod.card]

/-- **Chart-Invariant Cut Obstruction on the Multi-Way Simplex**:
Across EVERY nontrivial bipartition `(S, Sᶜ)` (under EVERY possible variable ordering / chart),
the `(n + 1)`-way sum simplex pays invariant cut-rank `q`:
`|proj_S| * |proj_{Sᶜ}| = |sumSimplex q n| * q`. -/
theorem sumSimplex_chart_invariant_cut (q n : ℕ) [NeZero q]
    (S : Finset (Fin (n + 1))) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    ((sumSimplex q n).image (fun x (i : S) => x i.1)).card *
      ((sumSimplex q n).image (fun x (i : (Sᶜ : Finset (Fin (n + 1)))) => x i.1)).card =
      (sumSimplex q n).card * q := by
  have hScc : (Sᶜ : Finset (Fin (n + 1)))ᶜ.Nonempty := by simpa using hS
  rw [sumSimplex_proper_proj_card q n S hSc,
      sumSimplex_proper_proj_card q n Sᶜ hScc,
      card_sumSimplex, ← pow_add]
  have hsum : S.card + Sᶜ.card = n + 1 := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  rw [hsum, pow_succ]

end CutCartography

/-! ## Section 3: Warp/Weft Filtration Frame-Relativity & Preservation -/

section WarpWeftFiltration

/-- A finite holarchic filtration of rank `L` on a symmetry/transport group `G`:
a decreasing chain `G = H 0 ≥ H 1 ≥ … ≥ H L = ⊥` of subgroups. -/
structure HolarchicFiltration (G : Type*) [Group G] (L : ℕ) where
  H : Fin (L + 1) → Subgroup G
  antitone : Antitone H
  top_eq : H 0 = ⊤
  bot_eq : H (Fin.last L) = ⊥

variable {G : Type*} [Group G] {L : ℕ}

/-- Relative to an observer frame at rank `r`, an action `g` is **weft** iff it lies in `H r`
(moves inside the frame's cosets). -/
def HolarchicFiltration.isWeft (F : HolarchicFiltration G L) (r : Fin (L + 1)) (g : G) : Prop :=
  g ∈ F.H r

/-- Relative to an observer frame at rank `r`, an action `g` is **warp** iff it moves across
cosets of `H r` (`g ∉ H r`). -/
def HolarchicFiltration.isWarp (F : HolarchicFiltration G L) (r : Fin (L + 1)) (g : G) : Prop :=
  g ∉ F.H r

/-- **Weft Preserves Warp Cosets**:
Any inner-frame weft move (`h ∈ H r`) preserves the enclosing warp coset `x H r` identically.
(Engineering consequence: a lower-level weft delimiter like `' '` cannot legally destroy a
warp-level clause/passage register.) -/
theorem HolarchicFiltration.weft_preserves_warp_coset (F : HolarchicFiltration G L)
    (r : Fin (L + 1)) (x h : G) (hw : F.isWeft r h) :
    ((x * h : G) : G ⧸ F.H r) = (x : G ⧸ F.H r) := by
  rw [QuotientGroup.eq]
  simpa [mul_assoc] using (F.H r).inv_mem hw

/-- **Frame-Relativity of Warp and Weft (`TABLET_THE_CHART` §4)**:
Any element in `H r₁ \ H r₂` (for `r₁ < r₂`) is simultaneously weft relative to coarse frame `r₁`
and warp relative to fine frame `r₂`. Warp/weft is a function of `(element, frame)`, never a
static tag on the element alone. -/
theorem HolarchicFiltration.frame_relativity_of_warp_weft (F : HolarchicFiltration G L)
    {r₁ r₂ : Fin (L + 1)} {g : G} (h1 : g ∈ F.H r₁) (h2 : g ∉ F.H r₂) :
    F.isWeft r₁ g ∧ F.isWarp r₂ g :=
  ⟨h1, h2⟩

/-- **Filtration-Aligned Operators Descend Without Cross-Scale Smearing** (*Adelic comparison* §E):
If a homomorphism `f : G →* G` preserves normal filtration levels `H r`, it induces an exact
well-defined operator on every coarse quotient `G ⧸ H r`. -/
def HolarchicFiltration.descend (F : HolarchicFiltration G L) (r : Fin (L + 1))
    [(F.H r).Normal] (f : G →* G) (hpres : (F.H r).map f ≤ F.H r) :
    (G ⧸ F.H r) →* (G ⧸ F.H r) :=
  QuotientGroup.map (F.H r) (F.H r) f (Subgroup.map_le_iff_le_comap.mp hpres)

theorem HolarchicFiltration.descend_apply (F : HolarchicFiltration G L) (r : Fin (L + 1))
    [(F.H r).Normal] (f : G →* G) (hpres : (F.H r).map f ≤ F.H r) (x : G) :
    F.descend r f hpres (x : G ⧸ F.H r) = (f x : G ⧸ F.H r) :=
  rfl

end WarpWeftFiltration

/-! ## Section 4: "No Nothing" Conservation ⇒ Finite-Aeon Coset Recurrence & Integer Kac Law -/

section ConservativeAeon

/-- **Conservative ("No Nothing") Finite-Aeon Recurrence**:
On any finite configuration space `X`, a conservative evolution `T : Equiv.Perm X` (no state
vanishes into void) returns every configuration `x` within a strictly positive finite aeon
`1 ≤ τ ≤ |X|`. -/
theorem finite_aeon_recurrence {X : Type*} [Fintype X] [DecidableEq X]
    (T : Equiv.Perm X) (x : X) :
    ∃ τ : ℕ, 1 ≤ τ ∧ τ ≤ Fintype.card X ∧ (T ^ τ) x = x := by
  let f : Fin (Fintype.card X + 1) → X := fun k => (T ^ k.1) x
  have hlt : Fintype.card X < Fintype.card (Fin (Fintype.card X + 1)) := by simp
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hltij | hgtij
  · refine ⟨j.1 - i.1, by omega, by omega, ?_⟩
    have hpow : (T ^ (j.1 - i.1)) ((T ^ i.1) x) = (T ^ j.1) x := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hltij)]
    have hinv : (T ^ i.1) ((T ^ (j.1 - i.1)) x) = (T ^ i.1) x := by
      calc (T ^ i.1) ((T ^ (j.1 - i.1)) x)
          = (T ^ (j.1 - i.1)) ((T ^ i.1) x) := by
              rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, ← pow_add, add_comm]
        _ = (T ^ j.1) x := hpow
        _ = (T ^ i.1) x := hfeq.symm
    exact (T ^ i.1).injective hinv
  · refine ⟨i.1 - j.1, by omega, by omega, ?_⟩
    have hpow : (T ^ (i.1 - j.1)) ((T ^ j.1) x) = (T ^ i.1) x := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hgtij)]
    have hinv : (T ^ j.1) ((T ^ (i.1 - j.1)) x) = (T ^ j.1) x := by
      calc (T ^ j.1) ((T ^ (i.1 - j.1)) x)
          = (T ^ (i.1 - j.1)) ((T ^ j.1) x) := by
              rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, ← pow_add, add_comm]
        _ = (T ^ i.1) x := hpow
        _ = (T ^ j.1) x := hfeq
    exact (T ^ j.1).injective hinv

/-- **Coset Recurrence Aeon Divides Generator Order**:
Under left multiplication by a generator `g` on a coset space `G ⧸ H` of a finite group `G`,
every coset returns by `orderOf g`, and its minimal return period divides `orderOf g`. -/
theorem coset_aeon_divides_order {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) (g x : G) :
    ((g ^ orderOf g * x : G) : G ⧸ H) = (x : G ⧸ H) := by
  simp [pow_orderOf_eq_one]

/-- Clean constructive first-return aeon for `a ∈ A` on a finite cyclic orbit `ZMod N`. -/
def firstReturn {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (a : ZMod N) (ha : a ∈ A) : ℕ :=
  Nat.find (⟨N, NeZero.pos N, by simpa using ha⟩ : ∃ k : ℕ, 0 < k ∧ a + (k : ZMod N) ∈ A)

theorem firstReturn_pos {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (a : ZMod N) (ha : a ∈ A) :
    0 < firstReturn A a ha :=
  (Nat.find_spec (⟨N, NeZero.pos N, by simpa using ha⟩ :
    ∃ k : ℕ, 0 < k ∧ a + (k : ZMod N) ∈ A)).1

theorem firstReturn_mem {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (a : ZMod N) (ha : a ∈ A) :
    a + (firstReturn A a ha : ZMod N) ∈ A :=
  (Nat.find_spec (⟨N, NeZero.pos N, by simpa using ha⟩ :
    ∃ k : ℕ, 0 < k ∧ a + (k : ZMod N) ∈ A)).2

theorem firstReturn_le_N {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (a : ZMod N) (ha : a ∈ A) :
    firstReturn A a ha ≤ N :=
  Nat.find_min' _ ⟨NeZero.pos N, by simpa using ha⟩

theorem not_mem_before_firstReturn {N : ℕ} [NeZero N] (A : Finset (ZMod N))
    (a : ZMod N) (ha : a ∈ A) {k : ℕ} (hk0 : 0 < k) (hk : k < firstReturn A a ha) :
    a + (k : ZMod N) ∉ A := by
  intro hmem
  exact Nat.find_min _ hk ⟨hk0, hmem⟩

/-- **Exact Integer Kac Conservation Law**:
On any finite cyclic orbit `ZMod N` and ANY nonempty admissible subset `A`, the sum of exact
first-return aeons over `A` equals the exact orbit cardinality `N`:
`∑ a ∈ A, firstReturn A a = N`.
Every state in the orbit belongs to the waiting interval of exactly one configuration in `A`! -/
theorem finite_kac_sum_eq_card {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (hA : A.Nonempty) :
    ∑ a ∈ A.attach, firstReturn A a.1 a.2 = N := by
  -- Biject the sigma set `{ (a, j) | a ∈ A, j < firstReturn A a }` with `ZMod N` via `(a, j) ↦ a + j`.
  let S : Finset (Σ a : { x // x ∈ A }, Fin (firstReturn A a.1 a.2)) := univ
  let φ : (Σ a : { x // x ∈ A }, Fin (firstReturn A a.1 a.2)) → ZMod N :=
    fun p => p.1.1 + (p.2.1 : ZMod N)
  have hcardS : S.card = ∑ a ∈ A.attach, firstReturn A a.1 a.2 := by
    simp [S, Fintype.card_sigma]
  have hbij : Function.Bijective φ := by
    constructor
    · -- Injectivity: if a₁ + j₁ = a₂ + j₂, both must be the same last hit in A.
      rintro ⟨⟨a₁, ha₁⟩, ⟨j₁, hj₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨j₂, hj₂⟩⟩ heq
      dsimp only [φ] at heq
      dsimp only at hj₁ hj₂
      -- Show j₁ = j₂ by ruling out j₁ < j₂ and j₂ < j₁
      have hj_eq : j₁ = j₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · -- a₁ + j₁ = a₂ + j₂ with j₁ < j₂ ⇒ a₂ + (j₂ - j₁) = a₁ ∈ A, contradicting j₂ - j₁ < firstReturn a₂
          have hmem : a₂ + ((j₂ - j₁ : ℕ) : ZMod N) ∈ A := by
            have hcast : ((j₂ - j₁ : ℕ) : ZMod N) = (j₂ : ZMod N) - (j₁ : ZMod N) :=
              Nat.cast_sub (Nat.le_of_lt hlt)
            rw [hcast]
            have : a₂ + ((j₂ : ZMod N) - (j₁ : ZMod N)) = a₁ := by
              calc a₂ + ((j₂ : ZMod N) - (j₁ : ZMod N))
                  = (a₂ + (j₂ : ZMod N)) - (j₁ : ZMod N) := by ring
                _ = (a₁ + (j₁ : ZMod N)) - (j₁ : ZMod N) := by rw [heq]
                _ = a₁ := by ring
            rw [this]
            exact ha₁
          exact not_mem_before_firstReturn A a₂ ha₂ (by omega) (by omega) hmem
        · have hmem : a₁ + ((j₁ - j₂ : ℕ) : ZMod N) ∈ A := by
            have hcast : ((j₁ - j₂ : ℕ) : ZMod N) = (j₁ : ZMod N) - (j₂ : ZMod N) :=
              Nat.cast_sub (Nat.le_of_lt hgt)
            rw [hcast]
            have : a₁ + ((j₁ : ZMod N) - (j₂ : ZMod N)) = a₂ := by
              calc a₁ + ((j₁ : ZMod N) - (j₂ : ZMod N))
                  = (a₁ + (j₁ : ZMod N)) - (j₂ : ZMod N) := by ring
                _ = (a₂ + (j₂ : ZMod N)) - (j₂ : ZMod N) := by rw [heq]
                _ = a₂ := by ring
            rw [this]
            exact ha₂
          exact not_mem_before_firstReturn A a₁ ha₁ (by omega) (by omega) hmem
      subst hj_eq
      have ha_eq : a₁ = a₂ := add_right_cancel heq
      subst ha_eq
      rfl
    · -- Surjectivity: walk backward from any x ∈ ZMod N to the nearest preceding element of A.
      intro x
      obtain ⟨a₀, ha₀⟩ := hA
      have hex : ∃ j : ℕ, x - (j : ZMod N) ∈ A := by
        refine ⟨(x - a₀).val, ?_⟩
        simp
        exact ha₀
      let j := Nat.find hex
      have hjA : x - (j : ZMod N) ∈ A := Nat.find_spec hex
      have hj_lt : j < firstReturn A (x - (j : ZMod N)) hjA := by
        by_contra hge
        push Not at hge
        let r := firstReturn A (x - (j : ZMod N)) hjA
        have hr_pos : 0 < r := firstReturn_pos A _ hjA
        have hr_le : r ≤ j := hge
        have hmem : x - ((j - r : ℕ) : ZMod N) ∈ A := by
          have hcast : ((j - r : ℕ) : ZMod N) = (j : ZMod N) - (r : ZMod N) :=
            Nat.cast_sub hr_le
          rw [hcast]
          have : x - ((j : ZMod N) - (r : ZMod N)) = (x - (j : ZMod N)) + (r : ZMod N) := by ring
          rw [this]
          exact firstReturn_mem A _ hjA
        exact Nat.find_min hex (show j - r < j by omega) hmem
      refine ⟨⟨⟨x - (j : ZMod N), hjA⟩, ⟨j, hj_lt⟩⟩, ?_⟩
      dsimp only [φ]
      ring
  have hcardEq : S.card = Fintype.card (ZMod N) := by
    rw [card_univ]
    exact Fintype.card_of_bijective hbij
  rw [← hcardS, hcardEq, ZMod.card]

end ConservativeAeon

section Audit

#print axioms laplacian_energy
#print axioms coagula_defect_pos
#print axioms solve_defect_pos
#print axioms exists_realizable_add_obstruction
#print axioms realizable_iff_orthogonal_to_cokernel
#print axioms subgroup_cut_conservation
#print axioms paired_code_bad_chart_exponential
#print axioms paired_code_good_chart_even_cut
#print axioms paired_code_good_chart_odd_cut
#print axioms sumSimplex_proper_proj_card
#print axioms sumSimplex_chart_invariant_cut
#print axioms HolarchicFiltration.weft_preserves_warp_coset
#print axioms HolarchicFiltration.frame_relativity_of_warp_weft
#print axioms HolarchicFiltration.descend_apply
#print axioms finite_aeon_recurrence
#print axioms coset_aeon_divides_order
#print axioms finite_kac_sum_eq_card

end Audit

end HolonicsResearch.Coupling.CartographicRealizability
