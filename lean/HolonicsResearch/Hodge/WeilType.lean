import Mathlib

/-!
# Weil's plane is of type `(n, n)` exactly at signature `(n, n)`, and a chirp's graphs are the secant pair

[proved-standard] Source: the record of December 5 on Weil's plane and the secant pair
(`research/records/2026-12-05_WEILS_PLANE_IS_OF_TYPE_N_N_EXACTLY_AT_SIGNATURE_N_N_AND_TWO_CHIRPS_OF_THE_POLARIZATION_ARE_THE_SECANT_PAIR.md`),
steps 2a and 2b of landmark 2 of the plan for the five statements. Markman, *Cycles on abelian 2n-folds of Weil type from secant
sheaves on abelian n-folds* (arXiv 2502.03415 v2, read December 5 at source): `K = ℚ(√−d)` acts on an abelian `2n`-fold `A`; the
eigenspaces `W`, `W̄` of `√−d` each meet `H^{1,0}(A)` in an `n`-dimensional subspace; `⋀^{2n} W ⊕ ⋀^{2n} W̄` is a two-dimensional
`Gal(K/ℚ)`-stable subspace of `H^{2n}(A, K)` whose rational `(n, n)` classes are the Weil classes. The cohomology of an abelian
`n`-fold `X` is the spin representation of `V = H¹(X) ⊕ H¹(X̂)`, and `exp(λ·Θ)` is a pure spinor: its annihilator is a maximal
isotropic subspace.

What is proved.

1. **The torus on the top power** (`torus_det`): where `z` acts on `W^{1,0}` and `z̄` on `W^{0,1}`, with dimensions `a` and `b`,
   it acts on the top power of `W` by its determinant `z^a·z̄^b`.
2. **Type `(p, p)` is signature `(p, p)`** (`type_pp_iff`): `z^a·z̄^b = |z|^(2p)` for every `z ≠ 0` exactly when `a = b = p`. On
   the unit circle the reading is `z^(a−b)`, and `z = exp(πi/(a−b))` reads `−1`.
3. **Weil's plane** (`weil_plane_iff`): the plane's two lines, `⋀^{2n} W` of type `(a, b)` and `⋀^{2n} W̄` of type `(b, a)`, are
   both of type `(p, p)` exactly when `a = b = p`. So the Weil classes are Hodge classes at signature `(n, n)` and at no other.
4. **A chirp's graph is maximal isotropic** (`graph_isotropic_iff`, `finrank_graph`): on `U ⊕ U*` with the pairing
   `⟨(x, ξ), (y, η)⟩ = ξ(y) + η(x)`, the graph of `B : U → U*` is isotropic exactly when `B` is alternating, and its dimension is
   `dim U`, half of the whole. This graph is the annihilator of the pure spinor `exp(B)` (the record), and it is the image of
   `U ⊕ 0` under the shear `(x, ξ) ↦ (x, ξ + B x)`: the ring's chirp.
5. **Two chirps of the polarization are the secant pair** (`graph_inf_eq_bot_iff`, `graph_sup_eq_top`, `secant_pair`): two graphs
   meet only in zero exactly when `B − C` is injective, and then they split `U ⊕ U*`. For a nondegenerate `Θ` and `λ ≠ μ`, the
   graphs of `λ·Θ` and `μ·Θ` are transverse and complementary: the two points where the secant line meets the spinor variety.

Limits: the action of the spin group on the exterior algebra, and the statement that the annihilator of `exp(B)` is the graph,
are derived in the record, not here (Mathlib's exterior algebra has the contraction, but the two-line computation is not
built); the top power's action is read as the determinant, not built from `⋀`; nothing about sheaves, Orlov's equivalence or
semiregularity is stated.

Computational object: a receiver at the top power reads one character of the torus; a chirp moves the vacuum's annihilator by a
shear, and two chirps of one form give a split.

Consumers: atlas `hodge.weil-plane-is-type-n-n-at-signature-n-n`.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Holonics.Hodge.WeilType

open Module

/-! ## 1. The torus on the top power -/

/-- [proved-standard] **The torus on the top power**: acting by `z` on a space of dimension `a` and by `z̄` on one of dimension
`b`, the determinant is `z^a·z̄^b`. -/
theorem torus_det {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℂ W₁] [FiniteDimensional ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    [FiniteDimensional ℂ W₂] (z : ℂ) :
    LinearMap.det ((z • LinearMap.id : W₁ →ₗ[ℂ] W₁).prodMap (starRingEnd ℂ z • LinearMap.id : W₂ →ₗ[ℂ] W₂)) =
      z ^ finrank ℂ W₁ * starRingEnd ℂ z ^ finrank ℂ W₂ := by
  rw [LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id, mul_one, mul_one]

/-- On the unit circle the reading `z^a·z̄^b` is `exp((a − b)·θ·i)`. -/
theorem circle_reading (a b : ℕ) (θ : ℝ) :
    Complex.exp (θ * Complex.I) ^ a * starRingEnd ℂ (Complex.exp (θ * Complex.I)) ^ b =
      Complex.exp (((a : ℂ) - b) * θ * Complex.I) := by
  rw [← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- [proved-standard] **Type `(p, p)` is signature `(p, p)`**: `z^a·z̄^b = (z·z̄)^p` for every `z ≠ 0` exactly when `a = b = p`. -/
theorem type_pp_iff (a b p : ℕ) :
    (∀ z : ℂ, z ≠ 0 → z ^ a * starRingEnd ℂ z ^ b = (z * starRingEnd ℂ z) ^ p) ↔ a = p ∧ b = p := by
  constructor
  · intro h
    have hab : a + b = 2 * p := by
      have h2 := h 2 two_ne_zero
      have h2' : (2 : ℂ) ^ (a + b) = 2 ^ (2 * p) := by
        rw [pow_add, pow_mul]
        simpa [show starRingEnd ℂ 2 = 2 from map_ofNat _ 2, show (2 : ℂ) * 2 = 2 ^ 2 by norm_num] using h2
      have h2'' : (2 : ℕ) ^ (a + b) = 2 ^ (2 * p) := by exact_mod_cast h2'
      exact Nat.pow_right_injective le_rfl h2''
    have heq : a = b := by
      by_contra hne
      have hd : ((a : ℝ) - b) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
      set θ : ℝ := Real.pi / ((a : ℝ) - b)
      have hz : Complex.exp (θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      have h1 := h _ hz
      rw [circle_reading, ← Complex.exp_conj, ← Complex.exp_add] at h1
      have h0 : (θ : ℂ) * Complex.I + starRingEnd ℂ ((θ : ℂ) * Complex.I) = 0 := by
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
        ring
      rw [h0, Complex.exp_zero, one_pow] at h1
      have hπ : ((a : ℂ) - b) * (θ : ℂ) * Complex.I = Real.pi * Complex.I := by
        have : ((a : ℝ) - b) * θ = Real.pi := by
          simp only [θ]
          field_simp
        have hc : (((a : ℝ) - b : ℝ) : ℂ) * (θ : ℂ) = (Real.pi : ℂ) := by exact_mod_cast this
        push_cast at hc
        rw [hc]
      rw [hπ, Complex.exp_pi_mul_I] at h1
      norm_num at h1
    omega
  · rintro ⟨rfl, rfl⟩ z _
    rw [mul_pow]

/-- [proved-standard] **Weil's plane**: its two lines read `z^a·z̄^b` and `z^b·z̄^a`; both are of type `(p, p)` exactly when
`a = b = p`. -/
theorem weil_plane_iff (a b p : ℕ) :
    ((∀ z : ℂ, z ≠ 0 → z ^ a * starRingEnd ℂ z ^ b = (z * starRingEnd ℂ z) ^ p) ∧
        (∀ z : ℂ, z ≠ 0 → z ^ b * starRingEnd ℂ z ^ a = (z * starRingEnd ℂ z) ^ p)) ↔ a = p ∧ b = p := by
  rw [type_pp_iff, type_pp_iff]
  tauto

/-! ## 2. A chirp's graphs are the secant pair -/

section Graphs

variable {F U : Type*} [Field F] [AddCommGroup U] [Module F U]

/-- [definition] The split pairing on `U ⊕ U*`: `⟨(x, ξ), (y, η)⟩ = ξ(y) + η(x)`. -/
def pair (v w : U × Dual F U) : F := v.2 w.1 + w.2 v.1

/-- [proved-standard] **A chirp's graph is isotropic exactly when the chirp is alternating.** -/
theorem graph_isotropic_iff (B : U →ₗ[F] Dual F U) :
    (∀ v ∈ B.graph, ∀ w ∈ B.graph, pair v w = 0) ↔ ∀ x y, B x y = -B y x := by
  constructor
  · intro h x y
    have := h (x, B x) (by simp [LinearMap.mem_graph_iff]) (y, B y) (by simp [LinearMap.mem_graph_iff])
    simp only [pair] at this
    linear_combination this
  · intro h v hv w hw
    rw [LinearMap.mem_graph_iff] at hv hw
    simp only [pair, hv, hw, h w.1 v.1]
    ring

/-- [proved-standard] **The graph has half the dimension**: it is a copy of `U`. -/
theorem finrank_graph [FiniteDimensional F U] (B : U →ₗ[F] Dual F U) : finrank F B.graph = finrank F U := by
  rw [LinearMap.graph_eq_range_prod]
  exact LinearMap.finrank_range_of_inj (fun x y h => by simpa using congrArg Prod.fst h)

theorem finrank_whole [FiniteDimensional F U] : finrank F (U × Dual F U) = 2 * finrank F U := by
  rw [Module.finrank_prod, Subspace.dual_finrank_eq]
  ring

/-- [proved-standard] **Two graphs meet only in zero exactly when the difference is injective.** -/
theorem graph_inf_eq_bot_iff (B C : U →ₗ[F] Dual F U) :
    B.graph ⊓ C.graph = ⊥ ↔ LinearMap.ker (B - C) = ⊥ := by
  constructor
  · intro h
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hx' : B x = C x := sub_eq_zero.mp hx
    have hmem : (x, B x) ∈ B.graph ⊓ C.graph := ⟨by simp [LinearMap.mem_graph_iff], by
      simp [LinearMap.mem_graph_iff, hx']⟩
    rw [h, Submodule.mem_bot] at hmem
    exact congrArg Prod.fst hmem
  · intro h
    rw [eq_bot_iff]
    rintro ⟨x, ξ⟩ hv
    rw [Submodule.mem_inf] at hv
    obtain ⟨h1, h2⟩ := hv
    rw [LinearMap.mem_graph_iff] at h1 h2
    have hx : x = 0 := by
      rw [LinearMap.ker_eq_bot'] at h
      exact h x (by simp only [LinearMap.sub_apply]; rw [← h1, ← h2, sub_self])
    simp only at h1
    simp [Submodule.mem_bot, hx, h1]

/-- [proved-standard] **Two graphs whose difference is a bijection split the whole.** -/
theorem graph_sup_eq_top (B C : U →ₗ[F] Dual F U) (h : Function.Bijective (B - C)) : B.graph ⊔ C.graph = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, ξ⟩ -
  obtain ⟨a, ha⟩ := h.2 (ξ - C x)
  rw [Submodule.mem_sup]
  refine ⟨(a, B a), by simp [LinearMap.mem_graph_iff], (x - a, C (x - a)), by simp [LinearMap.mem_graph_iff], ?_⟩
  simp only [LinearMap.sub_apply] at ha
  refine Prod.ext (by simp) ?_
  simp only [Prod.snd_add, map_sub]
  rw [show B a + (C x - C a) = (B a - C a) + C x by abel, ha, sub_add_cancel]

/-- [proved-standard] **Two chirps of a nondegenerate form are the secant pair**: for `λ ≠ μ` the graphs of `λ·Θ` and `μ·Θ` are
transverse and together make `U ⊕ U*`. -/
theorem secant_pair [FiniteDimensional F U] (Θ : U →ₗ[F] Dual F U) (hΘ : LinearMap.ker Θ = ⊥) {l m : F} (hlm : l ≠ m) :
    (l • Θ).graph ⊓ (m • Θ).graph = ⊥ ∧ (l • Θ).graph ⊔ (m • Θ).graph = ⊤ := by
  have hdiff : l • Θ - m • Θ = (l - m) • Θ := (sub_smul l m Θ).symm
  have hinj : Function.Injective (l • Θ - m • Θ) := by
    rw [hdiff]
    intro x y hxy
    have h1 : (l - m) • Θ x = (l - m) • Θ y := hxy
    have h2 : Θ x = Θ y := smul_right_injective _ (sub_ne_zero.mpr hlm) h1
    exact (LinearMap.ker_eq_bot.mp hΘ) h2
  refine ⟨(graph_inf_eq_bot_iff _ _).mpr (LinearMap.ker_eq_bot.mpr hinj), graph_sup_eq_top _ _ ⟨hinj, ?_⟩⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp hinj

end Graphs

end Holonics.Hodge.WeilType
