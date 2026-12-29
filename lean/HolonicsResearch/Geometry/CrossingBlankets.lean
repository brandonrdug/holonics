import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic
import Holonics.Objects.Pairing
import Holonics.Objects.Orientation
import HolonicsResearch.Geometry.HolonicAlternatingGeometry
import HolonicsResearch.Geometry.TwoReflections

/-!
# Crossing Blankets, Relative `z`-Axis Identity, and 1 → 2 → 3 Orientation Emergence

Formalizes the geometric emergence ladder of Holonics' crossing-blanket ontology
(zero `sorry`, zero custom axioms, zero `native_decide`):

1. **Isolated Blanket — Unobservable `ℤ/2` Normal Gauge (`single_blanket_normal_unobservable`):**
   A single contoured 2D blanket `B` with unit normal `n ∈ ℝ³` (`{N, E, S, W}` tangent surface
   `B.tangent = n^⊥`) admits the ambient orthogonal Householder reflection
   `R_B = I - 2 n nᵀ` (`R_B² = I`, `R_Bᵀ R_B = I`, `det R_B = -1`). `R_B` acts as the
   *identity* on every tangent vector of `B` while mapping `+n ↦ -n` (`B.flip`). Hence an
   isolated blanket's transverse `z`-axis has no intrinsic sign — it is unoriented until crossed.
2. **Two Crossing Blankets — Oriented Crossing Bivector & `SO(3)` Rotor (`crossing_breaks_independent_Z2_to_diagonal`, `oblique_crossing_destroys_single_reflection`, `two_blanket_reflections_generate_SO3_rotation`):**
   When two transverse blankets `B₁, B₂` cross (`n₁ × n₂ ≠ 0`), their intersection line
   `ℓ = n₁ × n₂` lies in `B₁.tangent ∩ B₂.tangent` and carries the nonzero exterior crossing face
   `ω₁₂ = bivector3 n₁ n₂` (the `ℝ`-extension of `HolonicAlternatingGeometry.exteriorProduct`).
   - Flipping *one* blanket strictly negates `ω₁₂`, breaking independent `ℤ/2 × ℤ/2` down to the
     diagonal `ℤ/2` (`(B₁.flip, B₂.flip)` preserves `ω₁₂`): `z`-orientation is strictly **relative**.
   - On any oblique crossing (`n₁ · n₂ ≠ 0`), `R_{B₁}` ceases to preserve `B₂` at all.
   - Composing the two reflections produces an orientation-preserving rotation `R_{B₁} R_{B₂} ∈ SO(3)`
     (`det = +1`) fixing the crossing line `ℓ` pointwise, generating a dihedral rotor via
     `TwoReflections.dihedralHom`.
3. **Three Transverse Blankets — Global Chirality (`three_crossing_blankets_chirality`):**
   Three transverse blankets define the signed crossing volume `χ(B₁, B₂, B₃) = (n₁ × n₂) · n₃ = det[n₁, n₂, n₃]`,
   invariant under every `SO(3)` rotation (`det Q = +1`), strictly negated by every improper
   reflection (`det Q = -1`, including global `-I`), and strictly order-sensitive
   (`χ(B₂, B₁, B₃) = -χ(B₁, B₂, B₃)`).
4. **Irreversible Superposed Crossing Identity (`superposed_crossing_irreversible_identity`):**
   Superposing two non-collinear crossing signals across a resistive contact (`r > 0`)
   simultaneously dissipates strictly positive irreversible heat `r ‖u - v‖² > 0` and imprints
   an antisymmetric crossing face `bivector3 u v = -bivector3 v u ≠ 0`.
5. **Non-Orientable Blanket Loops (`reversing_blanket_loop_has_no_global_normal`):**
   Connects directly to `Objects.Orientation.reversing_closed_walk_has_no_orientation`: any closed
   cycle of blanket junctions with product of relative transition signs `-1` admits no global
   normal sign assignment.

No `sorry`, no custom axioms, no `native_decide`.
-/

set_option autoImplicit false
noncomputable section

namespace Holonics.Geometry.CrossingBlankets

open Matrix
open Holonics.Objects.Orientation

abbrev Vec3 := Fin 3 → ℝ
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

/-- 3D vector cross product on `Fin 3 → ℝ`. -/
def cross3 (u v : Vec3) : Vec3 :=
  ![u 1 * v 2 - u 2 * v 1,
    u 2 * v 0 - u 0 * v 2,
    u 0 * v 1 - u 1 * v 0]

/-- Antisymmetric exterior bivector `u ∧ v` in `Mat3` (`ℝ`-extension of
`HolonicAlternatingGeometry.exteriorProduct`). -/
def bivector3 (u v : Vec3) : Mat3 :=
  fun i j => u i * v j - u j * v i

lemma bivector3_eq_alternating_exterior (u v : Holonics.Fluid.NavierStokes.Space) :
    bivector3 u.ofLp v.ofLp =
      Holonics.Geometry.HolonicAlternatingGeometry.exteriorProduct u v := by
  ext i j
  rfl

lemma bivector3_swap (u v : Vec3) : bivector3 v u = -bivector3 u v := by
  ext i j; simp [bivector3]; ring

lemma bivector3_self (u : Vec3) : bivector3 u u = 0 := by
  ext i j; simp [bivector3]; ring

lemma cross3_anticomm (u v : Vec3) : cross3 v u = -cross3 u v := by
  funext i; fin_cases i <;> simp [cross3] <;> ring

lemma cross3_ne_zero_iff_bivector_ne_zero (u v : Vec3) :
    cross3 u v ≠ 0 ↔ bivector3 u v ≠ 0 := by
  constructor
  · intro h heq
    apply h
    have h12 : bivector3 u v 1 2 = 0 := congrFun (congrFun heq 1) 2
    have h20 : bivector3 u v 2 0 = 0 := congrFun (congrFun heq 2) 0
    have h01 : bivector3 u v 0 1 = 0 := congrFun (congrFun heq 0) 1
    simp only [bivector3] at h12 h20 h01
    funext i
    fin_cases i <;> simp [cross3, h12, h20, h01]
  · intro h heq
    apply h
    have h0 : cross3 u v 0 = 0 := congrFun heq 0
    have h1 : cross3 u v 1 = 0 := congrFun heq 1
    have h2 : cross3 u v 2 = 0 := congrFun heq 2
    simp only [cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [bivector3] <;> linarith

lemma dot_left_cross3 (u v : Vec3) : u ⬝ᵥ cross3 u v = 0 := by
  simp [dotProduct, cross3, Fin.sum_univ_three]; ring

lemma dot_right_cross3 (u v : Vec3) : v ⬝ᵥ cross3 u v = 0 := by
  simp [dotProduct, cross3, Fin.sum_univ_three]; ring

/-! ## Section 1. Isolated 2D Blanket and Its Unobservable `ℤ/2` Normal Gauge -/

/-- A 2D contoured blanket in `ℝ³` specified by a unit normal `normal` (`{N, E, S, W}` tangent
surface `tangent = normal^⊥`, unoriented `z`-axis along `±normal`). -/
structure Blanket where
  normal : Vec3
  unit : normal ⬝ᵥ normal = 1

/-- The 2D `{N, E, S, W}` tangent plane of a blanket `B`. -/
def Blanket.tangent (B : Blanket) : Submodule ℝ Vec3 where
  carrier := {v | B.normal ⬝ᵥ v = 0}
  add_mem' ha hb := by simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [dotProduct_add, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' c _ hv := by simp only [Set.mem_ofPred_eq] at hv ⊢; rw [dotProduct_smul, hv, smul_zero]

/-- Reversing the blanket's `z`-normal (`ℤ/2` reflection of orientation). -/
def Blanket.flip (B : Blanket) : Blanket where
  normal := -B.normal
  unit := by simp [B.unit]

theorem Blanket.flip_tangent (B : Blanket) : B.flip.tangent = B.tangent := by
  ext v; simp [Blanket.tangent, Blanket.flip]

/-- Ambient Householder reflection across the blanket `B`: `R_B(v) = v - 2 ⟨n, v⟩ n`. -/
def Blanket.reflectMat (B : Blanket) : Mat3 :=
  1 - (2 : ℝ) • Matrix.vecMulVec B.normal B.normal

theorem Blanket.reflectMat_mulVec (B : Blanket) (v : Vec3) :
    B.reflectMat *ᵥ v = v - (2 * (B.normal ⬝ᵥ v)) • B.normal := by
  ext i
  fin_cases i <;>
    simp [Blanket.reflectMat, vecMulVec_apply, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem Blanket.reflectMat_symm (B : Blanket) : B.reflectMatᵀ = B.reflectMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Blanket.reflectMat, vecMulVec_apply] <;> ring

theorem Blanket.reflectMat_involutive (B : Blanket) : B.reflectMat * B.reflectMat = 1 := by
  have hsq : Matrix.vecMulVec B.normal B.normal * Matrix.vecMulVec B.normal B.normal =
      Matrix.vecMulVec B.normal B.normal := by
    ext i j
    have hu := B.unit
    simp only [Matrix.mul_apply, vecMulVec_apply, dotProduct, Fin.sum_univ_three] at hu ⊢
    linear_combination (B.normal i * B.normal j) * hu
  unfold Blanket.reflectMat
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem Blanket.reflectMat_orthogonal (B : Blanket) : B.reflectMatᵀ * B.reflectMat = 1 := by
  rw [B.reflectMat_symm, B.reflectMat_involutive]

theorem Blanket.reflectMat_preserves_dot (B : Blanket) (u v : Vec3) :
    (B.reflectMat *ᵥ u) ⬝ᵥ (B.reflectMat *ᵥ v) = u ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, B.reflectMat_orthogonal, one_mulVec]

theorem Blanket.reflectMat_det (B : Blanket) : B.reflectMat.det = -1 := by
  have hu : B.normal 0 ^ 2 + B.normal 1 ^ 2 + B.normal 2 ^ 2 = 1 := by
    have h := B.unit
    simp [dotProduct, Fin.sum_univ_three] at h
    linarith
  rw [Matrix.det_fin_three]
  simp [Blanket.reflectMat, vecMulVec_apply]
  linear_combination (-2) * hu

/-- **Single-Blanket Normal Unobservability (`single_blanket_normal_unobservable`):**
On an isolated blanket `B`, the improper orthogonal reflection `R_B` (`det R_B = -1`) acts as the
exact identity on the entire `{N, E, S, W}` tangent surface `B.tangent` while exchanging `+n` and
`-n` (`B.flip`). No intrinsic tangent or metric observable can distinguish `+z` from `-z`. -/
theorem single_blanket_normal_unobservable (B : Blanket) :
    (∀ v ∈ B.tangent, B.reflectMat *ᵥ v = v) ∧
    B.reflectMat *ᵥ B.normal = B.flip.normal ∧
    B.reflectMat.det = -1 := by
  refine ⟨?_, ?_, B.reflectMat_det⟩
  · intro v hv
    rw [B.reflectMat_mulVec]
    have h0 : B.normal ⬝ᵥ v = 0 := hv
    rw [h0, mul_zero, zero_smul, sub_zero]
  · rw [B.reflectMat_mulVec, B.unit, mul_one]
    ext i
    simp [Blanket.flip]
    ring

/-- Flipping a blanket's normal is the `±1` orientation sign reversal of `Objects.Pairing`:
any flux pairing `n · J` negates under a single flip and stays invariant under joint flip. -/
theorem single_blanket_flux_pairing (B : Blanket) (J : Vec3) :
    B.flip.normal ⬝ᵥ J = -(B.normal ⬝ᵥ J) ∧ B.flip.normal ⬝ᵥ (-J) = B.normal ⬝ᵥ J := by
  simp [Blanket.flip]

/-! ## Section 2. Two Crossing Blankets: Relative Orientation, Bivector Face, and `SO(3)` Rotor -/

/-- Two blankets cross transversely when their normals are linearly independent (`n₁ × n₂ ≠ 0`). -/
def Transverse (B₁ B₂ : Blanket) : Prop :=
  cross3 B₁.normal B₂.normal ≠ 0

/-- The oriented crossing bivector face carried by the ordered intersection of two blankets. -/
def crossingBivector (B₁ B₂ : Blanket) : Mat3 :=
  bivector3 B₁.normal B₂.normal

/-- **Two Crossing Blankets Produce a Nonzero Crossing Line and Oriented Bivector Face:**
`ℓ = n₁ × n₂` lies simultaneously inside `B₁.tangent` and `B₂.tangent` and dualizes the nonzero
crossing bivector `ω₁₂ = bivector3 n₁ n₂`. -/
theorem two_crossing_blankets_bivector_and_line {B₁ B₂ : Blanket} (ht : Transverse B₁ B₂) :
    cross3 B₁.normal B₂.normal ∈ B₁.tangent ⊓ B₂.tangent ∧
    crossingBivector B₁ B₂ ≠ 0 ∧
    crossingBivector B₂ B₁ = -crossingBivector B₁ B₂ := by
  refine ⟨⟨dot_left_cross3 B₁.normal B₂.normal, dot_right_cross3 B₁.normal B₂.normal⟩, ?_, ?_⟩
  · exact (cross3_ne_zero_iff_bivector_ne_zero B₁.normal B₂.normal).mp ht
  · exact bivector3_swap B₁.normal B₂.normal

/-- **Relative Orientation Emergence (`crossing_breaks_independent_Z2_to_diagonal`):**
For two transverse crossing blankets, flipping *one* blanket strictly reverses the crossing face
(`ω₁₂ ↦ -ω₁₂ ≠ ω₁₂`), whereas flipping *both* leaves it unchanged (`(-1)(-1) = +1`). Thus the
normal orientation emerges strictly as a *relative* property of the crossing pair, not of either
blanket in isolation! -/
theorem crossing_breaks_independent_Z2_to_diagonal {B₁ B₂ : Blanket} (ht : Transverse B₁ B₂) :
    crossingBivector B₁.flip B₂ = -crossingBivector B₁ B₂ ∧
    crossingBivector B₁.flip B₂ ≠ crossingBivector B₁ B₂ ∧
    crossingBivector B₁ B₂.flip = -crossingBivector B₁ B₂ ∧
    crossingBivector B₁.flip B₂.flip = crossingBivector B₁ B₂ := by
  have hne : crossingBivector B₁ B₂ ≠ 0 :=
    (cross3_ne_zero_iff_bivector_ne_zero B₁.normal B₂.normal).mp ht
  have h1 : crossingBivector B₁.flip B₂ = -crossingBivector B₁ B₂ := by
    ext i j; simp [crossingBivector, Blanket.flip, bivector3]; ring
  have h2 : crossingBivector B₁ B₂.flip = -crossingBivector B₁ B₂ := by
    ext i j; simp [crossingBivector, Blanket.flip, bivector3]; ring
  have h12 : crossingBivector B₁.flip B₂.flip = crossingBivector B₁ B₂ := by
    ext i j; simp [crossingBivector, Blanket.flip, bivector3]
  refine ⟨h1, ?_, h2, h12⟩
  intro heq
  rw [h1] at heq
  apply hne
  ext i j
  have hij := congrFun (congrFun heq i) j
  change -(crossingBivector B₁ B₂ i j) = crossingBivector B₁ B₂ i j at hij
  simp only [Matrix.zero_apply]
  linarith

/-- **Oblique Crossing Destroys Single-Blanket Reflection Symmetry:**
Whenever two transverse blankets meet at a non-right angle (`n₁ · n₂ ≠ 0`), `B₁`'s reflection
`R_{B₁}` preserves neither `+n₂` nor `-n₂` — coupling breaks the isolated blanket's `ℤ/2` gauge. -/
theorem oblique_crossing_destroys_single_reflection {B₁ B₂ : Blanket}
    (ht : Transverse B₁ B₂) (hobl : B₁.normal ⬝ᵥ B₂.normal ≠ 0) :
    B₁.reflectMat *ᵥ B₂.normal ≠ B₂.normal ∧
    B₁.reflectMat *ᵥ B₂.normal ≠ -B₂.normal := by
  have hlin : ∀ c : ℝ, B₂.normal ≠ c • B₁.normal := by
    intro c heq
    apply ht
    rw [heq]
    funext i
    fin_cases i <;> simp [cross3] <;> ring
  constructor
  · intro heq
    rw [B₁.reflectMat_mulVec, sub_eq_self] at heq
    have hc : 2 * (B₁.normal ⬝ᵥ B₂.normal) = 0 := by
      have hd : ((2 * (B₁.normal ⬝ᵥ B₂.normal)) • B₁.normal) ⬝ᵥ B₁.normal = 0 := by
        rw [heq]; simp
      rw [smul_dotProduct, B₁.unit, smul_eq_mul, mul_one] at hd
      exact hd
    exact hobl (by linarith)
  · intro heq
    rw [B₁.reflectMat_mulVec] at heq
    apply hlin (B₁.normal ⬝ᵥ B₂.normal)
    ext i
    have hi := congrFun heq i
    change B₂.normal i - (2 * (B₁.normal ⬝ᵥ B₂.normal)) * B₁.normal i = -(B₂.normal i) at hi
    change B₂.normal i = (B₁.normal ⬝ᵥ B₂.normal) * B₁.normal i
    linarith

/-- The unit element of `Mat3ˣ` corresponding to a blanket's reflection `R_B`. -/
def Blanket.reflectUnit (B : Blanket) : Mat3ˣ where
  val := B.reflectMat
  inv := B.reflectMat
  val_inv := B.reflectMat_involutive
  inv_val := B.reflectMat_involutive

/-- **Two Crossing Blankets Generate an `SO(3)` Rotation & Dihedral Rotor About Their Crossing Line:**
`M = R_{B₁} R_{B₂}` is proper orthogonal (`Mᵀ M = I`, `det M = +1`), fixes the crossing line
`ℓ = n₁ × n₂` pointwise, and `(R_{B₁}, R_{B₂})` feeds `TwoReflections.dihedralHom` directly! -/
theorem two_blanket_reflections_generate_SO3_rotation (B₁ B₂ : Blanket) :
    let M : Mat3 := B₁.reflectMat * B₂.reflectMat
    Mᵀ * M = 1 ∧
    M.det = 1 ∧
    M *ᵥ cross3 B₁.normal B₂.normal = cross3 B₁.normal B₂.normal ∧
    B₁.reflectUnit * B₁.reflectUnit = 1 ∧
    B₂.reflectUnit * B₂.reflectUnit = 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B₁.reflectMatᵀ,
        B₁.reflectMat_orthogonal, Matrix.one_mul, B₂.reflectMat_orthogonal]
  · rw [Matrix.det_mul, B₁.reflectMat_det, B₂.reflectMat_det]; norm_num
  · rw [← Matrix.mulVec_mulVec]
    have h2 : B₂.reflectMat *ᵥ cross3 B₁.normal B₂.normal = cross3 B₁.normal B₂.normal :=
      (single_blanket_normal_unobservable B₂).1 _ (dot_right_cross3 B₁.normal B₂.normal)
    have h1 : B₁.reflectMat *ᵥ cross3 B₁.normal B₂.normal = cross3 B₁.normal B₂.normal :=
      (single_blanket_normal_unobservable B₁).1 _ (dot_left_cross3 B₁.normal B₂.normal)
    rw [h2, h1]
  · ext i j; exact congrFun (congrFun B₁.reflectMat_involutive i) j
  · ext i j; exact congrFun (congrFun B₂.reflectMat_involutive i) j

/-- The dihedral rotor group action generated by two crossing blankets (`TwoReflections.dihedralHom`). -/
def crossingDihedralHom (B₁ B₂ : Blanket) :
    DihedralGroup (orderOf (B₁.reflectUnit * B₂.reflectUnit)) →* Mat3ˣ :=
  Holonics.Geometry.TwoReflections.dihedralHom
    (two_blanket_reflections_generate_SO3_rotation B₁ B₂).2.2.2.1
    (two_blanket_reflections_generate_SO3_rotation B₁ B₂).2.2.2.2

/-! ## Section 3. Three Transverse Blankets: Global 3D Chirality & Irreversible Superposed Identity -/

/-- The signed crossing chirality of three ordered blankets: `χ(B₁, B₂, B₃) = (n₁ × n₂) · n₃`. -/
def chirality (B₁ B₂ B₃ : Blanket) : ℝ :=
  cross3 B₁.normal B₂.normal ⬝ᵥ B₃.normal

lemma chirality_eq_det (B₁ B₂ B₃ : Blanket) :
    chirality B₁ B₂ B₃ = (Matrix.of ![B₁.normal, B₂.normal, B₃.normal]).det := by
  rw [chirality, Matrix.det_fin_three]
  simp [cross3, dotProduct, Fin.sum_univ_three]
  ring

/-- **Three Transverse Blankets Establish Global Chirality (`three_crossing_blankets_chirality`):**
For any linear transform `Q : Mat3`, transforming all three blanket normals multiplies chirality by
`det Q`. Thus `chirality` is invariant under every `SO(3)` rotation (`det Q = +1`), strictly
negated by every improper reflection (`det Q = -1`, including global parity `-I`), and reverses
sign under swapping any two blankets. -/
theorem three_crossing_blankets_chirality (B₁ B₂ B₃ : Blanket) (Q : Mat3) :
    cross3 (Q *ᵥ B₁.normal) (Q *ᵥ B₂.normal) ⬝ᵥ (Q *ᵥ B₃.normal) = Q.det * chirality B₁ B₂ B₃ ∧
    chirality B₂ B₁ B₃ = -chirality B₁ B₂ B₃ := by
  constructor
  · have hmat :
        Matrix.of ![Q *ᵥ B₁.normal, Q *ᵥ B₂.normal, Q *ᵥ B₃.normal] =
        Matrix.of ![B₁.normal, B₂.normal, B₃.normal] * Qᵀ := by
      ext i j
      fin_cases i <;>
        simp [Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
    have hlhs :
        cross3 (Q *ᵥ B₁.normal) (Q *ᵥ B₂.normal) ⬝ᵥ (Q *ᵥ B₃.normal) =
        (Matrix.of ![Q *ᵥ B₁.normal, Q *ᵥ B₂.normal, Q *ᵥ B₃.normal]).det := by
      rw [Matrix.det_fin_three]
      simp [cross3, dotProduct, Fin.sum_univ_three]
      ring
    rw [hlhs, hmat, Matrix.det_mul, Matrix.det_transpose, mul_comm, chirality_eq_det]
  · rw [chirality, chirality, cross3_anticomm, neg_dotProduct]

/-- **Irreversible Relative Identity from Superposed Crossing Signals:**
When two crossing signals `u, v : Vec3` with non-vanishing crossing bivector (`bivector3 u v ≠ 0`)
superpose through a passive resistive contact (`r > 0`), the crossing simultaneously:
1. produces strictly positive irreversible heat `r * ‖u - v‖² > 0`, and
2. imprints a nonzero antisymmetric crossing face `bivector3 u v = -bivector3 v u ≠ 0`
   that permanently distinguishes `(u, v)` from `(v, u)`. -/
theorem superposed_crossing_irreversible_identity {u v : Vec3} {r : ℝ}
    (hr : 0 < r) (hcross : bivector3 u v ≠ 0) :
    0 < r * ((u - v) ⬝ᵥ (u - v)) ∧
    bivector3 u v ≠ 0 ∧
    bivector3 u v ≠ bivector3 v u := by
  have hne : u ≠ v := by
    intro heq
    rw [heq, bivector3_self] at hcross
    exact hcross rfl
  have hdiff_pos : 0 < (u - v) ⬝ᵥ (u - v) := by
    have hsum : (u - v) ⬝ᵥ (u - v) = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2 := by
      simp [dotProduct, Fin.sum_univ_three]; ring
    rw [hsum]
    have hnotall : ¬ (u 0 - v 0 = 0 ∧ u 1 - v 1 = 0 ∧ u 2 - v 2 = 0) := by
      rintro ⟨h0, h1, h2⟩
      apply hne
      funext i; fin_cases i
      · exact sub_eq_zero.mp h0
      · exact sub_eq_zero.mp h1
      · exact sub_eq_zero.mp h2
    by_contra hle
    push Not at hle
    apply hnotall
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1), sq_nonneg (u 2 - v 2)]
  refine ⟨mul_pos hr hdiff_pos, hcross, ?_⟩
  intro heq
  rw [bivector3_swap u v] at heq
  apply hcross
  ext i j
  have hij := congrFun (congrFun heq i) j
  change bivector3 u v i j = -(bivector3 u v i j) at hij
  simp only [Matrix.zero_apply]
  linarith

/-- **Non-Orientable Blanket Loops:** Any closed cycle of blanket transitions whose relative
orientation signs multiply to `-1` (odd reflection count) admits no globally consistent normal
sign assignment (direct instantiation of `Objects.Orientation.reversing_closed_walk_has_no_orientation`). -/
theorem reversing_blanket_loop_has_no_global_normal {k : ℕ}
    (cycle : Fin (k + 1) → Blanket) (rel : Fin (k + 1) → ℤ)
    (hrev : ∏ i, rel i = -1) :
    ¬ ∃ sign : Blanket → ℤ, (∀ B, sign B * sign B = 1) ∧
      ∀ i, sign (cycle i) * sign (cycle (i + 1)) = rel i :=
  reversing_closed_walk_has_no_orientation cycle rel hrev

end Holonics.Geometry.CrossingBlankets
