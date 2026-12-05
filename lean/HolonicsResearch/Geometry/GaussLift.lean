import Mathlib

/-!
# The quadratic Gauss sum lifts with the sign of the Frobenius rotation

[proved-standard] Source: the record of December 5 on the lift of the quadratic Gauss sum
(`research/records/2026-12-05_THE_QUADRATIC_GAUSS_SUM_LIFTS_TO_AN_EXTENSION_OF_DEGREE_M_WITH_THE_SIGN_OF_FROBENIUS_ROTATING_THE_M_CONJUGATES.md`),
step 6b of landmark 6 of the plan for the five statements. Hasse and Davenport's lifting relation, for the quadratic character:
on a finite field `K` of odd characteristic with an extension `L` of degree `m`,
`g(χ_L, ψ∘Tr) = (−1)^(m−1)·g(χ_K, ψ)^m`. Mathlib holds Gauss sums and the trace form and not this relation.

What is proved.

1. **Frobenius fixes the small field** (`fixed_of_pow_card`): `x^q = x` in `L` puts `x` in the image of `K`.
2. **The discriminant is the square of the conjugates' determinant** (`traceMatrix_map`, `discr_map`): with `V_(k,i) = b_i^(q^k)`,
   the trace matrix of a basis is `Vᵀ·V`.
3. **Frobenius rotates the conjugates** (`conj_det_pow`): `det(V)^q = (−1)^(m−1)·det(V)`, since raising to the `q`-th power
   moves each row of `V` to the next and the last to the first, and `sign(finRotate m) = (−1)^(m−1)`.
4. **The discriminant's square class is that sign** (`quadraticChar_discr`): `χ_K(disc) = (−1)^(m−1)` for every basis. For odd
   `m` the determinant is fixed by Frobenius, so it lies in `K`; for even `m` it changes sign, so its square is no square in `K`.
5. **One axis** (`sum_squares`, `sum_scaled`): `Σ_x f(x²) = Σ_z (1 + χ(z))·f(z)`, and `Σ_x ψ(w·x²) = χ(w)·Σ_x ψ(x²)` for `w ≠ 0`.
6. **The lift** (`trace_square_sum`): `Σ_(y ∈ L) ψ(Tr(y²)) = (−1)^(m−1)·(Σ_(x ∈ K) ψ(x²))^m`. The trace form is diagonal in an
   orthogonal basis (`LinearMap.BilinForm.exists_orthogonal_basis`), each axis gives `χ(w_i)·g`, and the product of the axes'
   characters is the character of the discriminant.
7. **As Gauss sums** (`squares_eq_gauss`, `trace_comp_ne_one`, `gauss_lift`): the same relation with the quadratic characters
   of `L` and `K` against `ψ∘Tr` and `ψ`.

Limits. Only the quadratic character. The general character, with the same sign, needs the L-function of the monic
polynomials (or Stickelberger), and is not stated. Characteristic two is excluded.

Computational object: a ring of `m` sites (the conjugates) turned by one step (Frobenius). The sign of the relation is the sign
of that rotation as a permutation. An odd ring turns by an even permutation and keeps the sign. An even ring turns by an odd
permutation and turns the sign over.

Consumers: atlas `motion.quadratic-gauss-sum-lifts-with-the-rotations-sign`.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Holonics.Geometry.GaussLift

open Finset Module Polynomial

section Frobenius

variable (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]

omit [Fintype L] in
/-- [proved-standard] What Frobenius fixes is the small field: `x^q = x` puts `x` in the image of `K`. -/
theorem fixed_of_pow_card {x : L} (hx : x ^ Fintype.card K = x) : ∃ c : K, algebraMap K L c = x := by
  classical
  by_contra hne
  push Not at hne
  set q := Fintype.card K with hqdef
  have hq : 1 < q := Fintype.one_lt_card
  have hx' : x ∉ univ.image (algebraMap K L) := by
    simp only [mem_image, mem_univ, true_and, not_exists]
    exact hne
  have hZ : (insert x (univ.image (algebraMap K L))).card = q + 1 := by
    rw [card_insert_of_notMem hx', card_image_of_injective _ (algebraMap K L).injective, card_univ]
  have hp0 : (X ^ q - X : L[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero L hq
  have hsub : (insert x (univ.image (algebraMap K L))).val ⊆ (X ^ q - X : L[X]).roots := by
    intro z hz
    rw [Polynomial.mem_roots hp0, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases mem_insert.mp (mem_val.mp hz) with rfl | hz
    · exact hx
    · obtain ⟨c, -, rfl⟩ := mem_image.mp hz
      rw [← map_pow, FiniteField.pow_card]
  have := Polynomial.card_le_degree_of_subset_roots hsub
  rw [hZ, FiniteField.X_pow_card_sub_X_natDegree_eq L hq] at this
  omega

variable {K L}

/-- [definition] The conjugates of a row: the entry `(k, i)` is `b_i^(q^k)`. -/
def conj (b : Fin (finrank K L) → L) : Matrix (Fin (finrank K L)) (Fin (finrank K L)) L :=
  fun k i => b i ^ (Fintype.card K ^ (k : ℕ))

/-- [proved-standard] The trace matrix is the conjugates' Gram matrix: `Tr(b_i b_j) = Σ_k b_i^(q^k) b_j^(q^k)`. -/
theorem traceMatrix_map (b : Fin (finrank K L) → L) :
    (Algebra.traceMatrix K b).map (algebraMap K L) = (conj b).transpose * conj b := by
  ext i j
  simp only [Matrix.map_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply, Matrix.mul_apply,
    Matrix.transpose_apply, conj]
  rw [FiniteField.algebraMap_trace_eq_sum_pow, ← Fin.sum_univ_eq_sum_range, Nat.card_eq_fintype_card]
  simp [mul_pow]

/-- [proved-standard] The discriminant is the square of the conjugates' determinant. -/
theorem discr_map (b : Fin (finrank K L) → L) : algebraMap K L (Algebra.discr K b) = (conj b).det ^ 2 := by
  rw [Algebra.discr_def, RingHom.map_det, RingHom.mapMatrix_apply, traceMatrix_map, Matrix.det_mul,
    Matrix.det_transpose, sq]

theorem pow_pow_mod (x : L) (n : ℕ) :
    x ^ (Fintype.card K ^ n) = x ^ (Fintype.card K ^ (n % finrank K L)) := by
  have hL : ∀ t : ℕ, x ^ ((Fintype.card K ^ finrank K L) ^ t) = x := by
    intro t
    rw [← Module.card_eq_pow_finrank (K := K) (V := L)]
    exact FiniteField.pow_card_pow t x
  conv_lhs => rw [← Nat.div_add_mod n (finrank K L), pow_add, pow_mul, pow_mul, hL]

/-- [proved-standard] **Frobenius rotates the conjugates:** `det(conj)^q = (−1)^(m−1)·det(conj)`, the sign of the rotation of
`m` rows. -/
theorem conj_det_pow (b : Fin (finrank K L) → L) :
    (conj b).det ^ Fintype.card K = (-1) ^ (finrank K L - 1) * (conj b).det := by
  set φ := FiniteField.frobeniusAlgEquivOfAlgebraic K L
  have hφ : ∀ x, φ x = x ^ Fintype.card K := fun x => rfl
  have hrot : (conj b).map φ = (conj b).submatrix (finRotate (finrank K L)) id := by
    ext k i
    simp only [Matrix.map_apply, Matrix.submatrix_apply, id, conj, hφ]
    rw [← pow_mul, ← pow_succ, pow_pow_mod (K := K) (b i) ((k : ℕ) + 1),
      pow_pow_mod (K := K) (b i) (finRotate (finrank K L) k : ℕ)]
    congr 2
    rcases Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := K) (M := L)).ne' with ⟨n, hn⟩
    revert k
    rw [hn]
    intro k
    rw [finRotate_apply, Fin.val_add_one]
    split_ifs with h
    · subst h
      simp [Fin.val_last]
    · have := Fin.val_lt_last h
      rw [Nat.mod_eq_of_lt (by omega : (k : ℕ) + 1 < n + 1)]
  rw [← hφ, AlgEquiv.map_det, AlgEquiv.mapMatrix_apply, hrot, Matrix.det_permute, sign_finRotate]
  push_cast
  ring

end Frobenius

section Sign

variable {K L : Type*} [Field K] [Fintype K] [DecidableEq K] [Field L] [Fintype L] [Algebra K L]

/-- [proved-standard] **The discriminant's square class is the rotation's sign:** for any basis, the quadratic character of
the discriminant of `L/K` is `(−1)^(m−1)`, `m = [L : K]`. -/
theorem quadraticChar_discr (hK : ringChar K ≠ 2) (b : Basis (Fin (finrank K L)) K L) :
    quadraticChar K (Algebra.discr K b) = (-1) ^ (finrank K L - 1) := by
  classical
  set d := (conj (⇑b)).det with hd
  have h2 : algebraMap K L (Algebra.discr K b) = d ^ 2 := discr_map _
  have hdisc : Algebra.discr K b ≠ 0 := Algebra.discr_not_zero_of_basis K b
  have hfrob : d ^ Fintype.card K = (-1) ^ (finrank K L - 1) * d := conj_det_pow _
  have hL2 : (2 : L) ≠ 0 := Ring.two_ne_zero (by rw [← Algebra.ringChar_eq K L]; exact hK)
  have hd0 : d ≠ 0 := by
    intro h0
    apply hdisc
    apply (algebraMap K L).injective
    rw [h2, h0, map_zero]
    ring
  rcases Nat.even_or_odd (finrank K L - 1) with he | ho
  · rw [he.neg_one_pow, one_mul] at hfrob
    rw [he.neg_one_pow]
    obtain ⟨c, hc⟩ := fixed_of_pow_card K L hfrob
    refine (quadraticChar_one_iff_isSquare hdisc).mpr ⟨c, ?_⟩
    apply (algebraMap K L).injective
    rw [h2, map_mul, hc, sq]
  · rw [ho.neg_one_pow, neg_one_mul] at hfrob
    rw [ho.neg_one_pow]
    refine quadraticChar_neg_one_iff_not_isSquare.mpr ?_
    rintro ⟨c, hc⟩
    set a := algebraMap K L c
    have ha : a ^ Fintype.card K = a := by rw [← map_pow, FiniteField.pow_card]
    have hq : Odd (Fintype.card K) := Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hK)
    have hda : (d - a) * (d + a) = 0 := by
      have : d ^ 2 = a ^ 2 := by rw [← h2, hc, map_mul, sq]
      linear_combination this
    have hself : d = -d := by
      rcases mul_eq_zero.mp hda with h | h
      · have hda' : d = a := sub_eq_zero.mp h
        rw [← hfrob, hda', ha]
      · have hda' : d = -a := eq_neg_of_add_eq_zero_left h
        rw [← hfrob, hda', hq.neg_pow, ha]
    have : (2 : L) * d = 0 := by linear_combination hself
    exact hd0 ((mul_eq_zero.mp this).resolve_left hL2)

end Sign

section Sums

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {R : Type*} [CommRing R] [IsDomain R]

omit [Fintype K] [DecidableEq K] [IsDomain R] in
theorem char_sum {ι : Type*} (ψ : AddChar K R) (s : Finset ι) (f : ι → K) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

omit [IsDomain R] in
/-- [proved-standard] A sum over squares is a sum weighted by `1 + χ`. -/
theorem sum_squares (hK : ringChar K ≠ 2) (f : K → R) :
    ∑ x : K, f (x * x) = ∑ z : K, (((quadraticChar K z : ℤ) : R) + 1) * f z := by
  rw [← Finset.sum_fiberwise (s := univ) (g := fun x : K => x * x) (f := fun x => f (x * x))]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hc := quadraticChar_card_sqrts hK z
  have e : ∑ x ∈ univ.filter (fun x : K => x * x = z), f (x * x) =
      ((univ.filter (fun x : K => x * x = z)).card : R) * f z := by
    rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]), Finset.sum_const, nsmul_eq_mul]
  rw [e]
  congr 1
  have hset : {x : K | x ^ 2 = z}.toFinset = univ.filter (fun x : K => x * x = z) := by
    ext x; simp [sq]
  rw [hset] at hc
  have := congrArg (Int.cast : ℤ → R) hc
  push_cast at this
  exact this

/-- [proved-standard] **A scaled square sum is the square sum times the character:** `Σ_x ψ(w·x²) = χ(w)·Σ_x ψ(x²)` for
`w ≠ 0` and `ψ` nontrivial. -/
theorem sum_scaled (hK : ringChar K ≠ 2) (ψ : AddChar K R) (hψ : ψ ≠ 1) {w : K} (hw : w ≠ 0) :
    ∑ x : K, ψ (w * (x * x)) = ((quadraticChar K w : ℤ) : R) * ∑ x : K, ψ (x * x) := by
  set G : R := ∑ u : K, ((quadraticChar K u : ℤ) : R) * ψ u
  have key : ∀ v : K, v ≠ 0 → ∑ x : K, ψ (v * (x * x)) = ((quadraticChar K v : ℤ) : R) * G := by
    intro v hv
    rw [sum_squares hK (fun z => ψ (v * z))]
    simp only [add_mul, one_mul, Finset.sum_add_distrib]
    have h0 : ∑ z : K, ψ (v * z) = 0 := by
      rw [Fintype.sum_bijective (fun z => v * z) (mulLeft_bijective₀ v hv) _ (fun u => ψ u) (fun _ => rfl)]
      exact AddChar.sum_eq_zero_of_ne_one hψ
    rw [h0, add_zero]
    have hs : ∑ z : K, ((quadraticChar K z : ℤ) : R) * ψ (v * z) =
        ∑ u : K, ((quadraticChar K (v⁻¹ * u) : ℤ) : R) * ψ u := by
      refine Fintype.sum_bijective (fun z => v * z) (mulLeft_bijective₀ v hv) _ _ (fun z => ?_)
      rw [← mul_assoc, inv_mul_cancel₀ hv, one_mul]
    rw [hs]
    have hinv : ∀ u, quadraticChar K (v⁻¹ * u) = quadraticChar K v * quadraticChar K u := by
      intro u
      rw [map_mul]
      congr 1
      have h1 : quadraticChar K v ^ 2 = 1 := quadraticChar_sq_one hv
      have h2 : quadraticChar K v⁻¹ * quadraticChar K v = 1 := by rw [← map_mul, inv_mul_cancel₀ hv, map_one]
      calc quadraticChar K v⁻¹ = quadraticChar K v⁻¹ * quadraticChar K v ^ 2 := by rw [h1, mul_one]
        _ = quadraticChar K v := by rw [sq, ← mul_assoc, h2, one_mul]
    simp only [hinv, Int.cast_mul, mul_assoc]
    rw [← Finset.mul_sum]
  rw [key w hw]
  have h1 := key 1 one_ne_zero
  simp only [one_mul, map_one, Int.cast_one] at h1
  rw [h1]

end Sums

section Lift

variable {K L : Type*} [Field K] [Fintype K] [DecidableEq K] [Field L] [Fintype L] [Algebra K L]
variable {R : Type*} [CommRing R] [IsDomain R]

/-- [proved-standard] **Hasse and Davenport for the quadratic character:** for a finite field `K` of odd characteristic, an
extension `L` of degree `m` and a nontrivial additive character `ψ` of `K`,
`Σ_(y ∈ L) ψ(Tr(y²)) = (−1)^(m−1)·(Σ_(x ∈ K) ψ(x²))^m`. The trace form diagonalizes in an orthogonal basis, each axis gives
`χ(w)·g`, and the product of the axes' characters is the character of the discriminant, which is the sign of Frobenius
rotating the `m` conjugates. -/
theorem trace_square_sum (hK : ringChar K ≠ 2) (ψ : AddChar K R) (hψ : ψ ≠ 1) :
    ∑ y : L, ψ (Algebra.trace K L (y * y)) = (-1) ^ (finrank K L - 1) * (∑ x : K, ψ (x * x)) ^ finrank K L := by
  classical
  let : Invertible (2 : K) := invertibleOfNonzero (Ring.two_ne_zero hK)
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.mp (Algebra.traceForm_isSymm K (S := L)))
  set w : Fin (finrank K L) → K := fun i => Algebra.trace K L (v i * v i) with hw
  -- the trace form is diagonal in `v`
  have hdiag : Algebra.traceMatrix K (⇑v) = Matrix.diagonal w := by
    ext i j
    rw [Algebra.traceMatrix_apply, Matrix.diagonal_apply]
    split_ifs with h
    · rw [h]; rfl
    · exact hv h
  have hdisc : Algebra.discr K v = ∏ i, w i := by rw [Algebra.discr_def, hdiag, Matrix.det_diagonal]
  have hw0 : ∀ i, w i ≠ 0 := by
    intro i h0
    have := Algebra.discr_not_zero_of_basis K v
    rw [hdisc] at this
    exact this (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  -- the quadratic form in the coordinates of `v`
  have hQ : ∀ c : Fin (finrank K L) → K,
      Algebra.trace K L (v.equivFun.symm c * v.equivFun.symm c) = ∑ i, w i * (c i * c i) := by
    intro c
    rw [← Algebra.traceForm_apply, Basis.equivFun_symm_apply]
    simp only [map_sum, LinearMap.map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [Algebra.traceForm_apply, hw]; ring
    · intro j _ hji
      rw [show (Algebra.traceForm K L) (v j) (v i) = 0 from hv hji, mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [← Fintype.sum_equiv v.equivFun.symm (fun c => ψ (Algebra.trace K L (v.equivFun.symm c * v.equivFun.symm c)))
    _ (fun _ => rfl)]
  simp only [hQ, char_sum]
  rw [← Fintype.prod_sum (fun i (x : K) => ψ (w i * (x * x)))]
  simp only [fun i => sum_scaled hK ψ hψ (hw0 i)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [← Int.cast_prod, ← map_prod, ← hdisc, quadraticChar_discr hK v]
  push_cast
  rfl

/-- [proved-standard] On a finite field of odd characteristic, the sum of a nontrivial additive character over the squares
is its quadratic Gauss sum: `Σ_y φ(y²) = Σ_y χ(y)·φ(y)`. -/
theorem squares_eq_gauss {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2) (φ : AddChar F R)
    (hφ : φ ≠ 1) : ∑ y : F, φ (y * y) = ∑ y : F, ((quadraticChar F y : ℤ) : R) * φ y := by
  rw [sum_squares hF (fun z => φ z)]
  simp only [add_mul, one_mul, Finset.sum_add_distrib, AddChar.sum_eq_zero_of_ne_one hφ, add_zero]

omit [DecidableEq K] [IsDomain R] in
/-- [proved-standard] The trace reaches every element of the small field, so a nontrivial character stays nontrivial
after it. -/
theorem trace_comp_ne_one (ψ : AddChar K R) (hψ : ψ ≠ 1) :
    ψ.compAddMonoidHom (Algebra.trace K L).toAddMonoidHom ≠ 1 := by
  obtain ⟨a, ha⟩ := AddChar.ne_one_iff.mp hψ
  obtain ⟨n, hn⟩ : ∃ n : L, Algebra.trace K L n ≠ 0 := by
    by_contra h
    push Not at h
    have := (traceForm_nondegenerate K L).1 1 (fun m => by rw [Algebra.traceForm_apply, one_mul]; exact h m)
    exact one_ne_zero this
  refine AddChar.ne_one_iff.mpr ⟨(a / Algebra.trace K L n) • n, ?_⟩
  simp only [AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe, LinearMap.map_smul, smul_eq_mul,
    div_mul_cancel₀ a hn]
  exact ha

/-- [proved-standard] **The quadratic Gauss sum lifts with the rotation's sign** (Hasse and Davenport for the quadratic
character): `g(χ_L, ψ∘Tr) = (−1)^(m−1)·g(χ_K, ψ)^m`, with `χ_L` and `χ_K` the quadratic characters of the two fields. -/
theorem gauss_lift [DecidableEq L] (hK : ringChar K ≠ 2) (ψ : AddChar K R) (hψ : ψ ≠ 1) :
    ∑ y : L, ((quadraticChar L y : ℤ) : R) * ψ (Algebra.trace K L y) =
      (-1) ^ (finrank K L - 1) * (∑ x : K, ((quadraticChar K x : ℤ) : R) * ψ x) ^ finrank K L := by
  have hL : ringChar L ≠ 2 := by rw [← Algebra.ringChar_eq K L]; exact hK
  have h1 := squares_eq_gauss hL (ψ.compAddMonoidHom (Algebra.trace K L).toAddMonoidHom) (trace_comp_ne_one ψ hψ)
  have h2 := squares_eq_gauss hK ψ hψ
  simp only [AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe] at h1
  rw [← h1, ← h2, trace_square_sum hK ψ hψ]

end Lift

end Holonics.Geometry.GaussLift
