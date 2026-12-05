import Mathlib
import HolonicsResearch.Geometry.RingFold

/-!
# A ring's gauge theory in two dimensions, by modes: a Wilson loop reads `(λ_j / λ_0)^area` at every coupling

[proved-standard] Source: the record of December 5 on the ring's gauge theory
(`research/records/2026-12-05_A_RINGS_GAUGE_THEORY_IN_TWO_DIMENSIONS_READS_EACH_LOOP_AS_A_MODES_MULTIPLE_RAISED_TO_ITS_AREA.md`),
step 5a of landmark 5 of the plan for the five statements. The gauge group is a ring of `n` sites. In two dimensions with a free
boundary a gauge can be fixed so that the plaquettes are independent, each carrying a value `a` of the ring with weight `w(a)`
(the coupling is in `w`). A loop that encloses `A` plaquettes reads the sum of their values, and the loop of charge `j` reads the
character `ψ(j·sum)`.

What is proved.

1. **The loop's sum is a power** (`loopSum_eq`): the sum over every value of the `A` plaquettes of their weights times
   `ψ(j·sum)` is `λ_j^A`, with `λ_j = Σ_a ψ(j·a)·w(a)`. The partition function is `λ_0^A` (`partition_eq`), so the loop's
   expectation is `(λ_j / λ_0)^A` (`wilson_eq`), and for an `a × b` rectangle the exponent is the area `a·b` at every coupling
   (`wilson_rectangle`): the strong-coupling exponent of `Gauge/CurvatureAndGap.theWilsonExponentIsTheArea` holds exactly, with
   the base computed.
2. **`λ_j` is the multiple of a mode** (`modeWeight_eq_convolve`): one transfer step is the convolution by `w` on the ring, and it
   carries the mode of charge `−j` to `λ_j` times itself (`Geometry/RingFold.convolve_mode`).
3. **The two ends of the coupling** (`modeWeight_uniform`, `modeWeight_single`): a uniform weight (infinite coupling) gives
   `λ_j = 0` for every charge the character sees, so every such loop reads zero; a weight at one site (zero coupling) gives
   `λ_j = λ_0`, so nothing decays: the free coupling has no gap.
4. **No loop grows, and the gap is strict** (`norm_modeWeight_le`, `norm_modeWeight_lt`): for a nonnegative weight and a
   character into the complex numbers, `‖λ_j‖ ≤ λ_0`, and `‖λ_j‖ < λ_0` when the weight is positive at two sites the character
   of charge `j` tells apart (the strict triangle inequality), so the string tension `log(λ_0 / ‖λ_j‖)` of that charge is
   positive.

5. **Summing the links frees the plaquettes** (`chain_sum`, `rect_sum`, `lattice_wilson`, `stokes_rect`): on an `a × b`
   rectangle of links, the sum over every value of the `a·(b+1) + (a+1)·b` links of a product of functions of each plaquette's
   curvature is `n^(a·(b+1) + b)` times the product of their sums; so the loop around any region `S` of plaquettes reads
   `n^(a·(b+1) + b)·λ_j^|S|·λ_0^(a·b − |S|)`, and the curvatures of all plaquettes sum to the boundary links read
   counterclockwise. The power is the corners less one: the gauge. (Added on December 5 on the Fable thread's read, which
   noted that `loopSum` takes the plaquettes as independent in its definition; the record
   `research/records/2026-12-05_A_MOVES_LOOPS_ON_THE_COSETS_ARE_A_CLASS_FUNCTION_SUMMED_OVER_THE_SUBGROUP_AND_TWO_COPRIME_RINGS_GAUSS_SUMS_READ_THE_RECIPROCITY_SIGN.md`
   holds it.)

Limits. `loopSum` itself is defined on independent plaquettes; the step from links to plaquettes is proved for a rectangle
(`lattice_wilson`) and not for other regions or surfaces. The ring is abelian: its gauge theory has no curvature term, which is
the plan's discriminator for four dimensions (landmark 5, step 5d).

Computational object: a stack of independent receivers (the plaquettes), read through one character; the read of the stack is the
product of the reads, so a loop's receipt is the mode's multiple raised to the area it encloses.

Consumers: atlas `ym.ring-gauge-loop-is-a-modes-multiple-to-the-area`.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Holonics.Gauge.RingGauge

open Holonics.Geometry.RingFold

variable {n : ℕ} [NeZero n]

section Ring

variable {R : Type*} [CommRing R]

omit [NeZero n] in
theorem char_sum {ι : Type*} (ψ : AddChar (ZMod n) R) (s : Finset ι) (f : ι → ZMod n) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- [definition] The multiple of charge `j`: `λ_j = Σ_a ψ(j·a)·w(a)`. -/
def modeWeight (ψ : AddChar (ZMod n) R) (w : ZMod n → R) (j : ZMod n) : R := ∑ a, ψ (j * a) * w a

/-- [definition] The loop of charge `j` around `A` independent plaquettes, summed over every value of the plaquettes. -/
def loopSum (ψ : AddChar (ZMod n) R) (w : ZMod n → R) (A : ℕ) (j : ZMod n) : R :=
  ∑ x : Fin A → ZMod n, (∏ i, w (x i)) * ψ (j * ∑ i, x i)

/-- [proved-standard] **The loop's sum is the multiple raised to the area.** -/
theorem loopSum_eq (ψ : AddChar (ZMod n) R) (w : ZMod n → R) (A : ℕ) (j : ZMod n) :
    loopSum ψ w A j = modeWeight ψ w j ^ A := by
  unfold loopSum modeWeight
  have h : ∀ x : Fin A → ZMod n, (∏ i, w (x i)) * ψ (j * ∑ i, x i) = ∏ i, (ψ (j * x i) * w (x i)) := by
    intro x
    rw [Finset.mul_sum, char_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => mul_comm _ _
  rw [Finset.sum_congr rfl fun x _ => h x, ← Fintype.prod_sum (fun (_ : Fin A) a => ψ (j * a) * w a)]
  simp

/-- [proved-standard] The partition function is `λ_0^A`. -/
theorem partition_eq (ψ : AddChar (ZMod n) R) (w : ZMod n → R) (A : ℕ) :
    loopSum ψ w A 0 = (∑ a, w a) ^ A := by
  rw [loopSum_eq]
  simp [modeWeight]

/-- [proved-standard] **One transfer step carries the mode of charge `−j` to `λ_j` times itself.** -/
theorem modeWeight_eq_convolve (ψ : AddChar (ZMod n) R) (w : ZMod n → R) (j x : ZMod n) :
    convolve w (fun y => ψ (-j * y)) x = modeWeight ψ w j * ψ (-j * x) := by
  rw [convolve_mode ψ w (-j) x]
  congr 1
  unfold modeWeight
  exact Finset.sum_congr rfl fun a _ => by rw [neg_mul, neg_neg]

/-- [proved-standard] **At infinite coupling every loop the character sees reads zero:** a uniform weight has `λ_j = 0`. -/
theorem modeWeight_uniform [IsDomain R] (ψ : AddChar (ZMod n) R) (j : ZMod n) (hj : ψ.mulShift j ≠ 1) :
    modeWeight ψ (fun _ => 1) j = 0 := by
  unfold modeWeight
  simp only [mul_one]
  exact AddChar.sum_eq_zero_of_ne_one hj

/-- [proved-standard] **At zero coupling nothing decays:** a weight at one site has `λ_j = λ_0 = 1`. -/
theorem modeWeight_single (ψ : AddChar (ZMod n) R) (j : ZMod n) :
    modeWeight ψ (Pi.single 0 1) j = 1 := by
  unfold modeWeight
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h; exact absurd (Finset.mem_univ 0) h

end Ring

section Field

variable {K : Type*} [Field K]

/-- [proved-standard] **The loop's expectation is `(λ_j / λ_0)^A`.** -/
theorem wilson_eq (ψ : AddChar (ZMod n) K) (w : ZMod n → K) (A : ℕ) (j : ZMod n) :
    loopSum ψ w A j / loopSum ψ w A 0 = (modeWeight ψ w j / modeWeight ψ w 0) ^ A := by
  rw [loopSum_eq, loopSum_eq, div_pow]

/-- [proved-standard] **An `a × b` loop decays in its area at every coupling.** -/
theorem wilson_rectangle (ψ : AddChar (ZMod n) K) (w : ZMod n → K) (a b : ℕ) (j : ZMod n) :
    loopSum ψ w (a * b) j / loopSum ψ w (a * b) 0 = (modeWeight ψ w j / modeWeight ψ w 0) ^ (a * b) :=
  wilson_eq ψ w (a * b) j

end Field

/-- [proved-standard] **No loop grows:** for a nonnegative weight, `‖λ_j‖ ≤ λ_0`. -/
theorem norm_modeWeight_le (ψ : AddChar (ZMod n) ℂ) (w : ZMod n → ℝ) (hw : ∀ a, 0 ≤ w a) (j : ZMod n) :
    ‖modeWeight ψ (fun a => (w a : ℂ)) j‖ ≤ ∑ a, w a := by
  unfold modeWeight
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
  rw [norm_mul, ψ.norm_apply, one_mul, Complex.norm_real, Real.norm_of_nonneg (hw a)]

/-- [proved-standard] **The gap is strict:** a nonnegative weight positive at two sites the character of charge `j` tells apart
has `‖λ_j‖ < λ_0`, so the string tension of that charge is positive. -/
theorem norm_modeWeight_lt (ψ : AddChar (ZMod n) ℂ) (w : ZMod n → ℝ) (hw : ∀ a, 0 ≤ w a) (j : ZMod n) {a b : ZMod n}
    (ha : 0 < w a) (hb : 0 < w b) (hab : ψ (j * a) ≠ ψ (j * b)) :
    ‖modeWeight ψ (fun x => (w x : ℂ)) j‖ < ∑ x, w x := by
  classical
  have hne : a ≠ b := by rintro rfl; exact hab rfl
  set c : ZMod n → ℂ := fun x => ψ (j * x) * (w x : ℂ) with hc
  have hnorm : ∀ x, ‖c x‖ = w x := fun x => by
    rw [hc, norm_mul, ψ.norm_apply, one_mul, Complex.norm_real, Real.norm_of_nonneg (hw x)]
  have hbmem : b ∈ (Finset.univ : Finset (ZMod n)).erase a := Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ b⟩
  have hsplit : ∀ f : ZMod n → ℂ, ∑ x, f x = (f a + f b) + ∑ x ∈ ((Finset.univ.erase a).erase b), f x := by
    intro f
    rw [add_assoc, Finset.add_sum_erase _ _ hbmem, Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  have hsplitR : ∑ x, w x = (w a + w b) + ∑ x ∈ ((Finset.univ.erase a).erase b), w x := by
    rw [add_assoc, Finset.add_sum_erase _ _ hbmem, Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  have hray : ¬ SameRay ℝ (c a) (c b) := by
    intro h
    have hsc : SameRay ℝ (ψ (j * a)) (ψ (j * b)) := by
      have h1 : c a = (w a) • ψ (j * a) := by rw [hc]; simp [Complex.real_smul, mul_comm]
      have h2 : c b = (w b) • ψ (j * b) := by rw [hc]; simp [Complex.real_smul, mul_comm]
      rw [h1, h2] at h
      have h' := (h.pos_smul_left (inv_pos.mpr ha)).pos_smul_right (inv_pos.mpr hb)
      rwa [inv_smul_smul₀ ha.ne', inv_smul_smul₀ hb.ne'] at h'
    exact hab (hsc.eq_of_norm_eq (by rw [ψ.norm_apply, ψ.norm_apply]))
  have hlt := norm_add_lt_of_not_sameRay hray
  unfold modeWeight
  change ‖∑ x, c x‖ < _
  rw [hsplit c, hsplitR]
  calc ‖(c a + c b) + ∑ x ∈ ((Finset.univ.erase a).erase b), c x‖
      ≤ ‖c a + c b‖ + ∑ x ∈ ((Finset.univ.erase a).erase b), ‖c x‖ :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ < (‖c a‖ + ‖c b‖) + ∑ x ∈ ((Finset.univ.erase a).erase b), ‖c x‖ := by linarith
    _ = _ := by simp only [hnorm]


/-! ## From links to plaquettes on a rectangle: the gauge fixed on a tree, proved -/

section Lattice

variable {R : Type*} [CommRing R]

/-- [proved-standard] A row of differences telescopes: `Σ_k (f(k + 1) − f(k)) = f(last) − f(0)`. -/
theorem telescope {G : Type*} [AddCommGroup G] : ∀ (b : ℕ) (f : Fin (b + 1) → G),
    ∑ k : Fin b, (f k.succ - f k.castSucc) = f (Fin.last b) - f 0
  | 0, f => by simp
  | b + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have ih := telescope b (fun k => f k.castSucc)
    simp only [Fin.succ_castSucc] at ih ⊢
    rw [ih, Fin.succ_last, Fin.castSucc_zero]
    abel

/-- [proved-standard] **One row of links:** summed over the values of a chain's `a + 1` sites, a product of functions of each
link's difference (shifted by `c`) is `n` times the product of their sums. The first site's value is the gauge left free. -/
theorem chain_sum : ∀ (a : ℕ) (G : Fin a → ZMod n → R) (c : Fin a → ZMod n),
    ∑ u : Fin (a + 1) → ZMod n, ∏ i : Fin a, G i (c i + u i.succ - u i.castSucc) = n * ∏ i, ∑ y, G i y
  | 0, G, c => by simp
  | a + 1, G, c => by
    rw [← (Fin.consEquiv (fun _ : Fin (a + 2) => ZMod n)).sum_comp, Fintype.sum_prod_type]
    have key : ∀ (z : ZMod n) (u' : Fin (a + 1) → ZMod n),
        ∏ i : Fin (a + 1), G i (c i + (Fin.consEquiv (fun _ : Fin (a + 2) => ZMod n) (z, u')) i.succ -
          (Fin.consEquiv (fun _ : Fin (a + 2) => ZMod n) (z, u')) i.castSucc) =
        G 0 (c 0 + u' 0 - z) * ∏ i : Fin a, G i.succ (c i.succ + u' i.succ - u' i.castSucc) := by
      intro z u'
      rw [Fin.prod_univ_succ]
      congr 1
    simp only [key]
    rw [Finset.sum_comm]
    have hz : ∀ u' : Fin (a + 1) → ZMod n,
        ∑ z : ZMod n, G 0 (c 0 + u' 0 - z) * ∏ i : Fin a, G i.succ (c i.succ + u' i.succ - u' i.castSucc) =
          (∑ y, G 0 y) * ∏ i : Fin a, G i.succ (c i.succ + u' i.succ - u' i.castSucc) := by
      intro u'
      rw [← Finset.sum_mul]
      congr 1
      exact Fintype.sum_equiv (Equiv.subLeft (c 0 + u' 0)) _ _ (fun z => rfl)
    simp only [hz]
    rw [← Finset.mul_sum, chain_sum a (fun i => G i.succ) (fun i => c i.succ), Fin.prod_univ_succ]
    ring

variable {a b : ℕ}

/-- [definition] The curvature of the plaquette `(i, k)` of an `a × b` rectangle: the links around it, read counterclockwise.
`h i k` is the link from the corner `(i, k)` to `(i + 1, k)`, `v i k` the link from `(i, k)` to `(i, k + 1)`. -/
def curv (h : Fin a → Fin (b + 1) → ZMod n) (v : Fin (a + 1) → Fin b → ZMod n) (i : Fin a) (k : Fin b) : ZMod n :=
  h i k.castSucc + v i.succ k - h i k.succ - v i.castSucc k

omit [NeZero n] in
/-- [proved-standard] **Stokes on the rectangle:** the curvatures of all plaquettes sum to the links of the boundary, read
counterclockwise. -/
theorem stokes_rect (h : Fin a → Fin (b + 1) → ZMod n) (v : Fin (a + 1) → Fin b → ZMod n) :
    ∑ i, ∑ k, curv h v i k = (∑ i, h i 0 + ∑ k, v (Fin.last a) k) - (∑ i, h i (Fin.last b) + ∑ k, v 0 k) := by
  have e : ∀ i k, curv h v i k = -(h i k.succ - h i k.castSucc) + (v i.succ k - v i.castSucc k) := by
    intro i k
    simp only [curv]
    abel
  have hh : ∑ i : Fin a, ∑ k : Fin b, (h i k.succ - h i k.castSucc) = ∑ i, h i (Fin.last b) - ∑ i, h i 0 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => telescope b (h i)
  have hv : ∑ i : Fin a, ∑ k : Fin b, (v i.succ k - v i.castSucc k) = ∑ k, v (Fin.last a) k - ∑ k, v 0 k := by
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => telescope a (fun i => v i k)
  simp only [e, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [hh, hv]
  abel

/-- [proved-standard] **Links to plaquettes on the rectangle:** summed over every value of the `a·(b + 1) + (a + 1)·b` links,
a product of functions of each plaquette's curvature is `n^(a·(b+1) + b)` times the product of their sums. The power counts the
links less the plaquettes (the corners less one: the gauge); the plaquettes are independent once the links are summed. -/
theorem rect_sum (g : Fin a → Fin b → ZMod n → R) :
    ∑ h : Fin a → Fin (b + 1) → ZMod n, ∑ v : Fin (a + 1) → Fin b → ZMod n, ∏ i, ∏ k, g i k (curv h v i k) =
      (n : R) ^ (a * (b + 1) + b) * ∏ i, ∏ k, ∑ y, g i k y := by
  have hrow : ∀ h : Fin a → Fin (b + 1) → ZMod n,
      ∑ v : Fin (a + 1) → Fin b → ZMod n, ∏ i, ∏ k, g i k (curv h v i k) = (n : R) ^ b * ∏ i, ∏ k, ∑ y, g i k y := by
    intro h
    rw [← (Equiv.piComm (fun (_ : Fin b) (_ : Fin (a + 1)) => ZMod n)).sum_comp]
    have e : ∀ v' : Fin b → Fin (a + 1) → ZMod n,
        ∏ i, ∏ k, g i k (curv h ((Equiv.piComm (fun (_ : Fin b) (_ : Fin (a + 1)) => ZMod n)) v') i k) =
          ∏ k, ∏ i, g i k ((h i k.castSucc - h i k.succ) + v' k i.succ - v' k i.castSucc) := by
      intro v'
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun i _ => ?_
      congr 1
      simp only [curv, Equiv.piComm_apply, Function.swap]
      abel
    simp only [e]
    rw [← Fintype.prod_sum (fun k (u : Fin (a + 1) → ZMod n) =>
      ∏ i, g i k ((h i k.castSucc - h i k.succ) + u i.succ - u i.castSucc))]
    simp only [chain_sum]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_comm]
  simp only [hrow]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    ZMod.card, nsmul_eq_mul]
  push_cast
  ring

/-- [proved-standard] **The loop around a region of the rectangle, from the links:** the sum over every value of the links of
the plaquette weights times the character of charge `j` read on the region's curvature is
`n^(a·(b+1) + b) · λ_j^(area) · λ_0^(rest)`. With `stokes_rect`, the region's curvature is the loop's boundary links for the
whole rectangle; the step from links to independent plaquettes that `loopSum` takes in its definition is here a lattice
theorem. -/
theorem lattice_wilson (ψ : AddChar (ZMod n) R) (w : ZMod n → R) (j : ZMod n) (S : Finset (Fin a × Fin b)) :
    ∑ h : Fin a → Fin (b + 1) → ZMod n, ∑ v : Fin (a + 1) → Fin b → ZMod n,
        (∏ i, ∏ k, w (curv h v i k)) * ψ (j * ∑ p ∈ S, curv h v p.1 p.2) =
      (n : R) ^ (a * (b + 1) + b) * (modeWeight ψ w j ^ S.card * modeWeight ψ w 0 ^ (a * b - S.card)) := by
  classical
  set g : Fin a → Fin b → ZMod n → R := fun i k y => ψ ((if (i, k) ∈ S then j else 0) * y) * w y with hg
  have hint : ∀ h v, (∏ i, ∏ k, w (curv h v i k)) * ψ (j * ∑ p ∈ S, curv (n := n) h v p.1 p.2) =
      ∏ i, ∏ k, g i k (curv h v i k) := by
    intro h v
    have hs : j * ∑ p ∈ S, curv h v p.1 p.2 = ∑ i, ∑ k, (if (i, k) ∈ S then j else 0) * curv h v i k := by
      rw [← Fintype.sum_prod_type' (f := fun i k => (if (i, k) ∈ S then j else 0) * curv h v i k)]
      simp only [ite_mul, zero_mul]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
    rw [hs, char_sum]
    simp_rw [char_sum]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => mul_comm _ _
  simp only [hint]
  rw [rect_sum]
  congr 1
  have hm : ∀ i k, ∑ y, g i k y = if (i, k) ∈ S then modeWeight ψ w j else modeWeight ψ w 0 := by
    intro i k
    simp only [hg, modeWeight]
    split_ifs <;> rfl
  simp only [hm]
  rw [← Fintype.prod_prod_type' (f := fun i k => if (i, k) ∈ S then modeWeight ψ w j else modeWeight ψ w 0)]
  simp only [Prod.mk.eta]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : (Finset.univ.filter (fun p : Fin a × Fin b => p ∈ S)) = S := by
    ext p; simp
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin a × Fin b))) (fun p => p ∈ S)
  rw [h1, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h2
  rw [h1]
  congr 2
  omega

end Lattice

end Holonics.Gauge.RingGauge
