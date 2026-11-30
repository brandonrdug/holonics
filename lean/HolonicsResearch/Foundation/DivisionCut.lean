import Mathlib

/-!
# A division is a cut: the modulo is canonical, the remainder is a section, the carry is what the section owes, and a block divided by its ports leaves the covariance of the laws that share it

Source: the record
`2026-11-29_A_DIVISION_IS_A_CUT_THE_MODULO_IS_CANONICAL_THE_REMAINDER_IS_A_SECTION_ITS_SIGN_IS_THE_DIRECTION_OF_ITS_NEXT_CARRY_AND_A_BLOCK_DIVIDED_BY_ITS_PORTS_LEAVES_THE_COVARIANCE_OF_THE_LAWS_THAT_SHARE_IT.md`
(atlas `ratio.division-is-a-cut`, `ratio.vector-division-shear-gauge`, `motion.euclid-step-is-a-shear`,
`radix.carry-inside-a-prime-none-across`, `deposition.port-cut-circulation`,
`deposition.divisor-join-of-units`). `Foundation/SectionGauge` holds the integers over one modulus
(`ℤ → ZMod m`: sections, their orbit, the carry and its change by a coboundary, the sign at an odd
modulus); this module states the same law for any commutative group and its modulo, so that a
lattice, a vector space and a block of a tensor read it, and adds the four statements the tree
did not hold.

What is proved.

1. **The cut of a modulo** (`IsCut`, `rem`, `quo`, `carry`, `rem_add_quo`, `quo_mem_ker`,
   `carry_mem_ker`, `carry_comm`, `carry_cocycle`, `rem_add`): for a modulo `π : M →+ Q` a cut
   `s : Q → M` picks one representative of every class; `x = rem x + quo x` with `quo x` in the
   divisor `ker π`; the carry `s a + s b − s (a + b)` lies in the divisor, is symmetric and is a
   2-cocycle; the remainder of a sum is the sum of the remainders less the carry of the two
   classes.
2. **A change of cut is a shift by the divisor, and moves the carry by a coboundary**
   (`cut_sub_mem_ker`, `isCut_shift`, `carry_shift`): two cuts differ by a function into `ker π`,
   every such shift of a cut is a cut, and `carry (s + δ) = carry s + (δ a + δ b − δ (a + b))`.
3. **A cut with no carry splits the whole** (`carry_eq_zero_iff_additive`, `splitOfAdditiveCut`):
   the carry vanishes exactly when the cut is additive, and an additive cut gives
   `M ≃+ ker π × Q`: the divisor and the modulo side by side, with nothing between them.
4. **A vector divides with no carry, and its gauge is a shear** (`vquo`, `vrem`,
   `vquo_smul_add_vrem`, `vrem_orthogonal`, `vquo_add`, `vrem_add`, `vrem_smul`, `vdiv_unique`,
   `vrem_change_of_pairing`): under a pairing `B` with `B b b ≠ 0`, `x = (B b x / B b b) • b + r`
   with `B b r = 0`; quotient and remainder are linear (the carry is zero), they are the only
   such pair, and the remainders under two pairings differ by a multiple of the divisor.
5. **Euclid's step is a shear by the quotient** (`shear`, `shear_det`, `shear_mul`,
   `euclid_step_is_shear`, `common_divisors_kept`, `value_kernel_is_carry`): `!![1, −q; 0, 1]`
   has determinant one, shears compose by adding their amounts, the shear by `a / b` carries
   `(a, b)` to `(a % b, b)`, and the pair's common divisors are the same before and after. A
   two-place value `d₀ + base · d₁` vanishes exactly on the multiples of `(base, −1)`: the kernel
   of a positional value is its carry relation.
6. **The carry lives inside a prime and vanishes across coprime rings** (`coprime_rings_split`,
   `prime_tower_does_not_split`): for coprime `m`, `n` the ring `ZMod (m * n)` is the product
   `ZMod m × ZMod n` (Mathlib's `ZMod.chineseRemainder`), and for `p > 1` no additive
   equivalence `ZMod (p * p) ≃+ ZMod p × ZMod p` exists. `Geometry/PhaseCarry` holds the case
   `p = 2`.
7. **A block divided by its ports** (`rowSum`, `colSum`, `total`, `portProduct`, `circulation`,
   `circulation_rowSum`, `circulation_colSum`, `circulation_of_product`, `mixture`,
   `rowSum_mixture`, `colSum_mixture`, `total_mixture`, `circulation_mixture`, `two_laws_carry`,
   `two_laws_carry_pos_iff`, `join_eq_port_add_excess`): the remainder
   `v i j − R i · C j / S` sums to zero along every row and every column; a block that is one
   product has none; a block shared by laws `k` of weights `S k` and row and column profiles
   `r k`, `c k` of unit sum has the remainder
   `Σ_k S k (r k i − r̄ i)(c k j − c̄ j)`, the covariance of the laws' profiles; for two laws it
   is `(S_a S_b / (S_a + S_b)) (r_a − r_b)(c_a − c_b)`, positive exactly where the two profile
   differences agree in sign; and `max v q = q + max (v − q) 0`.
8. **The first moment's noise floor** (`leaky_mean_noise_fixed`, `leaky_mean_noise_eighth`,
   `signed_remainder_reads_mean`): a leaky mean at the rate `α` holds `α/(2 − α)` of its
   input's variance, a fifteenth at `α = 1/8`; so with the first moment's square at
   `μ² + s²/15` and the second moment at `μ² + s²` the signed remainder `15 m² − v` is `14 μ²`:
   positive where a law reaches the entry beyond its noise, and zero in the mean where none
   does.

`[interpretation]` Division is one exact sequence `0 → D → M → M/D → 0` with a chosen section.
The modulo is the receiver's and takes no choice; the remainder is the choice (where the cut
stands), a remainder is parametric in that choice and its sign names the neighbour in `D` it
leans to; the carry is what the choice owes under addition and its class is what no choice
removes. Item 7 reads the deposit's two divisors: the factored second moment is the quotient
of a block by its ports and the per-entry moment is the quotient with its remainder spent; the
remainder's sign parts the entries inside one law from the crossings of two.

Limits: item 1 is stated for a surjection given with its cut and never constructs the quotient
by a subgroup; no nearest-point cut of a lattice (Babai's rounding, a Voronoi cell) and no
Hermite normal form are stated, and the two-place value of item 5 is the only positional
statement; item 4 divides by one vector and not by a subspace; item 7's laws are given with
their profiles, and that every block with entries at least zero has such a mixture is not proved
here; the sign statement is for two laws; nothing on a division by a group action (a
normalization) beyond the record's reading; item 8 states the fixed point and the identity of
the means, and no distribution (the share of noise entries above their floor, the travel a gain
removes) is formalized.
Computational object: the helical pair interaction; touches the helix (a class and its
representative), faces and placement (which representative a face reads, a block's ports) and
the tower thread (a prime's tower against coprime rings); the pair, the cell holonomy and the
tube stay attached.
Consumers: the atlas rows named above; `crates/engine/src/deposit.rs` (`deposit_root`) is the
owner the last item speaks to.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Holonics.Foundation.DivisionCut

/-! ## 1. The cut of a modulo -/

section Cut

variable {M Q : Type*} [AddCommGroup M] [AddCommGroup Q]

/-- [definition] A cut of the modulo `π : M →+ Q`: one representative of every class. -/
def IsCut (π : M →+ Q) (s : Q → M) : Prop := ∀ q, π (s q) = q

/-- [definition] The remainder of `x` through the cut: the representative of its class. -/
def rem (π : M →+ Q) (s : Q → M) (x : M) : M := s (π x)

/-- [definition] The quotient part of `x` through the cut: what the divisor accounts for. -/
def quo (π : M →+ Q) (s : Q → M) (x : M) : M := x - s (π x)

/-- [definition] The carry of a cut: what its representatives owe the divisor under addition. -/
def carry (s : Q → M) (a b : Q) : M := s a + s b - s (a + b)

/-- [proved-standard; formal-checked] Division with remainder through any cut. -/
theorem rem_add_quo (π : M →+ Q) (s : Q → M) (x : M) : rem π s x + quo π s x = x := by
  unfold rem quo
  abel

/-- [proved-standard; formal-checked] The quotient part lies in the divisor. -/
theorem quo_mem_ker {π : M →+ Q} {s : Q → M} (hs : IsCut π s) (x : M) : quo π s x ∈ π.ker := by
  rw [AddMonoidHom.mem_ker]
  unfold quo
  rw [map_sub, hs, sub_self]

/-- [proved-standard; formal-checked] The carry lies in the divisor. -/
theorem carry_mem_ker {π : M →+ Q} {s : Q → M} (hs : IsCut π s) (a b : Q) :
    carry s a b ∈ π.ker := by
  rw [AddMonoidHom.mem_ker]
  unfold carry
  rw [map_sub, map_add, hs, hs, hs, sub_self]

/-- [proved-standard; formal-checked] The carry is symmetric. -/
theorem carry_comm (s : Q → M) (a b : Q) : carry s a b = carry s b a := by
  unfold carry
  rw [add_comm (s a), add_comm a]

/-- [proved-standard; formal-checked] **The carry of any cut is a 2-cocycle.** -/
theorem carry_cocycle (s : Q → M) (a b c : Q) :
    carry s a b + carry s (a + b) c = carry s b c + carry s a (b + c) := by
  unfold carry
  rw [add_assoc a b c]
  abel

/-- [proved-standard; formal-checked] The remainders of two terms add up to the remainder of
their sum and the carry of their classes. -/
theorem rem_add (π : M →+ Q) (s : Q → M) (x y : M) :
    rem π s x + rem π s y = rem π s (x + y) + carry s (π x) (π y) := by
  unfold rem carry
  rw [map_add]
  abel

/-! ## 2. A change of cut -/

/-- [proved-standard; formal-checked] Two cuts differ by a function into the divisor. -/
theorem cut_sub_mem_ker {π : M →+ Q} {s s' : Q → M} (hs : IsCut π s) (hs' : IsCut π s')
    (q : Q) : s' q - s q ∈ π.ker := by
  rw [AddMonoidHom.mem_ker, map_sub, hs, hs', sub_self]

/-- [proved-standard; formal-checked] Every shift of a cut by the divisor is a cut. -/
theorem isCut_shift {π : M →+ Q} {s : Q → M} (hs : IsCut π s) (δ : Q → M)
    (hδ : ∀ q, δ q ∈ π.ker) : IsCut π (fun q => s q + δ q) := by
  intro q
  have h := hδ q
  rw [AddMonoidHom.mem_ker] at h
  rw [map_add, hs, h, add_zero]

/-- [proved-derived; formal-checked] **A change of cut changes the carry by a coboundary.** -/
theorem carry_shift (s δ : Q → M) (a b : Q) :
    carry (fun q => s q + δ q) a b = carry s a b + (δ a + δ b - δ (a + b)) := by
  simp only [carry]
  abel

/-! ## 3. A cut with no carry splits the whole -/

/-- [proved-derived; formal-checked] The carry vanishes exactly when the cut is additive. -/
theorem carry_eq_zero_iff_additive (s : Q → M) :
    (∀ a b, carry s a b = 0) ↔ ∀ a b, s (a + b) = s a + s b := by
  unfold carry
  constructor
  · intro h a b
    exact (sub_eq_zero.mp (h a b)).symm
  · intro h a b
    rw [h a b, sub_self]

/-- [proved-standard; formal-checked] **An additive cut splits the whole**: the divisor and the
modulo side by side. -/
def splitOfAdditiveCut (π : M →+ Q) (σ : Q →+ M) (hσ : ∀ q, π (σ q) = q) : M ≃+ π.ker × Q where
  toFun x := (⟨x - σ (π x), by rw [AddMonoidHom.mem_ker, map_sub, hσ, sub_self]⟩, π x)
  invFun p := (p.1 : M) + σ p.2
  left_inv x := by simp
  right_inv p := by
    have h : π (p.1 : M) = 0 := AddMonoidHom.mem_ker.mp p.1.2
    refine Prod.ext (Subtype.ext ?_) ?_
    · simp [map_add, hσ, h]
    · simp [map_add, hσ, h]
  map_add' x y := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · simp only [map_add, AddSubgroup.coe_add, Prod.fst_add]
      abel
    · simp only [map_add, Prod.snd_add]

end Cut

/-! ## 4. A vector divides with no carry, and its gauge is a shear -/

section Vector

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- [definition] The quotient of `x` by the divisor `b` under the pairing `B`. -/
noncomputable def vquo (B : LinearMap.BilinForm K V) (b x : V) : K := B b x / B b b

/-- [definition] The remainder of `x` by the divisor `b` under the pairing `B`. -/
noncomputable def vrem (B : LinearMap.BilinForm K V) (b x : V) : V := x - vquo B b x • b

/-- [proved-standard; formal-checked] Division with remainder of a vector by a vector. -/
theorem vquo_smul_add_vrem (B : LinearMap.BilinForm K V) (b x : V) :
    vquo B b x • b + vrem B b x = x := by
  unfold vrem
  abel

/-- [proved-standard; formal-checked] The remainder is orthogonal to the divisor. -/
theorem vrem_orthogonal (B : LinearMap.BilinForm K V) {b : V} (hb : B b b ≠ 0) (x : V) :
    B b (vrem B b x) = 0 := by
  unfold vrem vquo
  rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hb, sub_self]

/-- [proved-standard; formal-checked] The quotient adds. -/
theorem vquo_add (B : LinearMap.BilinForm K V) (b x y : V) :
    vquo B b (x + y) = vquo B b x + vquo B b y := by
  unfold vquo
  rw [map_add, add_div]

/-- [proved-standard; formal-checked] **The remainder adds: a vector's division has no carry.** -/
theorem vrem_add (B : LinearMap.BilinForm K V) (b x y : V) :
    vrem B b (x + y) = vrem B b x + vrem B b y := by
  unfold vrem
  rw [vquo_add, add_smul]
  abel

/-- [proved-standard; formal-checked] The remainder scales. -/
theorem vrem_smul (B : LinearMap.BilinForm K V) (b : V) (c : K) (x : V) :
    vrem B b (c • x) = c • vrem B b x := by
  unfold vrem vquo
  rw [map_smul, smul_eq_mul, mul_div_assoc, smul_sub, smul_smul]

/-- [proved-standard; formal-checked] The quotient and the orthogonal remainder are the only
such pair. -/
theorem vdiv_unique (B : LinearMap.BilinForm K V) {b : V} (hb : B b b ≠ 0) {x r : V} {q : K}
    (hx : x = q • b + r) (hr : B b r = 0) : q = vquo B b x ∧ r = vrem B b x := by
  have hq : vquo B b x = q := by
    unfold vquo
    rw [hx, map_add, map_smul, smul_eq_mul, hr, add_zero, mul_div_assoc, div_self hb, mul_one]
  refine ⟨hq.symm, ?_⟩
  unfold vrem
  rw [hq, hx]
  abel

/-- [proved-derived; formal-checked] **The gauge of a vector's division is a shear along the
divisor**: the remainders under two pairings differ by a multiple of the divisor. -/
theorem vrem_change_of_pairing (B B' : LinearMap.BilinForm K V) (b x : V) :
    vrem B' b x - vrem B b x = (vquo B b x - vquo B' b x) • b := by
  unfold vrem
  rw [sub_smul]
  abel

end Vector

/-! ## 5. Euclid's step is a shear by the quotient -/

section Euclid

/-- [definition] The shear by `q` on a pair of integers: `(a, b) ↦ (a − q b, b)`. -/
def shear (q : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -q; 0, 1]

/-- [proved-standard; formal-checked] A shear keeps the lattice: its determinant is one. -/
theorem shear_det (q : ℤ) : (shear q).det = 1 := by
  simp [shear, Matrix.det_fin_two]

/-- [proved-standard; formal-checked] Shears compose by adding their amounts. -/
theorem shear_mul (q q' : ℤ) : shear q * shear q' = shear (q + q') := by
  unfold shear
  rw [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- [proved-derived; formal-checked] **Division with remainder is the shear by the quotient**:
it carries `(a, b)` to `(a % b, b)`. -/
theorem euclid_step_is_shear (a b : ℤ) :
    (shear (a / b)).mulVec ![a, b] = ![a % b, b] := by
  have h : a + -(a / b) * b = a % b := by
    rw [Int.emod_def]
    ring
  ext i
  fin_cases i
  · simpa [shear, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  · simp [shear, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- [proved-standard; formal-checked] The step keeps the pair's common divisors: nothing of the
pair is lost, its unit is re-based. -/
theorem common_divisors_kept (a b d : ℤ) : (d ∣ a ∧ d ∣ b) ↔ (d ∣ a % b ∧ d ∣ b) := by
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨?_, hb⟩
    rw [Int.emod_def]
    exact dvd_sub ha (hb.mul_right _)
  · rintro ⟨hr, hb⟩
    refine ⟨?_, hb⟩
    have h : a = a % b + b * (a / b) := by
      rw [Int.emod_def]
      ring
    rw [h]
    exact dvd_add hr (hb.mul_right _)

/-- [proved-derived; formal-checked] **The kernel of a positional value is its carry relation**:
a two-place value vanishes exactly on the multiples of `(base, −1)`. -/
theorem value_kernel_is_carry (base d₀ d₁ : ℤ) :
    d₀ + base * d₁ = 0 ↔ ∃ t : ℤ, d₀ = base * t ∧ d₁ = -t := by
  constructor
  · intro h
    refine ⟨-d₁, ?_, by ring⟩
    rw [mul_neg]
    exact eq_neg_of_add_eq_zero_left h
  · rintro ⟨t, h0, h1⟩
    rw [h0, h1]
    ring

end Euclid

/-! ## 6. The carry lives inside a prime and vanishes across coprime rings -/

section Primes

/-- [proved-standard; formal-checked] Coprime rings divide side by side: the residues modulo a
product of coprime moduli are the pairs of residues, as rings (the Chinese remainder theorem,
Mathlib's `ZMod.chineseRemainder`). No carry passes between them. -/
theorem coprime_rings_split {m n : ℕ} (h : m.Coprime n) :
    Nonempty (ZMod (m * n) ≃+* ZMod m × ZMod n) :=
  ⟨ZMod.chineseRemainder h⟩

/-- [proved-derived; formal-checked] **Inside one prime the carry cannot be cut away**: for
`p > 1` the circle of `p · p` residues is not two circles of `p` side by side, under any additive
relabelling. -/
theorem prime_tower_does_not_split (p : ℕ) (hp : 1 < p) :
    ¬ Nonempty (ZMod (p * p) ≃+ ZMod p × ZMod p) := by
  rintro ⟨e⟩
  have h1 : p • e 1 = 0 := by
    refine Prod.ext ?_ ?_ <;> simp
  have h2 : e (p • (1 : ZMod (p * p))) = e 0 := by
    rw [map_nsmul, h1, map_zero]
  have h3 : p • (1 : ZMod (p * p)) = 0 := e.injective h2
  rw [nsmul_one, ZMod.natCast_eq_zero_iff] at h3
  have h4 : p * p ≤ p := Nat.le_of_dvd (by omega) h3
  nlinarith

end Primes

/-! ## 7. A block divided by its ports -/

section Ports

variable {K : Type*} [Field K] {ι κ Λ : Type*} [Fintype ι] [Fintype κ] [Fintype Λ]

/-- [definition] A block's sum along a row: what its row port reads. -/
def rowSum (v : ι → κ → K) (i : ι) : K := ∑ j, v i j

/-- [definition] A block's sum along a column: what its column port reads. -/
def colSum (v : ι → κ → K) (j : κ) : K := ∑ i, v i j

/-- [definition] A block's total. -/
def total (v : ι → κ → K) : K := ∑ i, ∑ j, v i j

/-- [definition] The quotient of a block by its ports: the product of what the two ports read,
over the total. -/
noncomputable def portProduct (v : ι → κ → K) (i : ι) (j : κ) : K :=
  rowSum v i * colSum v j / total v

/-- [definition] The remainder of a block divided by its ports. -/
noncomputable def circulation (v : ι → κ → K) (i : ι) (j : κ) : K := v i j - portProduct v i j

/-- [proved-standard; formal-checked] The total is the sum of the rows' sums. -/
theorem total_eq_sum_rowSum (v : ι → κ → K) : total v = ∑ i, rowSum v i := rfl

/-- [proved-standard; formal-checked] The total is the sum of the columns' sums. -/
theorem total_eq_sum_colSum (v : ι → κ → K) : total v = ∑ j, colSum v j := by
  unfold total colSum
  exact Finset.sum_comm

/-- [proved-derived; formal-checked] **The remainder sums to zero along every row**: the row
port cannot see it. -/
theorem circulation_rowSum (v : ι → κ → K) (h : total v ≠ 0) (i : ι) :
    ∑ j, circulation v i j = 0 := by
  have hq : ∑ j, portProduct v i j = rowSum v i := by
    unfold portProduct
    rw [← Finset.sum_div, ← Finset.mul_sum, ← total_eq_sum_colSum, mul_div_assoc, div_self h,
      mul_one]
  unfold circulation
  rw [Finset.sum_sub_distrib, hq]
  exact sub_self _

/-- [proved-derived; formal-checked] **The remainder sums to zero along every column.** -/
theorem circulation_colSum (v : ι → κ → K) (h : total v ≠ 0) (j : κ) :
    ∑ i, circulation v i j = 0 := by
  have hq : ∑ i, portProduct v i j = colSum v j := by
    unfold portProduct
    rw [← Finset.sum_div, ← Finset.sum_mul, ← total_eq_sum_rowSum, mul_comm, mul_div_assoc,
      div_self h, mul_one]
  unfold circulation
  rw [Finset.sum_sub_distrib, hq]
  exact sub_self _

/-- [proved-derived; formal-checked] **One law leaves no remainder**: a block that is a product
of a row profile and a column profile is the product of its ports. -/
theorem circulation_of_product (a : ι → K) (b : κ → K)
    (h : total (fun i j => a i * b j) ≠ 0) (i : ι) (j : κ) :
    circulation (fun i j => a i * b j) i j = 0 := by
  have hR : rowSum (fun i j => a i * b j) i = a i * ∑ j, b j := by
    unfold rowSum
    rw [Finset.mul_sum]
  have hC : colSum (fun i j => a i * b j) j = (∑ i, a i) * b j := by
    unfold colSum
    rw [Finset.sum_mul]
  have hT : total (fun i j => a i * b j) = (∑ i, a i) * ∑ j, b j := by
    unfold total
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [hT] at h
  have hA : (∑ i, a i) ≠ 0 := left_ne_zero_of_mul h
  have hB : (∑ j, b j) ≠ 0 := right_ne_zero_of_mul h
  unfold circulation portProduct
  rw [hR, hC, hT]
  field_simp
  ring

/-- [definition] A block shared by laws: law `k` of weight `S k` with the row profile `r k` and
the column profile `c k`. -/
def mixture (S : Λ → K) (r : Λ → ι → K) (c : Λ → κ → K) (i : ι) (j : κ) : K :=
  ∑ k, S k * r k i * c k j

omit [Fintype ι] in
/-- [proved-standard; formal-checked] A row's sum of a block shared by laws of unit column
profiles. -/
theorem rowSum_mixture (S : Λ → K) (r : Λ → ι → K) (c : Λ → κ → K)
    (hc : ∀ k, ∑ j, c k j = 1) (i : ι) : rowSum (mixture S r c) i = ∑ k, S k * r k i := by
  unfold rowSum mixture
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, hc, mul_one]

omit [Fintype κ] in
/-- [proved-standard; formal-checked] A column's sum of a block shared by laws of unit row
profiles. -/
theorem colSum_mixture (S : Λ → K) (r : Λ → ι → K) (c : Λ → κ → K)
    (hr : ∀ k, ∑ i, r k i = 1) (j : κ) : colSum (mixture S r c) j = ∑ k, S k * c k j := by
  unfold colSum mixture
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : ∀ i, S k * r k i * c k j = S k * c k j * r k i := fun i => by ring
  simp only [h]
  rw [← Finset.mul_sum, hr, mul_one]

/-- [proved-standard; formal-checked] The total of a block shared by laws of unit profiles is
the sum of the laws' weights. -/
theorem total_mixture (S : Λ → K) (r : Λ → ι → K) (c : Λ → κ → K)
    (hr : ∀ k, ∑ i, r k i = 1) (hc : ∀ k, ∑ j, c k j = 1) :
    total (mixture S r c) = ∑ k, S k := by
  rw [total_eq_sum_rowSum]
  simp only [rowSum_mixture S r c hc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, hr, mul_one]

/-- [proved-derived; formal-checked] **The remainder of a block divided by its ports is the
covariance of the profiles of the laws that share it**:
`v i j − R i C j / S = Σ_k S k (r k i − r̄ i)(c k j − c̄ j)`, with `r̄ = R / S`, `c̄ = C / S`. -/
theorem circulation_mixture (S : Λ → K) (r : Λ → ι → K) (c : Λ → κ → K)
    (hr : ∀ k, ∑ i, r k i = 1) (hc : ∀ k, ∑ j, c k j = 1) (hT : ∑ k, S k ≠ 0) (i : ι) (j : κ) :
    circulation (mixture S r c) i j =
      ∑ k, S k * (r k i - (∑ l, S l * r l i) / ∑ l, S l) *
        (c k j - (∑ l, S l * c l j) / ∑ l, S l) := by
  have key : ∀ x y : K, ∑ k, S k * (r k i - x) * (c k j - y) =
      (∑ k, S k * r k i * c k j) - y * (∑ k, S k * r k i) - x * (∑ k, S k * c k j) +
        x * y * ∑ k, S k := by
    intro x y
    have h : ∀ k, S k * (r k i - x) * (c k j - y) =
        S k * r k i * c k j - y * (S k * r k i) - x * (S k * c k j) + x * y * S k :=
      fun k => by ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [key]
  unfold circulation portProduct
  rw [rowSum_mixture S r c hc, colSum_mixture S r c hr, total_mixture S r c hr hc]
  unfold mixture
  field_simp
  ring

/-- [proved-derived; formal-checked] **Two laws sharing an entry leave a product of their
differences**: the remainder is `(S_a S_b / (S_a + S_b)) (r_a − r_b)(c_a − c_b)`. -/
theorem two_laws_carry (Sa Sb ra rb ca cb : K) (h : Sa + Sb ≠ 0) :
    (Sa * ra * ca + Sb * rb * cb) - (Sa * ra + Sb * rb) * (Sa * ca + Sb * cb) / (Sa + Sb) =
      Sa * Sb / (Sa + Sb) * ((ra - rb) * (ca - cb)) := by
  field_simp
  ring

end Ports

section Sign

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- [proved-derived; formal-checked] **The remainder's sign parts the entries inside a law from
the crossings of two**: for two laws of positive weight it is positive exactly where the row
profiles and the column profiles differ in the same direction. -/
theorem two_laws_carry_pos_iff (Sa Sb ra rb ca cb : K) (ha : 0 < Sa) (hb : 0 < Sb) :
    0 < (Sa * ra * ca + Sb * rb * cb) - (Sa * ra + Sb * rb) * (Sa * ca + Sb * cb) / (Sa + Sb) ↔
      0 < (ra - rb) * (ca - cb) := by
  have hs : Sa + Sb ≠ 0 := by positivity
  have hw : 0 < Sa * Sb / (Sa + Sb) := by positivity
  rw [two_laws_carry Sa Sb ra rb ca cb hs]
  constructor
  · intro h
    by_contra hneg
    have := mul_nonpos_of_nonneg_of_nonpos hw.le (not_lt.mp hneg)
    exact absurd h (not_lt.mpr this)
  · intro h
    exact mul_pos hw h

/-- [proved-standard; formal-checked] The larger of an entry's own moment and its ports'
product is the ports' product and the remainder's positive part. -/
theorem join_eq_port_add_excess (v q : K) : max v q = q + max (v - q) 0 := by
  rcases le_total v q with h | h
  · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h), add_zero]
  · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]
    ring

end Sign

/-! ## 8. The first moment's noise floor -/

section NoiseFloor

variable {K : Type*} [Field K]

/-- [proved-standard; formal-checked] **The noise a leaky mean holds**: a mean moved by `α` of
its distance to an input of variance `σ²` and no mean stands at the variance `α σ² / (2 − α)`,
the fixed point of `V ↦ (1 − α)² V + α² σ²`. -/
theorem leaky_mean_noise_fixed (α σ2 V : K) (hα : α ≠ 0) (h2 : 2 - α ≠ 0) :
    V = (1 - α) ^ 2 * V + α ^ 2 * σ2 ↔ V = α / (2 - α) * σ2 := by
  constructor
  · intro h
    have h1 : α * ((2 - α) * V - α * σ2) = 0 := by linear_combination h
    have h3 : (2 - α) * V - α * σ2 = 0 := by
      rcases mul_eq_zero.mp h1 with h0 | h0
      · exact absurd h0 hα
      · exact h0
    field_simp
    linear_combination h3
  · intro h
    rw [h]
    field_simp
    ring

/-- [proved-standard; formal-checked] At the deposit's first moment, `α = 1/8`, the share is a
fifteenth. -/
theorem leaky_mean_noise_eighth : ((1 : ℚ) / 8) / (2 - 1 / 8) = 1 / 15 := by norm_num

/-- [proved-derived; formal-checked] **The signed remainder of the second moment divided by the
first reads the mean**: where the first moment's square stands at `μ² + s²/15` and the second at
`μ² + s²`, `15 m² − v = 14 μ²`, whatever the noise `s²`. -/
theorem signed_remainder_reads_mean (μ2 s2 : K) (h15 : (15 : K) ≠ 0) :
    15 * (μ2 + s2 / 15) - (μ2 + s2) = 14 * μ2 := by
  field_simp
  ring

end NoiseFloor

/-! ## 9. Charts of the law (November 29, the second pass)

Each statement below is one discipline's reading of the same sequence: a quotient, a cut and the
carry the cut leaves. They are stated at the generality the engine uses. -/

section Charts

/-- [proved-derived; formal-checked] **A count divides along the sequence** (Lagrange; the count
form of the chain rule of entropy): the whole's count is the fibre's count times the quotient's.
A macrostate is a point of the quotient and its microstates are the fibre. -/
theorem count_divides {M Q : Type*} [AddCommGroup M] [AddCommGroup Q] (π : M →+ Q)
    (hπ : Function.Surjective π) : Nat.card M = Nat.card π.ker * Nat.card Q := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup π.ker, mul_comm]
  congr 1
  exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π hπ).toEquiv

/-- [proved-derived; formal-checked] **A bijection of finitely many bins returns** (the discrete
form of Poincaré's recurrence): some positive power of it is the identity. -/
theorem bins_recur {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    ∃ n : ℕ, 0 < n ∧ σ ^ n = 1 :=
  ⟨orderOf σ, orderOf_pos σ, pow_orderOf_eq_one σ⟩

/-- [proved-derived; formal-checked] **At a prime every nonzero residue returns to one** (Fermat):
division by it exists, and its period divides `p − 1`. -/
theorem prime_residue_returns (p : ℕ) [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) :
    a ^ (p - 1) = 1 :=
  ZMod.pow_card_sub_one_eq_one ha

/-- [proved-derived; formal-checked] **Euclid's slowest case is the Fibonacci matrix**: the step
with every quotient one, raised to a power, holds three consecutive Fibonacci numbers. -/
theorem fibonacci_matrix_pow (n : ℕ) :
    (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℕ) ^ (n + 1) =
      !![Nat.fib (n + 2), Nat.fib (n + 1); Nat.fib (n + 1), Nat.fib n] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Nat.fib_add_two] <;> omega

/-- [proved-derived; formal-checked] **The light cone's two coordinates split the hyperbolic
product**: with `u = t + x` and `v = t − x`, the product `(t₁ + j x₁)(t₂ + j x₂)`, `j² = 1`,
multiplies each coordinate by itself, and the quadrance is `u v`. -/
theorem light_cone_split {K : Type*} [CommRing K] (t₁ x₁ t₂ x₂ : K) :
    (t₁ * t₂ + x₁ * x₂) + (t₁ * x₂ + x₁ * t₂) = (t₁ + x₁) * (t₂ + x₂) ∧
    (t₁ * t₂ + x₁ * x₂) - (t₁ * x₂ + x₁ * t₂) = (t₁ - x₁) * (t₂ - x₂) ∧
    t₁ ^ 2 - x₁ ^ 2 = (t₁ + x₁) * (t₁ - x₁) := by
  refine ⟨by ring, by ring, by ring⟩

/-- [proved-derived; formal-checked] **A null difference has one light-cone coordinate zero**:
over a domain, zero quadrance means `t = x` or `t = −x`. -/
theorem null_iff_one_coordinate_zero {K : Type*} [CommRing K] [IsDomain K] (t x : K) :
    t ^ 2 - x ^ 2 = 0 ↔ t = x ∨ t = -x := by
  rw [sub_eq_zero]
  exact sq_eq_sq_iff_eq_or_eq_neg

/-- [proved-derived; formal-checked] **The discrete null cone**: on the ring of a product of two
moduli there are two nonzero residues whose product is zero, each zero on one ring alone. -/
theorem product_ring_has_null_pair (p q : ℕ) (hp : 1 < p) (hq : 1 < q) :
    ∃ a b : ZMod (p * q), a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0 := by
  refine ⟨(p : ZMod (p * q)), (q : ZMod (p * q)), ?_, ?_, ?_⟩
  · rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by omega) h
    nlinarith
  · rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by omega) h
    nlinarith
  · rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]

/-- [proved-derived; formal-checked] **A block divides by its interior** (the Schur complement,
the elimination of an interior to its ports): the whole's determinant is the interior's times the
quotient's. -/
theorem block_division_det {m n α : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [CommRing α] (A : Matrix m m α) (B : Matrix m n α) (C : Matrix n m α) (D : Matrix n n α)
    [Invertible D] :
    (Matrix.fromBlocks A B C D).det = D.det * (A - B * ⅟D * C).det :=
  Matrix.det_fromBlocks₂₂ A B C D

/-- [proved-derived; formal-checked] **An ordered operator always divides** (Volterra): where some
power of `K` is zero, as for a strictly causal kernel on finitely many places, `1 − K` has the
inverse `Σ Kⁱ`, with no condition on a determinant. -/
theorem causal_divides {R : Type*} [Ring R] (K : R) (n : ℕ) (hK : K ^ n = 0) :
    (1 - K) * (∑ i ∈ Finset.range n, K ^ i) = 1 ∧ (∑ i ∈ Finset.range n, K ^ i) * (1 - K) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [mul_neg_geom_sum, hK, sub_zero]
  · rw [geom_sum_mul_neg, hK, sub_zero]

/-- [proved-derived; formal-checked] **Dividing by the difference is summing**: the sum of a
sequence's differences is the difference of its ends, the discrete form of Stokes. -/
theorem difference_divides {G : Type*} [AddCommGroup G] (f : ℕ → G) (n : ℕ) :
    ∑ i ∈ Finset.range n, (f (i + 1) - f i) = f n - f 0 :=
  Finset.sum_range_sub f n

/-- [proved-derived; formal-checked] **The difference's kernel is the constant**: the gauge of
every sum. -/
theorem difference_kernel {G : Type*} [AddCommGroup G] (f : ℕ → G) :
    (∀ n, f (n + 1) - f n = 0) ↔ ∀ n, f n = f 0 := by
  constructor
  · intro h n
    induction n with
    | zero => rfl
    | succ n ih => rw [← ih]; exact sub_eq_zero.mp (h n)
  · intro h n
    rw [h (n + 1), h n, sub_self]

/-- [proved-derived; formal-checked] **The binomials are the difference's powers**: `Δ C(x, k+1) =
C(x, k)`, as `d/dx` lowers a power. -/
theorem difference_of_choose (x k : ℕ) :
    ((x + 1).choose (k + 1) : ℤ) - (x.choose (k + 1) : ℤ) = (x.choose k : ℤ) := by
  rw [Nat.choose_succ_succ]
  push_cast
  ring

/-- [proved-derived; formal-checked] **The first carry between counting and measuring is half a
cell at the boundary**: the sum of `k` under `n` is the integral `n²/2` less `n/2`. -/
theorem count_measure_first_carry (n : ℕ) :
    (∑ k ∈ Finset.range n, (k : ℚ)) = (n : ℚ) ^ 2 / 2 - (n : ℚ) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- [proved-derived; formal-checked] **Two plane vectors divide**: the quotient keeps the inner
product as its real part and the wedge as its imaginary part, over the divisor's quadrance. The
remainder a projection drops is kept here as a turn. -/
theorem plane_vectors_divide (a b : ℂ) :
    (b / a).re = (a.re * b.re + a.im * b.im) / Complex.normSq a ∧
    (b / a).im = (a.re * b.im - a.im * b.re) / Complex.normSq a := by
  refine ⟨?_, ?_⟩
  · rw [Complex.div_re]; ring
  · rw [Complex.div_im]; ring

end Charts

end Holonics.Foundation.DivisionCut
