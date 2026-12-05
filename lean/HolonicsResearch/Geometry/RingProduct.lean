import Mathlib
import HolonicsResearch.Geometry.RingGroup

/-!
# Two coprime rings: the Gauss sum of their product is the product of their Gauss sums, each read at the other's length

[proved-standard] Source: the record of December 5 on the fold past the ring
(`research/records/2026-12-05_A_MOVES_LOOPS_ON_THE_COSETS_ARE_A_CLASS_FUNCTION_SUMMED_OVER_THE_SUBGROUP_AND_TWO_COPRIME_RINGS_GAUSS_SUMS_READ_THE_RECIPROCITY_SIGN.md`),
the finite statement that §4 of the landmark-1 record names as the next step on Gauss's sign. On a ring of `N` sites read through
the standard character `e_N(j) = exp(2πi·j/N)`, the quadratic Gauss sum is `G_N = Σ_x e_N(x²)`.

What is proved.

1. **The product of two coprime rings** (`gauss_coprime`): for coprime `m` and `n`,
   `Σ_(x mod m·n) e_(mn)(x²) = (Σ_(y mod m) e_m(n·y²))·(Σ_(z mod n) e_n(m·z²))`. A site of the product ring is `n·y + m·z`
   (`crt_injective`), and its square splits because the cross term `2·m·n·y·z` is a whole turn.
2. **Reading at another length is a Legendre symbol** (`quad_sum_mul`): on a prime ring `p ≠ 2` with a primitive character,
   `Σ_k ψ(s·k²) = (s | p)·Σ_k ψ(k²)` for `s ≠ 0` (`Geometry/RingGroup.sum_phase_sq` and the Gauss sum's shift).
3. **Two odd primes** (`gauss_two_primes`, `gauss_two_primes_sign`): `G_(pq) = (q | p)·(p | q)·G_p·G_q`, and by quadratic
   reciprocity `G_(pq) = (−1)^((p−1)/2·(q−1)/2)·G_p·G_q`.

So the reciprocity sign is what the Gauss sums of two rings and of their product read against each other: once the sign of each
`G_p` is known at the real place (Gauss: `G_p = √p` or `i·√p` by `p mod 4`), item 3 is quadratic reciprocity, and conversely.
Gauss's own sign is not proved here.

Computational object: two coprime rings read as one; a site's square on the product is the pair of the squares, each read at the
other ring's length, with the cross term a whole turn.

Consumers: atlas `motion.gauss-sum-of-a-product-ring-is-the-product`.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Holonics.Geometry.RingProduct

open Complex ZMod

/-- [definition] The quadratic Gauss sum of a ring of `N` sites at the multiplier `a`: `Σ_x e_N(a·x²)`. -/
noncomputable def gaussAt (N : ℕ) [NeZero N] (a : ZMod N) : ℂ := ∑ x : ZMod N, stdAddChar (a * (x * x))

theorem stdAddChar_natCast (N : ℕ) [NeZero N] (j : ℕ) :
    (stdAddChar ((j : ℕ) : ZMod N) : ℂ) = exp (2 * Real.pi * I * j / N) := by
  have := stdAddChar_coe (N := N) (j : ℤ)
  simpa using this

/-- [proved-standard] The sites `n·y + m·z` of the product ring are distinct for distinct pairs. -/
theorem crt_injective {m n : ℕ} [NeZero m] [NeZero n] (hmn : Nat.Coprime m n) :
    Function.Injective (fun yz : ZMod m × ZMod n => ((n * yz.1.val + m * yz.2.val : ℕ) : ZMod (m * n))) := by
  rintro ⟨y, z⟩ ⟨y', z'⟩ h
  simp only at h
  have hmod := (ZMod.natCast_eq_natCast_iff' _ _ (m * n)).mp h
  have hm : (n * y.val + m * z.val) % m = (n * y'.val + m * z'.val) % m := by
    have := congrArg (· % m) hmod
    simpa [Nat.mod_mul_right_mod] using this
  have hn : (n * y.val + m * z.val) % n = (n * y'.val + m * z'.val) % n := by
    have := congrArg (· % n) hmod
    simpa [Nat.mod_mul_left_mod] using this
  have hy : (n * y.val : ZMod m) = n * y'.val := by
    have := (ZMod.natCast_eq_natCast_iff' _ _ m).mpr hm
    push_cast at this
    simpa using this
  have hz : (m * z.val : ZMod n) = m * z'.val := by
    have := (ZMod.natCast_eq_natCast_iff' _ _ n).mpr hn
    push_cast at this
    simpa using this
  have hun : IsUnit (n : ZMod m) := (ZMod.isUnit_iff_coprime n m).mpr hmn.symm
  have hum : IsUnit (m : ZMod n) := (ZMod.isUnit_iff_coprime m n).mpr hmn
  have hy' : y = y' := by
    have := hun.mul_left_cancel hy
    simpa using this
  have hz' : z = z' := by
    have := hum.mul_left_cancel hz
    simpa using this
  rw [hy', hz']

/-- [proved-standard] **The Gauss sum of a product of two coprime rings** is the product of the two rings' sums, each read at
the other's length. -/
theorem gauss_coprime {m n : ℕ} [NeZero m] [NeZero n] (hmn : Nat.Coprime m n) :
    gaussAt (m * n) 1 = gaussAt m n * gaussAt n m := by
  classical
  have hNZ : NeZero (m * n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  set φ : ZMod m × ZMod n → ZMod (m * n) := fun yz => ((n * yz.1.val + m * yz.2.val : ℕ) : ZMod (m * n)) with hφ
  have hbij : Function.Bijective φ := by
    refine (Fintype.bijective_iff_injective_and_card φ).mpr ⟨crt_injective hmn, ?_⟩
    simp [ZMod.card]
  have hterm : ∀ y : ZMod m, ∀ z : ZMod n,
      (stdAddChar (1 * (φ (y, z) * φ (y, z))) : ℂ) =
        stdAddChar ((n : ZMod m) * (y * y)) * stdAddChar ((m : ZMod n) * (z * z)) := by
    intro y z
    have e1 : (1 * (φ (y, z) * φ (y, z)) : ZMod (m * n)) =
        (((n * y.val + m * z.val) * (n * y.val + m * z.val) : ℕ) : ZMod (m * n)) := by
      simp [hφ]
    have e2 : ((n : ZMod m) * (y * y)) = ((n * (y.val * y.val) : ℕ) : ZMod m) := by
      push_cast; simp
    have e3 : ((m : ZMod n) * (z * z)) = ((m * (z.val * z.val) : ℕ) : ZMod n) := by
      push_cast; simp
    rw [e1, e2, e3, stdAddChar_natCast, stdAddChar_natCast, stdAddChar_natCast, ← Complex.exp_add]
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
    have hsplit : 2 * Real.pi * I * (((n * y.val + m * z.val) * (n * y.val + m * z.val) : ℕ) : ℂ) / ((m * n : ℕ) : ℂ) =
        (2 * Real.pi * I * ((n * (y.val * y.val) : ℕ) : ℂ) / (m : ℂ) +
          2 * Real.pi * I * ((m * (z.val * z.val) : ℕ) : ℂ) / (n : ℂ)) + ((2 * y.val * z.val : ℕ) : ℤ) * (2 * Real.pi * I) := by
      push_cast
      field_simp
      ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  unfold gaussAt
  rw [← Function.Bijective.sum_comp hbij (fun x => (stdAddChar (1 * (x * x)) : ℂ)), Fintype.sum_prod_type]
  simp_rw [hterm]
  rw [Finset.sum_mul_sum]

/-- [proved-standard] **Reading at another length is a Legendre symbol:** on a prime ring with a primitive character,
`Σ_k ψ(s·k²) = (s | p)·Σ_k ψ(k²)` for `s ≠ 0`. -/
theorem quad_sum_mul {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {ψ : AddChar (ZMod p) ℂ} (hψ : ψ.IsPrimitive) {s : ZMod p}
    (hs : s ≠ 0) : ∑ k, ψ (s * (k * k)) = (quadraticChar (ZMod p) s : ℂ) * ∑ k, ψ (1 * (k * k)) := by
  set χ : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) with hχ
  rw [Holonics.Geometry.RingGroup.sum_phase_sq hp2 hψ hs, Holonics.Geometry.RingGroup.sum_phase_sq hp2 hψ one_ne_zero,
    AddChar.mulShift_one]
  have hmul := gaussSum_mulShift χ ψ (Units.mk0 s hs)
  have hχs : χ (Units.mk0 s hs) = (quadraticChar (ZMod p) s : ℂ) := by
    simp [hχ, MulChar.ringHomComp_apply]
  have hsq : ((quadraticChar (ZMod p) s : ℂ)) * (quadraticChar (ZMod p) s : ℂ) = 1 := by
    have := quadraticChar_sq_one hs
    rw [sq] at this
    exact_mod_cast this
  rw [hχs] at hmul
  simp only [Units.val_mk0] at hmul
  rw [← hmul, ← mul_assoc, hsq, one_mul]

/-- [proved-standard] **Two odd primes:** `G_(pq) = (q | p)·(p | q)·G_p·G_q`. -/
theorem gauss_two_primes {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) :
    gaussAt (p * q) 1 = (legendreSym p q : ℂ) * (legendreSym q p : ℂ) * gaussAt p 1 * gaussAt q 1 := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes Fact.out Fact.out).mpr hpq
  rw [gauss_coprime hcop]
  have hqp : ((q : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hpq ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp h)
  have hpq' : ((p : ℕ) : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hpq ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp h).symm
  have h1 : gaussAt p (q : ZMod p) = (legendreSym p q : ℂ) * gaussAt p 1 := by
    unfold gaussAt
    rw [quad_sum_mul hp2 (isPrimitive_stdAddChar p) hqp, legendreSym]
    simp
  have h2 : gaussAt q (p : ZMod q) = (legendreSym q p : ℂ) * gaussAt q 1 := by
    unfold gaussAt
    rw [quad_sum_mul hq2 (isPrimitive_stdAddChar q) hpq', legendreSym]
    simp
  rw [h1, h2]
  ring

/-- [proved-standard] **The reciprocity sign is what the Gauss sums read:** `G_(pq) = (−1)^((p−1)/2·(q−1)/2)·G_p·G_q`. -/
theorem gauss_two_primes_sign {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) :
    gaussAt (p * q) 1 = (-1) ^ (p / 2 * (q / 2)) * gaussAt p 1 * gaussAt q 1 := by
  rw [gauss_two_primes hp2 hq2 hpq]
  have h := legendreSym.quadratic_reciprocity hp2 hq2 hpq
  have h' : (legendreSym p q : ℂ) * (legendreSym q p : ℂ) = (-1) ^ (p / 2 * (q / 2)) := by
    rw [mul_comm]; exact_mod_cast h
  rw [h']

end Holonics.Geometry.RingProduct
