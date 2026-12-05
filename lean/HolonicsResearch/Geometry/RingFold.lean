import Mathlib

/-!
# The trace formula on a ring: a sum over closed loops equals a sum over modes, and a fold keeps the modes its windings fix

[proved-standard] The source is the record of December 5
(`research/records/2026-12-05_THREE_ENGINES_FORCE_AN_ANALYTIC_THING_TO_BE_ALGEBRAIC_INVERSION_IS_CLOSURE_AND_A_RINGS_THREE_MOVES_ARE_THE_TURN_THE_NULL_LOCK_AND_THE_BOOST.md`,
§5 and §9), which names the finite form of the trace formula as the construction to make for the tree's route to Langlands: the
closure law as an equation. On a ring of `n` sites with an additive character `ψ` into a domain, take the operator that
carries a state by a kernel `k` of the difference of two sites, `(T f)(x) = Σ_y k(x − y)·f(y)`.

What is proved.

1. **Each mode is carried to a multiple of itself** (`convolve_mode`): `T` takes the mode `y ↦ ψ(j·y)` to itself times
   `Σ_a ψ(−j·a)·k(a)`. Nothing is asked of `ψ`.
2. **Loops equal modes** (`loops_eq_modes`, `sum_all_modes`): for a primitive `ψ`, the sum of `T` over the loops that close at
   once, `Σ_x k(x − x) = n·k(0)`, equals the sum of those multiples over the `n` modes.
3. **A fold keeps the modes its windings fix** (`sum_modes_eq_ite`, `sum_modes_of_subgroup`,
   `sum_modes_of_subgroup_primitive`): for any set `S` of modes closed under addition, the sum of the multiples over `S` is the
   count of `S` times the sum of `k` over the sites every mode of `S` fixes. With `S` the modes of a ring of `m` sites inside
   a ring of `m·d` sites, those sites are the windings of the short ring, so the folded operator's loops are counted by the
   modes the fold keeps (Poisson's summation on a ring).
4. **Which modes two rings share** (`shared_modes`, `coprime_rings_share_one_mode`): a mode is kept by the folds onto `m₁` and
   onto `m₂` sites exactly when the fold onto `gcd(m₁, m₂)` sites keeps it. Coprime rings share the one mode that counts the
   whole, and a ring whose length divides another's keeps none the longer ring lacks.

5. **The sign** (`fourier_twice_turns_around`, `half_turn_reads_neg_one`, `neg_eq_rest_of_cycle`): Fourier applied twice
   carries a state at `j` to `n` times the state at `−j`, so turning around is two quarter turns of the shift-and-clock pair;
   on a ring of an even number of sites the half-way site reads `−1` in every primitive mode, with no angle; and the opposite
   of a site is the rest of its cycle, `−x = (n − 1)·x`, which on a ring of `2ᵏ` sites is two's complement.

Limits: abelian and finite; no group that does not commute, no orbital integral and no automorphic form is stated. The sum
`Σ_a ψ(j·a)·k(a)` is `Holonics.Geometry.ShiftClock.fourier ψ k j` written out.

Computational object: a ring's states under an operator that commutes with its shift.

Consumers: atlas `motion.ring-loops-equal-modes`, `motion.coprime-rings-share-one-mode`, `motion.turning-around-is-fourier-twice`.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Holonics.Geometry.RingFold

variable {n : ℕ} [NeZero n] {R : Type*} [CommRing R]

/-- [definition] The operator of a kernel of the difference of two sites: `(T f)(x) = Σ_y k(x − y)·f(y)`. -/
def convolve (k f : ZMod n → R) : ZMod n → R := fun x => ∑ y, k (x - y) * f y

/-- [proved-standard] The operator carries each mode to a multiple of itself. -/
theorem convolve_mode (ψ : AddChar (ZMod n) R) (k : ZMod n → R) (j x : ZMod n) :
    convolve k (fun y => ψ (j * y)) x = (∑ a, ψ (-(j * a)) * k a) * ψ (j * x) := by
  unfold convolve
  rw [Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun y => ?_)
  simp only [Equiv.subLeft_apply]
  have h : ψ (j * y) = ψ (-(j * (x - y))) * ψ (j * x) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [h]
  ring

variable [IsDomain R]

omit [IsDomain R] in
/-- [proved-standard] A primitive character of a ring is one only at the site zero. -/
theorem primitive_eq_one_iff {ψ : AddChar (ZMod n) R} (hψ : ψ.IsPrimitive) (x : ZMod n) : ψ x = 1 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    apply hψ hx
    ext y
    rw [AddChar.mulShift_apply, AddChar.one_apply]
    have hxy : x * y = y.val • x := by
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
    rw [hxy, AddChar.map_nsmul_eq_pow, h, one_pow]
  · rintro rfl
    exact AddChar.map_zero_eq_one ψ

/-- [proved-standard] The multiples over every mode sum to `n` times the kernel at the site zero. -/
theorem sum_all_modes {ψ : AddChar (ZMod n) R} (hψ : ψ.IsPrimitive) (k : ZMod n → R) :
    ∑ j : ZMod n, ∑ a, ψ (j * a) * k a = (n : R) * k 0 := by
  rw [Finset.sum_comm]
  have h : ∀ a : ZMod n, ∑ j : ZMod n, ψ (j * a) * k a = if a = 0 then (n : R) * k 0 else 0 := by
    intro a
    rw [← Finset.sum_mul, AddChar.sum_mulShift a hψ]
    split_ifs with h0
    · rw [h0, ZMod.card]
    · simp
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- [proved-standard] The trace formula on a ring: the operator summed over the loops that close at once equals the sum of its
multiples over the modes. -/
theorem loops_eq_modes {ψ : AddChar (ZMod n) R} (hψ : ψ.IsPrimitive) (k : ZMod n → R) :
    ∑ x : ZMod n, k (x - x) = ∑ j : ZMod n, ∑ a, ψ (-(j * a)) * k a := by
  have hneg : ∑ j : ZMod n, ∑ a, ψ (-(j * a)) * k a = ∑ j : ZMod n, ∑ a, ψ (j * a) * k a := by
    refine Fintype.sum_equiv (Equiv.neg (ZMod n)) _ _ (fun j => ?_)
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Equiv.neg_apply, neg_mul]
  rw [hneg, sum_all_modes hψ]
  simp [ZMod.card]

/-- [definition] The modes of a set `S` read at a site `a`, as a character of `S`. -/
def modeOn (ψ : AddChar (ZMod n) R) (S : AddSubgroup (ZMod n)) (a : ZMod n) : AddChar S R where
  toFun j := ψ ((j : ZMod n) * a)
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by
    intro x y
    simp [add_mul, AddChar.map_add_eq_mul]

omit [NeZero n] in
/-- [proved-standard] The modes of `S` read at one site sum to the count of `S` where every one of them fixes the site, and to
zero elsewhere. -/
theorem sum_modes_eq_ite (ψ : AddChar (ZMod n) R) (S : AddSubgroup (ZMod n)) [Fintype S] [DecidableEq R]
    (a : ZMod n) :
    ∑ j : S, ψ ((j : ZMod n) * a) =
      if ∀ j : S, ψ ((j : ZMod n) * a) = 1 then (Fintype.card S : R) else 0 := by
  classical
  have h : ∑ j : S, ψ ((j : ZMod n) * a) = if modeOn ψ S a = 0 then (Fintype.card S : R) else 0 :=
    AddChar.sum_eq_ite (modeOn ψ S a)
  have hiff : modeOn ψ S a = 0 ↔ ∀ j : S, ψ ((j : ZMod n) * a) = 1 := by
    constructor
    · intro h0 j
      have hj := DFunLike.congr_fun h0 j
      rw [AddChar.zero_apply] at hj
      exact hj
    · intro hall
      ext j
      rw [AddChar.zero_apply]
      exact hall j
  rw [h]
  by_cases hc : ∀ j : S, ψ ((j : ZMod n) * a) = 1
  · rw [if_pos hc, if_pos (hiff.mpr hc)]
  · rw [if_neg hc, if_neg (mt hiff.mp hc)]

/-- [proved-standard] A fold keeps the modes its windings fix: the multiples summed over a set `S` of modes closed under
addition are the count of `S` times the kernel summed over the sites every mode of `S` fixes. -/
theorem sum_modes_of_subgroup (ψ : AddChar (ZMod n) R) (S : AddSubgroup (ZMod n)) [Fintype S] [DecidableEq R]
    (k : ZMod n → R) :
    ∑ j : S, ∑ a, ψ ((j : ZMod n) * a) * k a =
      (Fintype.card S : R) *
        ∑ a ∈ Finset.univ.filter (fun a : ZMod n => ∀ j : S, ψ ((j : ZMod n) * a) = 1), k a := by
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_mul, sum_modes_eq_ite]
  split_ifs <;> simp

/-- [proved-standard] For a primitive character the sites every mode of `S` fixes are the sites every mode of `S` multiplies to
zero. -/
theorem sum_modes_of_subgroup_primitive {ψ : AddChar (ZMod n) R} (hψ : ψ.IsPrimitive) (S : AddSubgroup (ZMod n))
    [Fintype S] [DecidableEq R] (k : ZMod n → R) :
    ∑ j : S, ∑ a, ψ ((j : ZMod n) * a) * k a =
      (Fintype.card S : R) *
        ∑ a ∈ Finset.univ.filter (fun a : ZMod n => ∀ j : S, (j : ZMod n) * a = 0), k a := by
  rw [sum_modes_of_subgroup]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, primitive_eq_one_iff hψ]

omit [NeZero n] in
/-- [proved-standard] A mode is kept by the folds onto `m₁` sites and onto `m₂` sites exactly when the fold onto
`gcd(m₁, m₂)` sites keeps it. -/
theorem shared_modes (m₁ m₂ : ℕ) (j : ZMod n) :
    ((m₁ : ZMod n) * j = 0 ∧ (m₂ : ZMod n) * j = 0) ↔ ((Nat.gcd m₁ m₂ : ℕ) : ZMod n) * j = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    have hb : ((Nat.gcd m₁ m₂ : ℕ) : ZMod n) =
        (m₁ : ZMod n) * ((Nat.gcdA m₁ m₂ : ℤ) : ZMod n) + (m₂ : ZMod n) * ((Nat.gcdB m₁ m₂ : ℤ) : ZMod n) := by
      have h := congrArg (fun z : ℤ => (z : ZMod n)) (Nat.gcd_eq_gcd_ab m₁ m₂)
      simpa using h
    rw [hb]
    linear_combination ((Nat.gcdA m₁ m₂ : ℤ) : ZMod n) * h1 + ((Nat.gcdB m₁ m₂ : ℤ) : ZMod n) * h2
  · intro h
    obtain ⟨c₁, hc₁⟩ := Nat.gcd_dvd_left m₁ m₂
    obtain ⟨c₂, hc₂⟩ := Nat.gcd_dvd_right m₁ m₂
    have e1 : (m₁ : ZMod n) = ((Nat.gcd m₁ m₂ : ℕ) : ZMod n) * (c₁ : ZMod n) := by
      rw [← Nat.cast_mul, ← hc₁]
    have e2 : (m₂ : ZMod n) = ((Nat.gcd m₁ m₂ : ℕ) : ZMod n) * (c₂ : ZMod n) := by
      rw [← Nat.cast_mul, ← hc₂]
    constructor
    · rw [e1]
      linear_combination (c₁ : ZMod n) * h
    · rw [e2]
      linear_combination (c₂ : ZMod n) * h

omit [NeZero n] in
/-- [proved-standard] Rings of coprime lengths share one mode, the mode zero. -/
theorem coprime_rings_share_one_mode {m₁ m₂ : ℕ} (h : Nat.Coprime m₁ m₂) (j : ZMod n) :
    ((m₁ : ZMod n) * j = 0 ∧ (m₂ : ZMod n) * j = 0) ↔ j = 0 := by
  rw [shared_modes, Nat.Coprime.gcd_eq_one h, Nat.cast_one, one_mul]

/-! ## The sign: turning around -/

/-- [proved-standard] Fourier applied twice turns a state around: `(F F f)(j) = n·f(−j)`. Two quarter turns of the
shift-and-clock pair are the half-turn. -/
theorem fourier_twice_turns_around {ψ : AddChar (ZMod n) R} (hψ : ψ.IsPrimitive) (f : ZMod n → R) (j : ZMod n) :
    ∑ k, ψ (j * k) * ∑ l, ψ (k * l) * f l = (n : R) * f (-j) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ l : ZMod n,
      ∑ k : ZMod n, ψ (j * k) * (ψ (k * l) * f l) = if l = -j then (n : R) * f (-j) else 0 := by
    intro l
    have h1 : ∀ k : ZMod n, ψ (j * k) * (ψ (k * l) * f l) = ψ (k * (j + l)) * f l := by
      intro k
      rw [← mul_assoc, ← AddChar.map_add_eq_mul]
      congr 2
      ring
    simp_rw [h1]
    rw [← Finset.sum_mul, AddChar.sum_mulShift (j + l) hψ]
    by_cases hl : l = -j
    · rw [if_pos hl, if_pos (by rw [hl]; ring), ZMod.card, hl]
    · rw [if_neg hl, if_neg (fun h0 => hl (by linear_combination h0)), Nat.cast_zero, zero_mul]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true]

omit [NeZero n] in
/-- [proved-standard] On a ring of an even number of sites, the half-way site reads minus one in every primitive mode: the
sign is the half-turn, with no angle. -/
theorem half_turn_reads_neg_one {m : ℕ} [NeZero m] {ψ : AddChar (ZMod (2 * m)) R} (hψ : ψ.IsPrimitive) :
    ψ ((m : ℕ) : ZMod (2 * m)) = -1 := by
  have : NeZero (2 * m) := ⟨by have := NeZero.ne m; omega⟩
  have hsq : ψ ((m : ℕ) : ZMod (2 * m)) ^ 2 = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    have h2 : ((2 : ℕ) : ZMod (2 * m)) * ((m : ℕ) : ZMod (2 * m)) = 0 := by
      rw [← Nat.cast_mul]
      exact ZMod.natCast_self (2 * m)
    rw [h2, AddChar.map_zero_eq_one]
  have hne : ψ ((m : ℕ) : ZMod (2 * m)) ≠ 1 := by
    intro h1
    have h0 := (primitive_eq_one_iff hψ _).mp h1
    rw [ZMod.natCast_eq_zero_iff] at h0
    have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have hle := Nat.le_of_dvd hm h0
    omega
  have hfac : (ψ ((m : ℕ) : ZMod (2 * m)) - 1) * (ψ ((m : ℕ) : ZMod (2 * m)) + 1) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hfac with h | h
  · exact absurd (sub_eq_zero.mp h) hne
  · exact eq_neg_of_add_eq_zero_left h

omit [CommRing R] [IsDomain R] in
/-- [proved-standard] The opposite of a site is the rest of its cycle: `−x = (n − 1)·x`. Two's complement is this on a ring of
`2ᵏ` sites. -/
theorem neg_eq_rest_of_cycle (x : ZMod n) : -x = ((n - 1 : ℕ) : ZMod n) * x := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  rw [Nat.cast_sub hn, ZMod.natCast_self, Nat.cast_one]
  ring

end Holonics.Geometry.RingFold
