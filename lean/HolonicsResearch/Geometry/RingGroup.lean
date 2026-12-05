import Mathlib
import HolonicsResearch.Geometry.ShiftClock
import HolonicsResearch.Geometry.RingMoves
import HolonicsResearch.Geometry.RingFold

/-!
# A ring's group, complete: its words span every operator, each move is fixed by its table, and the cube carries a Gauss sum

[proved-standard] Source: the record of December 5 on the ring's group
(`research/records/2026-12-05_A_RINGS_MOVES_ARE_ITS_TABLES_THE_CUBE_OF_THE_TURN_AND_HALF_SHEAR_IS_A_GAUSS_SUM_THE_SIGN_SPLITS_ITS_STATES_IN_TWO_AND_AN_EVEN_RING_NEEDS_ONE_TWICE_AS_LONG.md`),
landmark 1 of the plan of the same night. `ShiftClock`, `RingMoves` and `RingFold` hold the three moves of a ring of `n` sites on
its shift-and-clock pair one at a time. This module holds them as one group.

On an odd ring the unit step has a half, an `h` with `2·h = 1`. The word `W(s, c)` shifts by `s` and reads the clock `c` at the
midpoint of the shift: `(W(s, c) f)(a) = ψ(c·(a − h·s))·f(a − s)`. The half shear is `(Q_t f)(a) = ψ(h·t·a²)·f(a)`; at `t = 2`
it is `RingMoves.chirp`.

What is proved.

1. **The words span every operator** (`words_span_single`, `operator_eq_words`): `n` times the operator that carries the state at
   `b` to the site `a` is `Σ_c ψ(−c·a)·Z^c X^(a−b)`, so `n·T` is a sum of words for every linear `T`. **Only scalars commute with
   them** (`commutes_shift_clock_scalar`): an operator that commutes with the shift by one and the clock by one is a scalar.
2. **Each move carries a word to the word of its table** (`fourier_weyl`, `chirpBy_weyl`, `dilate_weyl`, `turn_weyl`): Fourier by
   `[[0, −1], [1, 0]]`, the half shear `Q_t` by `[[1, 0], [t, 1]]`, the dilation by `u` by `[[u, 0], [0, u⁻¹]]`, turning around by
   `−1`, with no phase left over. **A word of moves has the product of their tables** (`Carries.comp`). **A move is fixed by its
   table up to a scalar** (`Carries.unique`).
3. **The relations** (`dilate_dilate`, `dilate_chirpBy`, `fourier_dilate`, `fourier_turn`, `chirpBy_turn`, `dilate_turn`, and on
   the tables `table_turn_sq`, `table_cube`, `table_cube_inv`): dilations multiply, a dilation by `u` carries `Q_t` to `Q_(t·u⁻²)`,
   Fourier carries the dilation by `u` to the dilation by `u⁻¹`, and turning around commutes with every move. **The cube**
   (`fourier_chirp_cubed`, `fourier_chirpInv_cubed`): `(F Q_1)³ = n·γ` and `(F Q_(−1))³ = γ̄·F²`, with `γ = Σ_k ψ(h·k²)` and
   `γ̄ = Σ_k ψ(−h·k²)`; the full shear (`t = 2`) satisfies neither, because its table times Fourier's has trace `−2`.
4. **The scalar's square at a prime** (`gauss_chirp_sq`, `fourier_chirp_sixth`, `gauss_galois`): on a ring of an odd prime `p`
   of sites, `γ² = (−1 | p)·p`, so `(F Q_1)⁶ = (−1 | p)·p³`; and moving the character by `a` multiplies `γ` by `(a | p)`, so a
   non-square turns it around. The sign that algebra reaches is the square's; which square root `γ` is, no relation of the ring's
   own algebra decides: it is read where the ring's phases are placed in a continuum, at the real place.
5. **The place two** (`chirp_phase_even`, `chirp_phase_odd`, `no_half_shear_on_even_ring`): a state `φ` with
   `φ(a + 1) = λ·ψ(a + 1)·φ(a)` and `φ(0) ≠ 0` (a multiplication that shears the clock by one) has `λⁿ = −1` on a ring of `2m`
   sites and `λⁿ = 1` on an odd ring. So on an even ring no phase of the ring itself does it: it needs a root of `−1`, which a ring
   twice as long carries.

Limits. The generation of every table of determinant one by the three moves, and the presentation of that group, are not stated
here: the relations are proved, the completeness of the list is not. The irreducibility of the two halves is
`Geometry/RingHalves`. Which square root `γ` is (Gauss's sign) is not stated: it is a statement at the real place.

Computational object: the helical pair interaction on one ring (the shift and the clock are the pair of its helix) and the cell
holonomies that act on the pair. Of the winding guide's six general objects this is the helix, the pair and cell holonomy.

Consumers: atlas `motion.ring-moves-are-their-tables`, `motion.turn-and-half-shear-cube-to-a-gauss-sum`,
`motion.even-ring-half-shear-needs-a-double-ring`.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Holonics.Geometry.RingGroup

open Holonics.Geometry
open Holonics.Geometry.RingMoves (shiftBy clockBy dilate)

variable {n : ℕ} [NeZero n] {R : Type*} [CommRing R]

/-! ## The word and the moves -/

/-- [definition] The word: shift by `s` and read the clock `c` at the midpoint of the shift, `h` a half of the unit step. -/
def weyl (ψ : AddChar (ZMod n) R) (h s c : ZMod n) (f : ZMod n → R) : ZMod n → R :=
  fun a => ψ (c * (a - h * s)) * f (a - s)

/-- [definition] The half shear by `t`: the phase `ψ(h·t·a²)` at site `a`. -/
def chirpBy (ψ : AddChar (ZMod n) R) (h t : ZMod n) (f : ZMod n → R) : ZMod n → R :=
  fun a => ψ (h * t * (a * a)) * f a

/-- [definition] Turning around: the state read at `−a`. -/
def turn (f : ZMod n → R) : ZMod n → R := fun a => f (-a)

omit [NeZero n] in
/-- [proved-standard] The word with no shift is the clock. -/
theorem weyl_zero_shift (ψ : AddChar (ZMod n) R) (h c : ZMod n) (f : ZMod n → R) :
    weyl ψ h 0 c f = clockBy ψ c f := by
  funext a
  simp [weyl, clockBy]

omit [NeZero n] in
/-- [proved-standard] The word with no clock is the shift. -/
theorem weyl_zero_clock (ψ : AddChar (ZMod n) R) (h s : ZMod n) (f : ZMod n → R) :
    weyl ψ h s 0 f = shiftBy s f := by
  funext a
  simp [weyl, shiftBy]

omit [NeZero n] in
/-- [proved-standard] The full shear of `RingMoves` is the half shear by two. -/
theorem chirpBy_two (ψ : AddChar (ZMod n) R) {h : ZMod n} (hh : 2 * h = 1) (f : ZMod n → R) :
    chirpBy ψ h 2 f = RingMoves.chirp ψ f := by
  funext a
  simp only [chirpBy, RingMoves.chirp]
  rw [mul_comm h 2, hh, one_mul]

/-! ## Each move carries a word to the word of its table -/

omit [NeZero n] in
/-- [proved-standard] Two phases in a row are the phase of the sum. -/
theorem phase_phase (ψ : AddChar (ZMod n) R) (x y : ZMod n) (z : R) : ψ x * (ψ y * z) = ψ (x + y) * z := by
  rw [← mul_assoc, ← AddChar.map_add_eq_mul]

/-- [proved-standard] **Fourier is the quarter turn** `(s, c) ↦ (−c, s)`. -/
theorem fourier_weyl (ψ : AddChar (ZMod n) R) {h : ZMod n} (hh : 2 * h = 1) (s c : ZMod n)
    (f : ZMod n → R) :
    ShiftClock.fourier ψ (weyl ψ h s c f) = weyl ψ h (-c) s (ShiftClock.fourier ψ f) := by
  funext j
  simp only [ShiftClock.fourier, weyl, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight s) _ _ fun k => ?_
  simp only [Equiv.subRight_apply]
  rw [phase_phase, phase_phase]
  congr 2
  linear_combination (-(c * s)) * hh

omit [NeZero n] in
/-- [proved-standard] **The half shear by `t` is the shear** `(s, c) ↦ (s, c + t·s)`. -/
theorem chirpBy_weyl (ψ : AddChar (ZMod n) R) {h : ZMod n} (hh : 2 * h = 1) (t s c : ZMod n)
    (f : ZMod n → R) :
    chirpBy ψ h t (weyl ψ h s c f) = weyl ψ h s (c + t * s) (chirpBy ψ h t f) := by
  funext a
  simp only [chirpBy, weyl]
  rw [phase_phase, phase_phase]
  congr 2
  linear_combination (t * s * a) * hh

omit [NeZero n] in
/-- [proved-standard] **The dilation by a unit is the boost** `(s, c) ↦ (u·s, u⁻¹·c)`. -/
theorem dilate_weyl (ψ : AddChar (ZMod n) R) (h : ZMod n) (u : (ZMod n)ˣ) (s c : ZMod n)
    (f : ZMod n → R) :
    dilate u (weyl ψ h s c f) = weyl ψ h (u * s) ((↑u⁻¹ : ZMod n) * c) (dilate u f) := by
  funext a
  have hu : (↑u⁻¹ : ZMod n) * (u : ZMod n) = 1 := Units.inv_mul u
  simp only [dilate, weyl]
  congr 1
  · congr 1
    linear_combination (c * h * s) * hu
  · congr 1
    linear_combination s * hu

omit [NeZero n] in
/-- [proved-standard] **Turning around is** `(s, c) ↦ (−s, −c)`. -/
theorem turn_weyl (ψ : AddChar (ZMod n) R) (h s c : ZMod n) (f : ZMod n → R) :
    turn (weyl ψ h s c f) = weyl ψ h (-s) (-c) (turn f) := by
  funext a
  simp only [turn, weyl]
  congr 2 <;> ring

/-! ## Words of moves compose by their tables -/

/-- [definition] `U` carries each word to the word of the table `g` applied to its pair. -/
def Carries (ψ : AddChar (ZMod n) R) (h : ZMod n) (U : (ZMod n → R) → ZMod n → R)
    (g : Matrix (Fin 2) (Fin 2) (ZMod n)) : Prop :=
  ∀ s c f, U (weyl ψ h s c f) = weyl ψ h (g 0 0 * s + g 0 1 * c) (g 1 0 * s + g 1 1 * c) (U f)

omit [NeZero n] in
/-- [proved-standard] **A word of moves has the product of their tables.** -/
theorem Carries.comp {ψ : AddChar (ZMod n) R} {h : ZMod n} {U V : (ZMod n → R) → ZMod n → R}
    {g g' : Matrix (Fin 2) (Fin 2) (ZMod n)} (hU : Carries ψ h U g) (hV : Carries ψ h V g') :
    Carries ψ h (U ∘ V) (g * g') := by
  intro s c f
  simp only [Function.comp_apply]
  rw [hV, hU]
  have e0 : g 0 0 * (g' 0 0 * s + g' 0 1 * c) + g 0 1 * (g' 1 0 * s + g' 1 1 * c) =
      (g * g') 0 0 * s + (g * g') 0 1 * c := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have e1 : g 1 0 * (g' 0 0 * s + g' 0 1 * c) + g 1 1 * (g' 1 0 * s + g' 1 1 * c) =
      (g * g') 1 0 * s + (g * g') 1 1 * c := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [e0, e1]

/-- [proved-standard] Fourier carries the words by the quarter-turn table. -/
theorem carries_fourier (ψ : AddChar (ZMod n) R) {h : ZMod n} (hh : 2 * h = 1) :
    Carries ψ h (ShiftClock.fourier ψ) !![0, -1; 1, 0] := by
  intro s c f
  rw [fourier_weyl ψ hh]
  simp

omit [NeZero n] in
/-- [proved-standard] The half shear by `t` carries the words by the shear table. -/
theorem carries_chirpBy (ψ : AddChar (ZMod n) R) {h : ZMod n} (hh : 2 * h = 1) (t : ZMod n) :
    Carries ψ h (chirpBy ψ h t) !![1, 0; t, 1] := by
  intro s c f
  rw [chirpBy_weyl ψ hh]
  simp [add_comm]

omit [NeZero n] in
/-- [proved-standard] The dilation by `u` carries the words by the boost table. -/
theorem carries_dilate (ψ : AddChar (ZMod n) R) (h : ZMod n) (u : (ZMod n)ˣ) :
    Carries ψ h (dilate u) !![(u : ZMod n), 0; 0, (↑u⁻¹ : ZMod n)] := by
  intro s c f
  rw [dilate_weyl]
  simp

omit [NeZero n] in
/-- [proved-standard] Turning around carries the words by `−1`. -/
theorem carries_turn (ψ : AddChar (ZMod n) R) (h : ZMod n) :
    Carries ψ h turn !![-1, 0; 0, -1] := by
  intro s c f
  rw [turn_weyl]
  simp

/-! ## The words span every operator, and only scalars commute with them -/

/-- [proved-standard] **`n` times a matrix unit is a sum of words:** the operator that carries the state at `b` to the site `a`,
times `n`, is `Σ_c ψ(−c·a)·Z^c X^(a−b)`. -/
theorem words_span_single [IsDomain R] {ψ : AddChar (ZMod n) R} (hψ : ψ.IsPrimitive) (a b : ZMod n)
    (f : ZMod n → R) :
    (fun j => (n : R) * (if j = a then f b else 0)) =
      ∑ c, ψ (-(c * a)) • clockBy ψ c (shiftBy (a - b) f) := by
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, clockBy, shiftBy]
  have h1 : ∀ c : ZMod n, ψ (-(c * a)) * (ψ (c * j) * f (j - (a - b))) = ψ (c * (j - a)) * f (j - (a - b)) := by
    intro c
    rw [← mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp_rw [h1]
  rw [← Finset.sum_mul, AddChar.sum_mulShift _ hψ, ZMod.card]
  by_cases hj : j = a
  · subst hj
    simp
  · rw [if_neg hj, if_neg (sub_ne_zero.mpr hj)]
    simp

/-- [proved-standard] **Every operator, times `n`, is a sum of words.** -/
theorem operator_eq_words [IsDomain R] {ψ : AddChar (ZMod n) R} (hψ : ψ.IsPrimitive)
    (T : (ZMod n → R) →ₗ[R] (ZMod n → R)) (f : ZMod n → R) :
    (n : R) • T f =
      ∑ a, ∑ b, (T (Pi.single b 1) a * f b) • ∑ c, ψ (-(c * a)) • clockBy ψ c (shiftBy (a - b) (fun _ => 1)) := by
  funext j
  have hT : T f = ∑ b, f b • T (Pi.single b 1) := by
    have hs : ∀ b : ZMod n, (fun j => if b = j then (1 : R) else 0) = Pi.single b 1 := by
      intro b
      funext x
      simp [Pi.single_apply, eq_comm]
    conv_lhs => rw [pi_eq_sum_univ f]
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, hs]
  have hw : ∀ a b : ZMod n,
      (∑ c, ψ (-(c * a)) • clockBy ψ c (shiftBy (a - b) (fun _ : ZMod n => (1 : R)))) j =
        (n : R) * (if j = a then 1 else 0) := by
    intro a b
    rw [← words_span_single hψ a b (fun _ => 1)]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hw ⊢
  simp_rw [hw]
  rw [hT]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single j]
  · simp
    ring
  · intro a _ ha
    simp [Ne.symm ha]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- [proved-standard] A primitive character separates sites. -/
theorem primitive_injective [IsDomain R] {ψ : AddChar (ZMod n) R} (hψ : ψ.IsPrimitive) {a b : ZMod n}
    (hab : ψ a = ψ b) : a = b := by
  have h1 : ψ (a - b) = 1 := by
    have hb : ψ b * ψ (-b) = 1 := by rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, hab, hb]
  exact sub_eq_zero.mp ((RingFold.primitive_eq_one_iff hψ _).mp h1)

/-- [proved-standard] **Only scalars commute with the shift and the clock** (Stone and von Neumann on a ring): a linear operator
that commutes with the shift by one and the clock by one is a multiple of the identity. -/
theorem commutes_shift_clock_scalar [IsDomain R] {ψ : AddChar (ZMod n) R} (hψ : ψ.IsPrimitive)
    (T : (ZMod n → R) →ₗ[R] (ZMod n → R))
    (hX : ∀ f, T (shiftBy 1 f) = shiftBy 1 (T f)) (hZ : ∀ f, T (clockBy ψ 1 f) = clockBy ψ 1 (T f)) :
    ∃ μ : R, ∀ f, T f = μ • f := by
  classical
  set e : ZMod n → ZMod n → R := fun b => Pi.single b 1 with he
  -- each basis state is carried to a multiple of itself
  have hdiag : ∀ b a, a ≠ b → T (e b) a = 0 := by
    intro b a hab
    have hc : clockBy ψ 1 (e b) = ψ b • e b := by
      funext x
      by_cases hx : x = b
      · subst hx; simp [clockBy, he]
      · simp [clockBy, he, hx]
    have h := congrFun (hZ (e b)) a
    rw [hc, map_smul] at h
    simp only [Pi.smul_apply, smul_eq_mul, clockBy, one_mul] at h
    have h2 : (ψ b - ψ a) * T (e b) a = 0 := by linear_combination h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd (primitive_injective hψ (sub_eq_zero.mp h3)).symm hab
    · exact h3
  -- the multiple does not change along the shift
  have hshift : ∀ b, shiftBy 1 (e b) = e (b + 1) := by
    intro b
    funext x
    simp only [shiftBy, he, Pi.single_apply]
    congr 1
    exact propext ⟨fun h => by rw [← h]; ring, fun h => by rw [h]; ring⟩
  have hstep : ∀ b, T (e (b + 1)) (b + 1) = T (e b) b := by
    intro b
    have h := congrFun (hX (e b)) (b + 1)
    rw [hshift] at h
    rw [h]
    simp [shiftBy]
  have hconst : ∀ k : ℕ, T (e (k : ZMod n)) (k : ZMod n) = T (e 0) 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, hstep, ih]
  have hall : ∀ b, T (e b) b = T (e 0) 0 := by
    intro b
    have := hconst b.val
    rwa [ZMod.natCast_zmod_val] at this
  refine ⟨T (e 0) 0, fun f => ?_⟩
  funext a
  have hT : T f = ∑ b, f b • T (e b) := by
    have hs : ∀ b : ZMod n, (fun j => if b = j then (1 : R) else 0) = e b := by
      intro b
      funext x
      simp [he, Pi.single_apply, eq_comm]
    conv_lhs => rw [pi_eq_sum_univ f]
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, hs]
  rw [hT]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · rw [hall]; ring
  · intro b _ hb
    rw [hdiag b a (Ne.symm hb), mul_zero]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- [proved-standard] **A move is fixed by its table up to a scalar.** Two linear operators that carry the words by the same
table differ by a scalar, where one of them has a linear inverse. -/
theorem Carries.unique [IsDomain R] {ψ : AddChar (ZMod n) R} (hψ : ψ.IsPrimitive) {h : ZMod n}
    {g : Matrix (Fin 2) (Fin 2) (ZMod n)} (U V V' : (ZMod n → R) →ₗ[R] (ZMod n → R))
    (hU : Carries ψ h U g) (hV : Carries ψ h V g) (hV'V : ∀ f, V' (V f) = f) (hVV' : ∀ f, V (V' f) = f) :
    ∃ μ : R, ∀ f, U f = μ • V f := by
  have hback : ∀ s c f, V' (weyl ψ h (g 0 0 * s + g 0 1 * c) (g 1 0 * s + g 1 1 * c) f) = weyl ψ h s c (V' f) := by
    intro s c f
    conv_lhs => rw [← hVV' f, ← hV, hV'V]
  have hcomm : ∀ s c f, (V'.comp U) (weyl ψ h s c f) = weyl ψ h s c ((V'.comp U) f) := by
    intro s c f
    simp only [LinearMap.comp_apply]
    rw [hU, hback]
  obtain ⟨μ, hμ⟩ := commutes_shift_clock_scalar hψ (V'.comp U)
    (fun f => by rw [← weyl_zero_clock ψ h, hcomm, weyl_zero_clock])
    (fun f => by rw [← weyl_zero_shift ψ h, hcomm, weyl_zero_shift])
  refine ⟨μ, fun f => ?_⟩
  have h1 := hμ f
  simp only [LinearMap.comp_apply] at h1
  rw [← hVV' (U f), h1, map_smul]

/-! ## The relations -/

omit [NeZero n] [CommRing R] in
/-- [proved-standard] Dilations multiply. -/
theorem dilate_dilate (u v : (ZMod n)ˣ) (f : ZMod n → R) : dilate u (dilate v f) = dilate (u * v) f := by
  funext a
  simp only [dilate]
  congr 1
  rw [mul_inv_rev, Units.val_mul, mul_assoc]

omit [NeZero n] in
/-- [proved-standard] A dilation by `u` carries the half shear by `t` to the half shear by `t·u⁻²`. -/
theorem dilate_chirpBy (ψ : AddChar (ZMod n) R) (h t : ZMod n) (u : (ZMod n)ˣ) (f : ZMod n → R) :
    dilate u (chirpBy ψ h t f) = chirpBy ψ h (t * ↑u⁻¹ * ↑u⁻¹) (dilate u f) := by
  funext a
  simp only [dilate, chirpBy]
  congr 2
  ring

/-- [proved-standard] Fourier carries the dilation by `u` to the dilation by `u⁻¹`. -/
theorem fourier_dilate (ψ : AddChar (ZMod n) R) (u : (ZMod n)ˣ) (f : ZMod n → R) :
    ShiftClock.fourier ψ (dilate u f) = dilate u⁻¹ (ShiftClock.fourier ψ f) := by
  funext j
  simp only [ShiftClock.fourier, dilate, inv_inv]
  refine Fintype.sum_equiv (Units.mulLeft u⁻¹) _ _ fun k => ?_
  simp only [Units.mulLeft_apply]
  congr 2
  have hu : (u : ZMod n) * (↑u⁻¹ : ZMod n) = 1 := Units.mul_inv u
  linear_combination (-(j * k)) * hu

/-- [proved-standard] Turning around commutes with Fourier. -/
theorem fourier_turn (ψ : AddChar (ZMod n) R) (f : ZMod n → R) :
    ShiftClock.fourier ψ (turn f) = turn (ShiftClock.fourier ψ f) := by
  funext j
  simp only [ShiftClock.fourier, turn]
  refine Fintype.sum_equiv (Equiv.neg (ZMod n)) _ _ fun k => ?_
  simp only [Equiv.neg_apply]
  congr 2
  ring

omit [NeZero n] in
/-- [proved-standard] Turning around commutes with every half shear. -/
theorem chirpBy_turn (ψ : AddChar (ZMod n) R) (h t : ZMod n) (f : ZMod n → R) :
    chirpBy ψ h t (turn f) = turn (chirpBy ψ h t f) := by
  funext a
  simp only [chirpBy, turn]
  congr 2
  ring

omit [NeZero n] [CommRing R] in
/-- [proved-standard] Turning around commutes with every dilation. -/
theorem dilate_turn (u : (ZMod n)ˣ) (f : ZMod n → R) : dilate u (turn f) = turn (dilate u f) := by
  funext a
  simp only [dilate, turn]
  congr 1
  ring

omit [NeZero n] in
/-- [proved-standard] On the tables, Fourier twice is `−1`. -/
theorem table_turn_sq : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod n)) * !![0, -1; 1, 0] = !![-1, 0; 0, -1] := by
  simp

omit [NeZero n] in
/-- [proved-standard] On the tables, Fourier carries the boost by `u` to the boost by `u⁻¹`. -/
theorem table_turn_boost (u : (ZMod n)ˣ) :
    (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod n)) * !![(u : ZMod n), 0; 0, (↑u⁻¹ : ZMod n)] =
      !![(↑u⁻¹ : ZMod n), 0; 0, (u : ZMod n)] * !![0, -1; 1, 0] := by
  simp

omit [NeZero n] in
/-- [proved-standard] **On the tables, the quarter turn after the half shear by one cubes to one.** -/
theorem table_cube :
    ((!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod n)) * !![1, 0; 1, 1]) * (!![0, -1; 1, 0] * !![1, 0; 1, 1]) *
      (!![0, -1; 1, 0] * !![1, 0; 1, 1]) = 1 := by
  simp [Matrix.one_fin_two]

omit [NeZero n] in
/-- [proved-standard] **On the tables, the quarter turn after the half shear by minus one cubes to `−1`.** -/
theorem table_cube_inv :
    ((!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod n)) * !![1, 0; -1, 1]) * (!![0, -1; 1, 0] * !![1, 0; -1, 1]) *
      (!![0, -1; 1, 0] * !![1, 0; -1, 1]) = !![-1, 0; 0, -1] := by
  simp

omit [NeZero n] in
/-- [proved-standard] **The full shear does not close in three:** the quarter turn after the shear by two cubes to
`[[−4, −3], [3, 2]]`, which is `−1` plus a table with `±3` in every place, so it is no scalar unless `3` divides `n` (and on a
ring of three sites the shear by two is the half shear by minus one). -/
theorem table_full_shear_cube :
    ((!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod n)) * !![1, 0; 2, 1]) * (!![0, -1; 1, 0] * !![1, 0; 2, 1]) *
      (!![0, -1; 1, 0] * !![1, 0; 2, 1]) = !![-4, -3; 3, 2] := by
  simp only [Matrix.mul_fin_two]
  congr 1 ; ring_nf

/-! ## The cube carries a Gauss sum -/

/-- [definition] The Gauss sum of the half shear by `t`: `Σ_k ψ(h·t·k²)`. -/
def gauss (ψ : AddChar (ZMod n) R) (h t : ZMod n) : R := ∑ k, ψ (h * t * (k * k))

/-- [proved-standard] **Fourier, a half shear by a square root of one, Fourier:** completing the square,
`(F Q_t F g)(j) = γ_t·ψ(−h·t·j²)·Σ_l ψ(−t·j·l)·ψ(−h·t·l²)·g(l)`. -/
theorem fourier_chirp_fourier (ψ : AddChar (ZMod n) R) {h t : ZMod n} (hh : 2 * h = 1) (ht : t * t = 1)
    (g : ZMod n → R) (j : ZMod n) :
    ShiftClock.fourier ψ (chirpBy ψ h t (ShiftClock.fourier ψ g)) j =
      gauss ψ h t * ψ (-(h * t * (j * j))) * ∑ l, ψ (-(t * (j * l))) * (ψ (-(h * t * (l * l))) * g l) := by
  simp only [ShiftClock.fourier, chirpBy, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hsq : ∀ m : ZMod n, ∑ k, ψ (h * t * (k * k) + k * m) = ψ (-(h * t * (m * m))) * gauss ψ h t := by
    intro m
    rw [gauss, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight (t * m)) _ _ fun k => ?_
    simp only [Equiv.coe_addRight]
    rw [← AddChar.map_add_eq_mul]
    congr 1
    linear_combination (-(k * m)) * hh + (-(2 * h * k * m) - h * t * (m * m)) * ht
  have hterm : ∀ k, ψ (j * k) * (ψ (h * t * (k * k)) * (ψ (k * l) * g l)) =
      ψ (h * t * (k * k) + k * (j + l)) * g l := by
    intro k
    rw [phase_phase, phase_phase]
    congr 2
    ring
  simp_rw [hterm]
  rw [← Finset.sum_mul, hsq, phase_phase]
  have hsplit : ψ (-(h * t * ((j + l) * (j + l)))) =
      ψ (-(h * t * (j * j))) * ψ (-(t * (j * l)) + -(h * t * (l * l))) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    linear_combination (-(t * j * l)) * hh
  rw [hsplit]
  ring

/-- [proved-standard] **The cube of the quarter turn after the half shear is a Gauss sum:** `(F Q_1)³ = n·γ`, with
`γ = Σ_k ψ(h·k²)`. -/
theorem fourier_chirp_cubed [IsDomain R] {ψ : AddChar (ZMod n) R} (hψ : ψ.IsPrimitive) {h : ZMod n} (hh : 2 * h = 1)
    (f : ZMod n → R) :
    ShiftClock.fourier ψ (chirpBy ψ h 1 (ShiftClock.fourier ψ (chirpBy ψ h 1 (ShiftClock.fourier ψ (chirpBy ψ h 1 f))))) =
      fun a => (n : R) * gauss ψ h 1 * f a := by
  funext j
  rw [fourier_chirp_fourier ψ hh (mul_one 1)]
  have hcancel : ∀ l, ψ (-(1 * (j * l))) * (ψ (-(h * 1 * (l * l))) *
      chirpBy ψ h 1 (ShiftClock.fourier ψ (chirpBy ψ h 1 f)) l) =
        ψ (-(j * l)) * ShiftClock.fourier ψ (chirpBy ψ h 1 f) l := by
    intro l
    simp only [chirpBy, one_mul, mul_one]
    rw [← mul_assoc (ψ (-(h * (l * l)))), ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, one_mul]
  simp_rw [hcancel]
  have hbar := congrFun (ShiftClock.fourierBar_fourier ψ hψ (chirpBy ψ h 1 f)) j
  simp only [ShiftClock.fourierBar] at hbar
  rw [hbar]
  simp only [chirpBy, mul_one]
  have h1 : ψ (-(h * (j * j))) * ψ (h * (j * j)) = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  linear_combination (gauss ψ h 1 * (n : R) * f j) * h1

/-- [proved-standard] **With the half shear by minus one the cube is the Gauss sum times Fourier twice:**
`(F Q_(−1))³ = γ̄·F²`, with `γ̄ = Σ_k ψ(−h·k²)`. -/
theorem fourier_chirpInv_cubed [IsDomain R] {ψ : AddChar (ZMod n) R} (hψ : ψ.IsPrimitive) {h : ZMod n}
    (hh : 2 * h = 1) (f : ZMod n → R) :
    ShiftClock.fourier ψ (chirpBy ψ h (-1) (ShiftClock.fourier ψ (chirpBy ψ h (-1)
      (ShiftClock.fourier ψ (chirpBy ψ h (-1) f))))) =
      fun a => gauss ψ h (-1) * ShiftClock.fourier ψ (ShiftClock.fourier ψ f) a := by
  funext j
  rw [fourier_chirp_fourier ψ hh (by ring)]
  have hcancel : ∀ l, ψ (-(-1 * (j * l))) * (ψ (-(h * -1 * (l * l))) *
      chirpBy ψ h (-1) (ShiftClock.fourier ψ (chirpBy ψ h (-1) f)) l) =
        ψ (j * l) * ShiftClock.fourier ψ (chirpBy ψ h (-1) f) l := by
    intro l
    simp only [chirpBy]
    rw [← mul_assoc (ψ (-(h * -1 * (l * l)))), ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one,
      one_mul]
    congr 2
    ring
  simp_rw [hcancel]
  have htw := RingFold.fourier_twice_turns_around hψ (chirpBy ψ h (-1) f) j
  have htw' := RingFold.fourier_twice_turns_around hψ f j
  simp only [ShiftClock.fourier]
  rw [htw, htw']
  simp only [chirpBy]
  have h1 : ψ (-(h * -1 * (j * j))) * ψ (h * -1 * (-j * -j)) = 1 := by
    rw [← AddChar.map_add_eq_mul, show -(h * -1 * (j * j)) + h * -1 * (-j * -j) = 0 by ring, AddChar.map_zero_eq_one]
  linear_combination (gauss ψ h (-1) * (n : R) * f (-j)) * h1

/-! ## The place two -/

omit [NeZero n] in
/-- [proved-standard] A multiplication that shears the clock by one, followed around the ring:
`φ(k) = λᵏ·ψ(1 + 2 + ⋯ + k)·φ(0)`. -/
theorem chirp_phase_iterate (ψ : AddChar (ZMod n) R) (φ : ZMod n → R) (w : R)
    (hφ : ∀ a, φ (a + 1) = w * ψ (a + 1) * φ a) (k : ℕ) :
    φ k = w ^ k * ψ ((∑ i ∈ Finset.range k, (i + 1) : ℕ) : ZMod n) * φ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs : ((∑ i ∈ Finset.range (k + 1), (i + 1) : ℕ) : ZMod n) =
        ((∑ i ∈ Finset.range k, (i + 1) : ℕ) : ZMod n) + ((k : ZMod n) + 1) := by
      rw [Finset.sum_range_succ]
      push_cast
      ring
    rw [Nat.cast_succ, hφ, ih, hs, AddChar.map_add_eq_mul ψ _ ((k : ZMod n) + 1)]
    ring

omit [NeZero n] in
/-- [proved-standard] Around the whole ring: `λⁿ·ψ(1 + 2 + ⋯ + n) = 1` where `φ(0) ≠ 0`. -/
theorem chirp_phase_cycle [IsDomain R] (ψ : AddChar (ZMod n) R) (φ : ZMod n → R) (w : R)
    (hφ : ∀ a, φ (a + 1) = w * ψ (a + 1) * φ a) (h0 : φ 0 ≠ 0) :
    w ^ n * ψ ((∑ i ∈ Finset.range n, (i + 1) : ℕ) : ZMod n) = 1 := by
  have h := chirp_phase_iterate ψ φ w hφ n
  rw [ZMod.natCast_self] at h
  have h2 : (w ^ n * ψ ((∑ i ∈ Finset.range n, (i + 1) : ℕ) : ZMod n) - 1) * φ 0 = 0 := by
    linear_combination -h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right h0)

/-- [proved-standard] `1 + 2 + ⋯ + n` doubled is `n·(n + 1)`. -/
theorem sum_succ_mul_two (k : ℕ) : (∑ i ∈ Finset.range k, (i + 1)) * 2 = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    ring

/-- [proved-standard] **On a ring of `2m` sites the half shear's phase is a root of minus one:** `λ^(2m) = −1`. -/
theorem chirp_phase_even {m : ℕ} [NeZero m] [IsDomain R] {ψ : AddChar (ZMod (2 * m)) R} (hψ : ψ.IsPrimitive)
    (φ : ZMod (2 * m) → R) (w : R) (hφ : ∀ a, φ (a + 1) = w * ψ (a + 1) * φ a) (h0 : φ 0 ≠ 0) :
    w ^ (2 * m) = -1 := by
  have : NeZero (2 * m) := ⟨by have := NeZero.ne m; omega⟩
  have hc := chirp_phase_cycle ψ φ w hφ h0
  have hs : (∑ i ∈ Finset.range (2 * m), (i + 1)) = 2 * m * m + m := by
    have h2 := sum_succ_mul_two (2 * m)
    have : (∑ i ∈ Finset.range (2 * m), (i + 1)) * 2 = (2 * m * m + m) * 2 := by rw [h2]; ring
    omega
  have hm : (((∑ i ∈ Finset.range (2 * m), (i + 1)) : ℕ) : ZMod (2 * m)) = ((m : ℕ) : ZMod (2 * m)) := by
    rw [hs, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  rw [hm, RingFold.half_turn_reads_neg_one hψ] at hc
  linear_combination -hc

/-- [proved-standard] **On an odd ring the half shear's phase is a root of one:** `λⁿ = 1`. -/
theorem chirp_phase_odd {m : ℕ} [IsDomain R] (ψ : AddChar (ZMod (2 * m + 1)) R)
    (φ : ZMod (2 * m + 1) → R) (w : R) (hφ : ∀ a, φ (a + 1) = w * ψ (a + 1) * φ a) (h0 : φ 0 ≠ 0) :
    w ^ (2 * m + 1) = 1 := by
  have hc := chirp_phase_cycle ψ φ w hφ h0
  have hs : (∑ i ∈ Finset.range (2 * m + 1), (i + 1)) = (2 * m + 1) * (m + 1) := by
    have h2 := sum_succ_mul_two (2 * m + 1)
    have : (∑ i ∈ Finset.range (2 * m + 1), (i + 1)) * 2 = ((2 * m + 1) * (m + 1)) * 2 := by rw [h2]; ring
    omega
  rw [hs, Nat.cast_mul, ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one, mul_one] at hc
  exact hc

/-- [proved-standard] **An even ring holds no half shear of its own:** where the phase `λ` is a phase `ψ(k)` of the ring, the
only state that shears the clock by one is zero. -/
theorem no_half_shear_on_even_ring {m : ℕ} [NeZero m] [IsDomain R] {ψ : AddChar (ZMod (2 * m)) R}
    (hψ : ψ.IsPrimitive) (φ : ZMod (2 * m) → R) (k : ZMod (2 * m))
    (hφ : ∀ a, φ (a + 1) = ψ k * ψ (a + 1) * φ a) : ∀ a, φ a = 0 := by
  have : NeZero (2 * m) := ⟨by have := NeZero.ne m; omega⟩
  have h0 : φ 0 = 0 := by
    by_contra h0
    have he := chirp_phase_even hψ φ (ψ k) hφ h0
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one] at he
    have hne : ψ ((m : ℕ) : ZMod (2 * m)) ≠ 1 := by
      intro h1
      have h2 := (RingFold.primitive_eq_one_iff hψ _).mp h1
      rw [ZMod.natCast_eq_zero_iff] at h2
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne m)) h2
      have := NeZero.ne m
      omega
    rw [RingFold.half_turn_reads_neg_one hψ] at hne
    exact hne he.symm
  intro a
  have h := chirp_phase_iterate ψ φ (ψ k) hφ a.val
  rw [ZMod.natCast_zmod_val, h0, mul_zero] at h
  exact h

/-- [proved-standard] **A ring twice as long carries the root:** on a ring of `4m` sites a primitive character's step `ζ = ψ(1)`
has `ζ^(2m) = −1`. -/
theorem double_ring_root {m : ℕ} [NeZero m] [IsDomain R] {ψ : AddChar (ZMod (2 * (2 * m))) R} (hψ : ψ.IsPrimitive) :
    ψ 1 ^ (2 * m) = -1 := by
  have : NeZero (2 * m) := ⟨by have := NeZero.ne m; omega⟩
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  exact RingFold.half_turn_reads_neg_one hψ

/-! ## The scalar's square at a prime -/

/-- [proved-standard] On a ring of an odd prime of sites, `Σ_k ψ(s·k²)` is the Gauss sum of the quadratic character against the
character moved by `s`, for `s ≠ 0`: the count of square roots of `x` is `(x | p) + 1`. -/
theorem sum_phase_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*} [CommRing K] [IsDomain K]
    {ψ : AddChar (ZMod p) K} (hψ : ψ.IsPrimitive) {s : ZMod p} (hs : s ≠ 0) :
    ∑ k, ψ (s * (k * k)) = gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom K)) (ψ.mulShift s) := by
  classical
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  set χ : MulChar (ZMod p) K := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom K) with hχ
  have hc : ∀ x : ZMod p, ((Finset.univ.filter (fun k : ZMod p => k ^ 2 = x)).card : K) = χ x + 1 := by
    intro x
    have h1 := quadraticChar_card_sqrts hF x
    rw [Set.toFinset_ofPred] at h1
    have h2 := congrArg (Int.cast : ℤ → K) h1
    push_cast at h2
    simpa [hχ, MulChar.ringHomComp_apply] using h2
  have hcount : ∀ F : ZMod p → K,
      ∑ k, F (k * k) = ∑ x, ((Finset.univ.filter (fun k : ZMod p => k ^ 2 = x)).card : K) * F x := by
    intro F
    simp_rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [sq]
  rw [hcount (fun y => ψ (s * y))]
  simp_rw [hc, add_mul, one_mul, Finset.sum_add_distrib]
  have h0 : ∑ x : ZMod p, ψ (s * x) = 0 := by
    have h3 := AddChar.sum_mulShift s hψ
    simp_rw [mul_comm _ s] at h3
    rw [h3, if_neg hs, Nat.cast_zero]
  rw [h0, add_zero, gaussSum]
  simp [AddChar.mulShift_apply]

/-- [proved-standard] **The Galois move by a non-square turns the scalar around:** on a ring of an odd prime `p` of sites,
moving the character by `a ≠ 0` multiplies the Gauss sum of the half shear by `(a | p)`: `γ_a = (a | p)·γ_1`. So no relation of
the ring's own algebra tells `γ` from `−γ`; which one it is, is read where the ring's phases are placed in a continuum. -/
theorem gauss_galois {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*} [CommRing K] [IsDomain K]
    {ψ : AddChar (ZMod p) K} (hψ : ψ.IsPrimitive) {h : ZMod p} (hh : 2 * h = 1) {a : ZMod p} (ha : a ≠ 0) :
    gauss ψ h a = (quadraticChar (ZMod p) a : K) * gauss ψ h 1 := by
  have hne0 : h ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hh
    exact zero_ne_one hh
  set χ : MulChar (ZMod p) K := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom K) with hχ
  have hχq : χ.IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp _
  have e1 : gauss ψ h a = χ (h * a) * gaussSum χ ψ := by
    rw [gauss, sum_phase_sq hp2 hψ (mul_ne_zero hne0 ha)]
    have := gaussSum_mulShift_eq χ ψ (Units.mk0 (h * a) (mul_ne_zero hne0 ha))
    rw [Units.val_mk0] at this
    rw [this, hχq.inv]
  have e2 : gauss ψ h 1 = χ h * gaussSum χ ψ := by
    rw [gauss, mul_one, sum_phase_sq hp2 hψ hne0]
    have := gaussSum_mulShift_eq χ ψ (Units.mk0 h hne0)
    rw [Units.val_mk0] at this
    rw [this, hχq.inv]
  rw [e1, e2, map_mul]
  simp only [hχ, MulChar.ringHomComp_apply, eq_intCast]
  ring

/-- [proved-standard] **The Gauss sum of the half shear squares to `(−1 | p)·p`** on a ring of an odd prime `p` of sites, over a
domain of characteristic other than two. -/
theorem gauss_chirp_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*} [CommRing K] [IsDomain K]
    (hK : ringChar K ≠ 2) {ψ : AddChar (ZMod p) K} (hψ : ψ.IsPrimitive) {h : ZMod p} (hh : 2 * h = 1) :
    gauss ψ h 1 ^ 2 = (quadraticChar (ZMod p) (-1) : K) * p := by
  classical
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  set χ : MulChar (ZMod p) K := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom K) with hχ
  have hχ1 : χ ≠ 1 := by
    obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' hF
    refine MulChar.ne_one_iff.mpr ⟨a, ?_⟩
    simpa only [hχ, MulChar.ringHomComp_apply, ha, eq_intCast, Int.cast_neg, Int.cast_one] using
      Ring.neg_one_ne_one_of_char_ne_two hK
  have hχq : χ.IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp _
  have hne0 : h ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hh
    exact zero_ne_one hh
  have hψ' : (ψ.mulShift h).IsPrimitive := by
    refine AddChar.IsPrimitive.of_ne_one fun h1 => hne0 ?_
    have h2 := DFunLike.congr_fun h1 1
    rw [AddChar.mulShift_apply, mul_one, AddChar.one_apply] at h2
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    exact (RingFold.primitive_eq_one_iff hψ h).mp h2
  have hG : gauss ψ h 1 = gaussSum χ (ψ.mulShift h) := by
    rw [gauss, mul_one, sum_phase_sq hp2 hψ hne0]
  rw [hG, gaussSum_sq hχ1 hχq hψ', ZMod.card]
  simp [hχ, MulChar.ringHomComp_apply]

/-- [proved-standard] **The sixth power is a sign times a cube:** `(F Q_1)⁶ = (−1 | p)·p³` on a ring of an odd prime `p` of
sites. Normalized by `p` each time Fourier is applied, the six moves come back to `(−1 | p)`: the sign algebra reaches. -/
theorem fourier_chirp_sixth {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*} [CommRing K] [IsDomain K]
    (hK : ringChar K ≠ 2) {ψ : AddChar (ZMod p) K} (hψ : ψ.IsPrimitive) {h : ZMod p} (hh : 2 * h = 1)
    (f : ZMod p → K) :
    haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    ShiftClock.fourier ψ (chirpBy ψ h 1 (ShiftClock.fourier ψ (chirpBy ψ h 1 (ShiftClock.fourier ψ (chirpBy ψ h 1
      (ShiftClock.fourier ψ (chirpBy ψ h 1 (ShiftClock.fourier ψ (chirpBy ψ h 1 (ShiftClock.fourier ψ
        (chirpBy ψ h 1 f))))))))))) =
      fun a => (quadraticChar (ZMod p) (-1) : K) * p ^ 3 * f a := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [fourier_chirp_cubed hψ hh f, fourier_chirp_cubed hψ hh]
  funext a
  have hg := gauss_chirp_sq hp2 hK hψ hh
  linear_combination ((p : K) ^ 2 * f a) * hg

end Holonics.Geometry.RingGroup
