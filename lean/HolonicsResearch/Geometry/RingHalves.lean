import Mathlib
import HolonicsResearch.Geometry.ShiftClock
import HolonicsResearch.Geometry.RingMoves
import HolonicsResearch.Geometry.RingFold
import HolonicsResearch.Geometry.RingGroup

/-!
# The sign splits a prime ring's states in two halves the moves keep, each whole, and the sign is all that commutes with them

[proved-standard] Source: the record of December 5 on the ring's group
(`research/records/2026-12-05_A_RINGS_MOVES_ARE_ITS_TABLES_THE_CUBE_OF_THE_TURN_AND_HALF_SHEAR_IS_A_GAUSS_SUM_THE_SIGN_SPLITS_ITS_STATES_IN_TWO_AND_AN_EVEN_RING_NEEDS_ONE_TWICE_AS_LONG.md`),
step 1d of landmark 1. On a ring of an odd prime `p` of sites, with a primitive character into a field of characteristic other
than two, turning around commutes with Fourier, every half shear and every dilation (`Geometry/RingGroup`). So the even states
(`f(−a) = f(a)`) and the odd states (`f(−a) = −f(a)`) are each carried to themselves.

What is proved.

1. **The halves are kept** (`even_kept`, `odd_kept`): Fourier, every half shear and every dilation carry each half into itself.
2. **A half shear sum cuts a state to one orbit of the sign** (`cut_mem`, `card_ne_zero`): a space kept by every half shear holds,
   with each state, the state cut to the sites `a` with `h·a² = x`, for every `x`. On a prime ring those sites are `{c, −c}`
   (`sq_eq_sq_iff`).
3. **The odd half is whole** (`odd_irreducible`): a nonzero space of odd states kept by the half shears and the dilations is the
   whole odd half. Fourier is not needed: the triangular moves alone hold it.
4. **The even half is whole** (`even_irreducible`): a nonzero space of even states kept by Fourier and the half shears is the
   whole even half. The dilations are not needed, and Fourier is: without it the state at the site zero alone is kept, because
   the half shears and the dilations fix it.
5. **Only the identity and the sign commute with the moves** (`commutant_is_sign`): a linear operator that commutes with
   Fourier, every half shear and every dilation is `α + β·turn`. **Nothing crosses** (`no_crossing`): such an operator that
   carries the even half into the odd half is zero on it.
6. **The dilations are words in Fourier and the half shears** (`table_word_boost`, `dilate_is_word`): the word
   `Q_(u⁻¹)·F·Q_u·F·Q_(u⁻¹)·F` has the table `diag(u, u⁻¹)`, so it is the dilation by `u` times a nonzero scalar. So Fourier and
   the half shears hold the odd half whole as well (`odd_irreducible_of_fourier`): both halves need the same moves, and they
   differ under the triangular moves alone, where the odd half stays whole and the even half does not.

This is the smallest case of Howe's correspondence: the sign group `{1, −1}` is the partner of the ring's group, and its two
characters answer to the two halves, each whole and different from the other.

Limits. The counts `(p + 1)/2` and `(p − 1)/2` of the halves are not stated as dimensions. On a ring that is not prime the
dilations do not reach every nonzero site from one, and the halves split further; nothing here is stated for it. Over a field
of characteristic two the halves coincide and the even half is not whole (the state `δ₁ + δ₋₁` on three sites is kept); the
hypothesis `2 ≠ 0` is needed.

Computational object: a ring's states under the helical pair interaction and its cell holonomies; the sign is the turn of the
pair, read as the half-turn of the winding guide's helix.

Consumers: atlas `motion.sign-splits-a-prime-ring-in-two-whole-halves`.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Holonics.Geometry.RingHalves

open Holonics.Geometry
open Holonics.Geometry.RingMoves (dilate)
open Holonics.Geometry.RingGroup (chirpBy turn)

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]

instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

/-- [definition] The even half: states that turning around leaves as they are. -/
def evenHalf : Submodule K (ZMod p → K) where
  carrier := {f | turn f = f}
  add_mem' := by
    intro f g hf hg
    simp only [Set.mem_ofPred_eq] at *
    funext a
    have h1 := congrFun hf a
    have h2 := congrFun hg a
    simp only [turn, Pi.add_apply] at *
    rw [h1, h2]
  zero_mem' := by
    funext a
    simp [turn]
  smul_mem' := by
    intro c f hf
    simp only [Set.mem_ofPred_eq] at *
    funext a
    have h1 := congrFun hf a
    simp only [turn, Pi.smul_apply, smul_eq_mul] at *
    rw [h1]

/-- [definition] The odd half: states that turning around carries to their opposite. -/
def oddHalf : Submodule K (ZMod p → K) where
  carrier := {f | turn f = -f}
  add_mem' := by
    intro f g hf hg
    simp only [Set.mem_ofPred_eq] at *
    funext a
    have h1 := congrFun hf a
    have h2 := congrFun hg a
    simp only [turn, Pi.add_apply, Pi.neg_apply] at *
    rw [h1, h2]
    ring
  zero_mem' := by
    funext a
    simp [turn]
  smul_mem' := by
    intro c f hf
    simp only [Set.mem_ofPred_eq] at *
    funext a
    have h1 := congrFun hf a
    simp only [turn, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at *
    rw [h1]
    ring

theorem mem_evenHalf {f : ZMod p → K} : f ∈ (evenHalf : Submodule K (ZMod p → K)) ↔ ∀ a, f (-a) = f a := by
  change turn f = f ↔ _
  exact ⟨fun h a => congrFun h a, fun h => funext h⟩

theorem mem_oddHalf {f : ZMod p → K} : f ∈ (oddHalf : Submodule K (ZMod p → K)) ↔ ∀ a, f (-a) = -f a := by
  change turn f = -f ↔ _
  exact ⟨fun h a => congrFun h a, fun h => funext h⟩

/-! ## The halves are kept -/

/-- [proved-standard] Fourier is additive in the state and carries opposites to opposites. -/
theorem fourier_neg (ψ : AddChar (ZMod p) K) (f : ZMod p → K) :
    ShiftClock.fourier ψ (-f) = -ShiftClock.fourier ψ f := by
  funext j
  simp [ShiftClock.fourier]

/-- [proved-standard] **The even half is kept** by Fourier, every half shear and every dilation. -/
theorem even_kept (ψ : AddChar (ZMod p) K) (h : ZMod p) {f : ZMod p → K}
    (hf : f ∈ (evenHalf : Submodule K (ZMod p → K))) :
    ShiftClock.fourier ψ f ∈ (evenHalf : Submodule K (ZMod p → K)) ∧
      (∀ t, chirpBy ψ h t f ∈ (evenHalf : Submodule K (ZMod p → K))) ∧
        ∀ u, dilate u f ∈ (evenHalf : Submodule K (ZMod p → K)) := by
  have hf' : turn f = f := hf
  refine ⟨?_, fun t => ?_, fun u => ?_⟩
  · change turn _ = _
    rw [← RingGroup.fourier_turn, hf']
  · change turn _ = _
    rw [← RingGroup.chirpBy_turn, hf']
  · change turn _ = _
    rw [← RingGroup.dilate_turn, hf']

/-- [proved-standard] **The odd half is kept** by Fourier, every half shear and every dilation. -/
theorem odd_kept (ψ : AddChar (ZMod p) K) (h : ZMod p) {f : ZMod p → K}
    (hf : f ∈ (oddHalf : Submodule K (ZMod p → K))) :
    ShiftClock.fourier ψ f ∈ (oddHalf : Submodule K (ZMod p → K)) ∧
      (∀ t, chirpBy ψ h t f ∈ (oddHalf : Submodule K (ZMod p → K))) ∧
        ∀ u, dilate u f ∈ (oddHalf : Submodule K (ZMod p → K)) := by
  have hf' : turn f = -f := hf
  refine ⟨?_, fun t => ?_, fun u => ?_⟩
  · change turn _ = _
    rw [← RingGroup.fourier_turn, hf', fourier_neg]
  · change turn _ = _
    rw [← RingGroup.chirpBy_turn, hf']
    funext a
    simp only [chirpBy, Pi.neg_apply, mul_neg]
  · change turn _ = _
    rw [← RingGroup.dilate_turn, hf']
    funext a
    simp only [dilate, Pi.neg_apply]

/-! ## A half shear sum cuts a state to one orbit of the sign -/

/-- [proved-standard] A primitive character of a prime ring into a field forces the field's characteristic off `p`. -/
theorem card_ne_zero {ψ : AddChar (ZMod p) K} (hψ : ψ.IsPrimitive) : (p : K) ≠ 0 := by
  intro hp0
  have hpr : p.Prime := Fact.out
  have : CharP K p := (CharP.charP_iff_prime_eq_zero hpr).mpr hp0
  have hpow : ψ 1 ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self, AddChar.map_zero_eq_one]
  have hsub : (ψ 1 - 1) ^ p = 0 := by rw [sub_pow_char, hpow, one_pow, sub_self]
  have h1 : ψ 1 = 1 := sub_eq_zero.mp (pow_eq_zero_iff hpr.ne_zero |>.mp hsub)
  exact one_ne_zero ((RingFold.primitive_eq_one_iff hψ 1).mp h1)

/-- [definition] The state cut to the sites `a` with `h·a² = x`. -/
def cut (h x : ZMod p) (f : ZMod p → K) : ZMod p → K := fun a => if h * (a * a) = x then f a else 0

/-- [proved-standard] **The half shears sum to a cut:** `Σ_t ψ(−t·x)·Q_t f = p·(f cut to h·a² = x)`. -/
theorem sum_chirps_eq_cut {ψ : AddChar (ZMod p) K} (hψ : ψ.IsPrimitive) (h x : ZMod p) (f : ZMod p → K) :
    ∑ t, ψ (-(t * x)) • chirpBy ψ h t f = (p : K) • cut h x f := by
  funext a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, chirpBy, cut]
  have h1 : ∀ t : ZMod p, ψ (-(t * x)) * (ψ (h * t * (a * a)) * f a) = ψ (t * (h * (a * a) - x)) * f a := by
    intro t
    rw [← mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp_rw [h1]
  rw [← Finset.sum_mul, AddChar.sum_mulShift _ hψ, ZMod.card]
  by_cases hx : h * (a * a) = x
  · rw [if_pos (sub_eq_zero.mpr hx), if_pos hx]
  · rw [if_neg (fun h0 => hx (sub_eq_zero.mp h0)), if_neg hx]
    simp

/-- [proved-standard] **A space kept by every half shear holds the cut of each of its states.** -/
theorem cut_mem {ψ : AddChar (ZMod p) K} (hψ : ψ.IsPrimitive) (h : ZMod p) {V : Submodule K (ZMod p → K)}
    (hQ : ∀ t, ∀ f ∈ V, chirpBy ψ h t f ∈ V) (x : ZMod p) {f : ZMod p → K} (hf : f ∈ V) : cut h x f ∈ V := by
  have hp := card_ne_zero hψ
  have hsum : ∑ t, ψ (-(t * x)) • chirpBy ψ h t f ∈ V :=
    Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (hQ t f hf)
  rw [sum_chirps_eq_cut hψ] at hsum
  have := Submodule.smul_mem V (p : K)⁻¹ hsum
  rwa [smul_smul, inv_mul_cancel₀ hp, one_smul] at this

/-- [proved-standard] On a prime ring, `h·a² = h·b²` exactly when `a = b` or `a = −b`, for `h ≠ 0`. -/
theorem sq_eq_sq_iff {h : ZMod p} (hh : h ≠ 0) (a b : ZMod p) : h * (a * a) = h * (b * b) ↔ a = b ∨ a = -b := by
  constructor
  · intro hab
    have h1 : h * ((a - b) * (a + b)) = 0 := by linear_combination hab
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 hh
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · exact Or.inl (sub_eq_zero.mp h3)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h3)
  · rintro (rfl | rfl) <;> ring

/-- [proved-standard] Every state is the sum of its cuts. -/
theorem sum_cuts (h : ZMod p) (f : ZMod p → K) : ∑ x, cut h x f = f := by
  funext a
  simp [Finset.sum_apply, cut]

theorem half_ne_zero {h : ZMod p} (hh : 2 * h = 1) : h ≠ 0 := by
  rintro rfl
  rw [mul_zero] at hh
  exact zero_ne_one hh

/-- [proved-standard] On a ring of an odd number of sites a nonzero site is not its own opposite. -/
theorem ne_neg_self {h : ZMod p} (hh : 2 * h = 1) {c : ZMod p} (hc : c ≠ 0) : c ≠ -c := by
  intro h1
  apply hc
  have h2 : 2 * c = 0 := by linear_combination h1
  have h3 : c = h * (2 * c) := by linear_combination (-c) * hh
  rw [h3, h2, mul_zero]

/-! ## The odd half is whole -/

/-- [definition] The odd state on the pair `{c, −c}`: one at `c`, minus one at `−c`. -/
def anti (c : ZMod p) : ZMod p → K := fun a => (if a = c then 1 else 0) - (if a = -c then 1 else 0)

theorem anti_mem_odd (c : ZMod p) : anti c ∈ (oddHalf : Submodule K (ZMod p → K)) := by
  rw [mem_oddHalf]
  intro a
  simp only [anti]
  have e1 : (-a = c) ↔ (a = -c) := ⟨fun h => by rw [← h, neg_neg], fun h => by rw [h, neg_neg]⟩
  have e2 : (-a = -c) ↔ (a = c) := neg_inj
  by_cases h1 : a = c <;> by_cases h2 : a = -c <;> simp [e1, e2, h1, h2, @eq_comm _ (-c) c]

/-- [proved-standard] A dilation by `u` carries the odd pair state at `c` to the one at `u·c`. -/
theorem dilate_anti (u : (ZMod p)ˣ) (c : ZMod p) : dilate u (anti c : ZMod p → K) = anti ((u : ZMod p) * c) := by
  funext a
  simp only [dilate, anti]
  have hu : (u : ZMod p) * (↑u⁻¹ : ZMod p) = 1 := Units.mul_inv u
  have hu' : (↑u⁻¹ : ZMod p) * (u : ZMod p) = 1 := Units.inv_mul u
  have e1 : ((↑u⁻¹ : ZMod p) * a = c) ↔ (a = (u : ZMod p) * c) := by
    constructor
    · intro h1; rw [← h1, ← mul_assoc, hu, one_mul]
    · intro h1; rw [h1, ← mul_assoc, hu', one_mul]
  have e2 : ((↑u⁻¹ : ZMod p) * a = -c) ↔ (a = -((u : ZMod p) * c)) := by
    constructor
    · intro h1
      have h3 : a = (u : ZMod p) * ((↑u⁻¹ : ZMod p) * a) := by rw [← mul_assoc, hu, one_mul]
      rw [h3, h1, mul_neg]
    · intro h1; rw [h1, mul_neg, ← mul_assoc, hu', one_mul]
  simp only [e1, e2]

/-- [proved-standard] An odd state cut to the orbit `{c, −c}` is its value at `c` times the odd pair state. -/
theorem cut_odd {h : ZMod p} (hh : 2 * h = 1) (hK2 : (2 : K) ≠ 0) {g : ZMod p → K}
    (hg : g ∈ (oddHalf : Submodule K (ZMod p → K))) (c : ZMod p) :
    cut h (h * (c * c)) g = g c • anti c := by
  rw [mem_oddHalf] at hg
  have hne := half_ne_zero hh
  have hg0 : g 0 = 0 := by
    have h1 := hg 0
    rw [neg_zero] at h1
    have h2 : (2 : K) * g 0 = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left hK2
  funext a
  simp only [cut, anti, Pi.smul_apply, smul_eq_mul, sq_eq_sq_iff hne]
  by_cases hc : c = 0
  · subst hc
    simp only [neg_zero, or_self]
    by_cases ha : a = 0
    · subst ha; simp [hg0]
    · simp [ha]
  · have hcc := ne_neg_self hh hc
    by_cases h1 : a = c
    · subst h1; simp [hcc]
    · by_cases h2 : a = -c
      · subst h2
        have : -c ≠ c := fun h3 => hcc h3.symm
        simp [this, hg c]
      · simp [h1, h2]

/-- [proved-standard] **The odd half is whole:** a nonzero space of odd states kept by every half shear and every dilation is the
whole odd half. -/
theorem odd_irreducible {ψ : AddChar (ZMod p) K} (hψ : ψ.IsPrimitive) {h : ZMod p} (hh : 2 * h = 1)
    (hK2 : (2 : K) ≠ 0) {V : Submodule K (ZMod p → K)} (hV : V ≤ oddHalf)
    (hQ : ∀ t, ∀ f ∈ V, chirpBy ψ h t f ∈ V) (hD : ∀ u, ∀ f ∈ V, dilate u f ∈ V) (hne : V ≠ ⊥) :
    V = oddHalf := by
  obtain ⟨f, hfV, hf0⟩ := (Submodule.ne_bot_iff V).mp hne
  obtain ⟨b, hb⟩ : ∃ b, f b ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hf0 (funext hall)
  -- the odd pair state at `b` is in `V`
  have hanti_b : (anti b : ZMod p → K) ∈ V := by
    have h1 := cut_mem hψ h hQ (h * (b * b)) hfV
    rw [cut_odd hh hK2 (hV hfV) b] at h1
    have h2 := Submodule.smul_mem V (f b)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hb, one_smul] at h2
  have hb0 : b ≠ 0 := by
    intro hb0
    subst hb0
    have h1 := (mem_oddHalf.mp (hV hfV)) 0
    rw [neg_zero] at h1
    have h2 : (2 : K) * f 0 = 0 := by linear_combination h1
    exact hb ((mul_eq_zero.mp h2).resolve_left hK2)
  -- the dilations carry it to every pair
  have hanti : ∀ c : ZMod p, (anti c : ZMod p → K) ∈ V := by
    intro c
    by_cases hc : c = 0
    · subst hc
      have : (anti 0 : ZMod p → K) = 0 := by funext a; simp [anti]
      rw [this]
      exact V.zero_mem
    · have hu : IsUnit (c * b⁻¹) := isUnit_iff_ne_zero.mpr (mul_ne_zero hc (inv_ne_zero hb0))
      have h1 := hD hu.unit _ hanti_b
      rw [dilate_anti, IsUnit.unit_spec, mul_assoc, inv_mul_cancel₀ hb0, mul_one] at h1
      exact h1
  apply le_antisymm hV
  intro g hg
  rw [← sum_cuts h g]
  refine Submodule.sum_mem _ fun x _ => ?_
  by_cases hx : ∃ c, h * (c * c) = x
  · obtain ⟨c, rfl⟩ := hx
    rw [cut_odd hh hK2 hg c]
    exact Submodule.smul_mem _ _ (hanti c)
  · push Not at hx
    have : cut h x g = 0 := by
      funext a
      simp [cut, hx a]
    rw [this]
    exact V.zero_mem

/-! ## The even half is whole -/

/-- [definition] The even state on the orbit `{c, −c}`: one on it, zero elsewhere. -/
def pair (h c : ZMod p) : ZMod p → K := cut h (h * (c * c)) (fun _ => 1)

/-- [proved-standard] An even state cut to the orbit `{c, −c}` is its value at `c` times the even pair state. -/
theorem cut_even {h : ZMod p} (hh : 2 * h = 1) {g : ZMod p → K}
    (hg : g ∈ (evenHalf : Submodule K (ZMod p → K))) (c : ZMod p) :
    cut h (h * (c * c)) g = g c • pair h c := by
  rw [mem_evenHalf] at hg
  have hne := half_ne_zero hh
  funext a
  simp only [pair, cut, Pi.smul_apply, smul_eq_mul]
  by_cases ha : h * (a * a) = h * (c * c)
  · rw [if_pos ha, if_pos ha, mul_one]
    rcases (sq_eq_sq_iff hne a c).mp ha with rfl | rfl
    · rfl
    · exact hg c
  · rw [if_neg ha, if_neg ha, mul_zero]

/-- [proved-standard] Fourier of the even pair state at a nonzero site, read at the site zero, is two. -/
theorem fourier_pair_zero {h : ZMod p} (hh : 2 * h = 1) (ψ : AddChar (ZMod p) K) {c : ZMod p} (hc : c ≠ 0) :
    ShiftClock.fourier ψ (pair h c : ZMod p → K) 0 = 2 := by
  have hne := half_ne_zero hh
  have hcc := ne_neg_self hh hc
  simp only [ShiftClock.fourier, pair, cut, zero_mul, AddChar.map_zero_eq_one, one_mul]
  simp_rw [sq_eq_sq_iff hne]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : Finset.univ.filter (fun a : ZMod p => a = c ∨ a = -c) = {c, -c} := by
    ext a
    simp
  rw [this, Finset.card_pair hcc]
  norm_num

/-- [proved-standard] **The even half is whole:** a nonzero space of even states kept by Fourier and every half shear is the
whole even half. The dilations are not needed. -/
theorem even_irreducible {ψ : AddChar (ZMod p) K} (hψ : ψ.IsPrimitive) {h : ZMod p} (hh : 2 * h = 1)
    (hK2 : (2 : K) ≠ 0) {V : Submodule K (ZMod p → K)} (hV : V ≤ evenHalf)
    (hF : ∀ f ∈ V, ShiftClock.fourier ψ f ∈ V) (hQ : ∀ t, ∀ f ∈ V, chirpBy ψ h t f ∈ V) (hne : V ≠ ⊥) :
    V = evenHalf := by
  have hhne := half_ne_zero hh
  obtain ⟨f, hfV, hf0⟩ := (Submodule.ne_bot_iff V).mp hne
  obtain ⟨b, hb⟩ : ∃ b, f b ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hf0 (funext hall)
  -- the even pair state at `b` is in `V`
  have hpair_b : (pair h b : ZMod p → K) ∈ V := by
    have h1 := cut_mem hψ h hQ (h * (b * b)) hfV
    rw [cut_even hh (hV hfV) b] at h1
    have h2 := Submodule.smul_mem V (f b)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hb, one_smul] at h2
  -- the state at the site zero is in `V`
  have hpair_0 : (pair h 0 : ZMod p → K) ∈ V := by
    by_cases hb0 : b = 0
    · rwa [hb0] at hpair_b
    · have h1 := cut_mem hψ h hQ 0 (hF _ hpair_b)
      have h2 : cut h 0 (ShiftClock.fourier ψ (pair h b)) = (2 : K) • (pair h 0 : ZMod p → K) := by
        funext a
        have hp0 : (pair h 0 : ZMod p → K) a = if h * (a * a) = 0 then 1 else 0 := by simp [pair, cut]
        rw [Pi.smul_apply, hp0, smul_eq_mul]
        simp only [cut]
        by_cases ha : h * (a * a) = 0
        · have ha0 : a = 0 := by
            rcases mul_eq_zero.mp ha with h3 | h3
            · exact absurd h3 hhne
            · exact mul_self_eq_zero.mp h3
          subst ha0
          rw [if_pos ha, if_pos ha, fourier_pair_zero hh ψ hb0, mul_one]
        · rw [if_neg ha, if_neg ha, mul_zero]
      rw [h2] at h1
      have h3 := Submodule.smul_mem V (2 : K)⁻¹ h1
      rwa [smul_smul, inv_mul_cancel₀ hK2, one_smul] at h3
  -- Fourier carries it to the constant state
  have hone : (fun _ : ZMod p => (1 : K)) ∈ V := by
    have h1 := hF _ hpair_0
    have h2 : ShiftClock.fourier ψ (pair h 0 : ZMod p → K) = fun _ => 1 := by
      funext j
      simp only [ShiftClock.fourier, pair, cut, mul_zero]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro a _ ha
        have : ¬ h * (a * a) = 0 := by
          intro h3
          rcases mul_eq_zero.mp h3 with h4 | h4
          · exact hhne h4
          · exact ha (mul_self_eq_zero.mp h4)
        simp [this]
      · intro h3
        exact absurd (Finset.mem_univ 0) h3
    rwa [h2] at h1
  apply le_antisymm hV
  intro g hg
  rw [← sum_cuts h g]
  refine Submodule.sum_mem _ fun x _ => ?_
  by_cases hx : ∃ c, h * (c * c) = x
  · obtain ⟨c, rfl⟩ := hx
    rw [cut_even hh hg c]
    exact Submodule.smul_mem _ _ (cut_mem hψ h hQ _ hone)
  · push Not at hx
    have : cut h x g = 0 := by
      funext a
      simp [cut, hx a]
    rw [this]
    exact V.zero_mem

/-! ## Only the identity and the sign commute with the moves -/

/-- [proved-standard] **Only the identity and the sign commute with the moves** (Howe's smallest case): a linear operator that
commutes with Fourier, every half shear and every dilation is `α + β·turn`. -/
theorem commutant_is_sign {ψ : AddChar (ZMod p) K} (hψ : ψ.IsPrimitive) {h : ZMod p} (hh : 2 * h = 1)
    (T : (ZMod p → K) →ₗ[K] (ZMod p → K)) (hF : ∀ f, T (ShiftClock.fourier ψ f) = ShiftClock.fourier ψ (T f))
    (hQ : ∀ t f, T (chirpBy ψ h t f) = chirpBy ψ h t (T f)) (hD : ∀ u f, T (dilate u f) = dilate u (T f)) :
    ∃ α β : K, ∀ f, T f = α • f + β • turn f := by
  classical
  have hp := card_ne_zero hψ
  have hhne := half_ne_zero hh
  set e : ZMod p → ZMod p → K := fun b => Pi.single b 1 with he
  -- `T` commutes with every cut
  have hcut : ∀ x f, T (cut h x f) = cut h x (T f) := by
    intro x f
    have h1 : T ((p : K) • cut h x f) = (p : K) • cut h x (T f) := by
      rw [← sum_chirps_eq_cut hψ, ← sum_chirps_eq_cut hψ, map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_smul, hQ]
    rw [map_smul] at h1
    have h2 := congrArg (fun g => (p : K)⁻¹ • g) h1
    simp only [smul_smul, inv_mul_cancel₀ hp, one_smul] at h2
    exact h2
  -- each basis state is carried into its orbit
  have hsupp : ∀ b a, ¬ (a = b ∨ a = -b) → T (e b) a = 0 := by
    intro b a hab
    have h1 : cut h (h * (b * b)) (e b) = e b := by
      funext x
      simp only [cut, he, Pi.single_apply]
      by_cases hx : x = b
      · subst hx; simp
      · simp [hx]
    have h2 := congrFun (hcut (h * (b * b)) (e b)) a
    rw [h1] at h2
    rw [h2]
    simp only [cut]
    rw [if_neg (fun h3 => hab ((sq_eq_sq_iff hhne a b).mp h3))]
  -- a dilation carries the basis state at `b` to the one at `u·b`
  have hdil : ∀ (u : (ZMod p)ˣ) b, dilate u (e b) = e ((u : ZMod p) * b) := by
    intro u b
    funext a
    simp only [dilate, he, Pi.single_apply]
    have hu : (u : ZMod p) * (↑u⁻¹ : ZMod p) = 1 := Units.mul_inv u
    have hu' : (↑u⁻¹ : ZMod p) * (u : ZMod p) = 1 := Units.inv_mul u
    have : ((↑u⁻¹ : ZMod p) * a = b) ↔ (a = (u : ZMod p) * b) := by
      constructor
      · intro h1; rw [← h1, ← mul_assoc, hu, one_mul]
      · intro h1; rw [h1, ← mul_assoc, hu', one_mul]
    simp only [this]
  have hmove : ∀ (u : (ZMod p)ˣ) b a, T (e ((u : ZMod p) * b)) a = T (e b) ((↑u⁻¹ : ZMod p) * a) := by
    intro u b a
    rw [← hdil, hD]
    rfl
  set α := T (e 1) 1 with hα
  set β := T (e 1) (-1) with hβ
  have h1ne : (1 : ZMod p) ≠ -1 := ne_neg_self hh one_ne_zero
  -- at a nonzero site the two values are `α` and `β`
  have hval : ∀ b : ZMod p, b ≠ 0 → T (e b) b = α ∧ T (e b) (-b) = β := by
    intro b hb
    have hu : IsUnit b := isUnit_iff_ne_zero.mpr hb
    have hb1 : ((hu.unit : (ZMod p)ˣ) : ZMod p) * 1 = b := by rw [IsUnit.unit_spec, mul_one]
    have hinv : (↑(hu.unit)⁻¹ : ZMod p) * b = 1 := by
      have := Units.inv_mul hu.unit
      rwa [IsUnit.unit_spec] at this
    constructor
    · have := hmove hu.unit 1 b
      rw [hb1, hinv] at this
      exact this
    · have := hmove hu.unit 1 (-b)
      rw [hb1, mul_neg, hinv] at this
      exact this
  -- at the site zero the value is `α + β`, read through Fourier
  have hzero : T (e 0) 0 = α + β := by
    have hF0 : ShiftClock.fourier ψ (e 0) = fun _ => 1 := by
      funext j
      simp only [ShiftClock.fourier, he]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro a _ ha; simp [ha]
      · intro h3; exact absurd (Finset.mem_univ 0) h3
    have hT0 : T (e 0) = T (e 0) 0 • e 0 := by
      funext a
      by_cases ha : a = 0
      · subst ha; simp [he]
      · rw [hsupp 0 a (by simpa using ha)]
        simp [he, ha]
    have h1 := congrFun (hF (e 0)) 1
    have hFs : ShiftClock.fourier ψ (T (e 0) 0 • e 0) = T (e 0) 0 • ShiftClock.fourier ψ (e 0) := by
      funext j
      simp only [ShiftClock.fourier, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hF0, hT0, hFs, hF0] at h1
    simp only [Pi.smul_apply, smul_eq_mul, mul_one] at h1
    -- the constant state is the sum of the basis states
    have hconst : (fun _ : ZMod p => (1 : K)) = ∑ b, e b := by
      funext a
      simp [he, Finset.sum_apply, Pi.single_apply]
    rw [hconst, map_sum, Finset.sum_apply] at h1
    rw [Finset.sum_eq_add_of_mem 1 (-1) (Finset.mem_univ _) (Finset.mem_univ _) h1ne] at h1
    · rw [← h1, (hval 1 one_ne_zero).1]
      have := (hval (-1) (neg_ne_zero.mpr one_ne_zero)).2
      rw [neg_neg] at this
      rw [this]
    · intro b _ hb
      apply hsupp
      rintro (h3 | h3)
      · exact hb.1 h3.symm
      · apply hb.2
        rw [h3, neg_neg]
  -- every basis state: `T δ_b = α δ_b + β δ_(−b)`
  have hbasis : ∀ b a, T (e b) a = α * (if a = b then 1 else 0) + β * (if a = -b then 1 else 0) := by
    intro b a
    by_cases hb : b = 0
    · subst hb
      by_cases ha : a = 0
      · subst ha; simp [hzero]
      · rw [hsupp 0 a (by simpa using ha)]; simp [ha]
    · have hbb := ne_neg_self hh hb
      by_cases h1 : a = b
      · subst h1
        rw [(hval a hb).1, if_pos rfl, if_neg hbb]
        ring
      · by_cases h2 : a = -b
        · subst h2
          rw [(hval b hb).2, if_neg (fun h3 => hbb h3.symm), if_pos rfl]
          ring
        · rw [hsupp b a (by tauto), if_neg h1, if_neg h2]
          ring
  refine ⟨α, β, fun f => ?_⟩
  have hT : T f = ∑ b, f b • T (e b) := by
    have hs : ∀ b : ZMod p, (fun j => if b = j then (1 : K) else 0) = e b := by
      intro b
      funext x
      simp [he, Pi.single_apply, eq_comm]
    conv_lhs => rw [pi_eq_sum_univ f]
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, hs]
  funext a
  rw [hT]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hbasis, Pi.add_apply, turn]
  simp only [mul_add, Finset.sum_add_distrib]
  have e1 : ∑ b, f b * (α * (if a = b then (1 : K) else 0)) = α * f a := by
    rw [Finset.sum_eq_single a]
    · simp; ring
    · intro b _ hb; simp [Ne.symm hb]
    · intro h3; exact absurd (Finset.mem_univ a) h3
  have e2 : ∑ b, f b * (β * (if a = -b then (1 : K) else 0)) = β * f (-a) := by
    rw [Finset.sum_eq_single (-a)]
    · simp; ring
    · intro b _ hb
      have : a ≠ -b := fun h3 => hb (by rw [h3, neg_neg])
      simp [this]
    · intro h3; exact absurd (Finset.mem_univ _) h3
  rw [e1, e2]

/-- [proved-standard] **Nothing crosses:** an operator that commutes with the moves and carries the even half into the odd half
is zero on the even half. -/
theorem no_crossing {ψ : AddChar (ZMod p) K} (hψ : ψ.IsPrimitive) {h : ZMod p} (hh : 2 * h = 1) (hK2 : (2 : K) ≠ 0)
    (T : (ZMod p → K) →ₗ[K] (ZMod p → K)) (hF : ∀ f, T (ShiftClock.fourier ψ f) = ShiftClock.fourier ψ (T f))
    (hQ : ∀ t f, T (chirpBy ψ h t f) = chirpBy ψ h t (T f)) (hD : ∀ u f, T (dilate u f) = dilate u (T f))
    (hcross : ∀ f ∈ (evenHalf : Submodule K (ZMod p → K)), T f ∈ (oddHalf : Submodule K (ZMod p → K))) :
    ∀ f ∈ (evenHalf : Submodule K (ZMod p → K)), T f = 0 := by
  obtain ⟨α, β, hT⟩ := commutant_is_sign hψ hh T hF hQ hD
  intro f hf
  have hf' : turn f = f := hf
  have h1 : T f = (α + β) • f := by rw [hT, hf', add_smul]
  have hodd := mem_oddHalf.mp (hcross f hf)
  have heven : ∀ a, T f (-a) = T f a := by
    intro a
    rw [h1]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mem_evenHalf.mp hf a]
  funext a
  have h2 : (2 : K) * T f a = 0 := by
    have := hodd a
    rw [heven a] at this
    linear_combination this
  exact (mul_eq_zero.mp h2).resolve_left hK2

/-! ## The dilations are words in Fourier and the half shears -/

/-- [definition] Fourier as a linear map. -/
def fourierL (ψ : AddChar (ZMod p) K) : (ZMod p → K) →ₗ[K] (ZMod p → K) where
  toFun := ShiftClock.fourier ψ
  map_add' f g := by funext j; simp [ShiftClock.fourier, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by funext j; simp [ShiftClock.fourier, Finset.mul_sum, mul_left_comm]

/-- [definition] The half shear as a linear map. -/
def chirpL (ψ : AddChar (ZMod p) K) (h t : ZMod p) : (ZMod p → K) →ₗ[K] (ZMod p → K) where
  toFun := chirpBy ψ h t
  map_add' f g := by funext a; simp [chirpBy, mul_add]
  map_smul' c f := by funext a; simp [chirpBy, mul_left_comm]

/-- [definition] The dilation as a linear map. -/
def dilateL (u : (ZMod p)ˣ) : (ZMod p → K) →ₗ[K] (ZMod p → K) where
  toFun := dilate u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- [definition] The word `Q_(u⁻¹)·F·Q_u·F·Q_(u⁻¹)·F`, whose table is the dilation's. -/
def dilWord (ψ : AddChar (ZMod p) K) (h : ZMod p) (u : (ZMod p)ˣ) : (ZMod p → K) →ₗ[K] (ZMod p → K) :=
  chirpL ψ h (↑u⁻¹ : ZMod p) ∘ₗ fourierL ψ ∘ₗ chirpL ψ h (u : ZMod p) ∘ₗ fourierL ψ ∘ₗ
    chirpL ψ h (↑u⁻¹ : ZMod p) ∘ₗ fourierL ψ

/-- [proved-standard] **The word's table is the boost's:** where `a·b = 1`, `T_b·S·T_a·S·T_b·S = diag(a, b)`. -/
theorem table_word_boost {R : Type*} [CommRing R] (a b : R) (hab : a * b = 1) :
    (!![1, 0; b, 1] : Matrix (Fin 2) (Fin 2) R) * (!![0, -1; 1, 0] * (!![1, 0; a, 1] * (!![0, -1; 1, 0] *
      (!![1, 0; b, 1] * !![0, -1; 1, 0])))) = !![a, 0; 0, b] := by
  simp only [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;>
    first
    | linear_combination hab
    | linear_combination -hab
    | linear_combination b * hab
    | linear_combination -b * hab

/-- [proved-standard] The word carries the words of the ring by the dilation's table. -/
theorem carries_dilWord (ψ : AddChar (ZMod p) K) {h : ZMod p} (hh : 2 * h = 1) (u : (ZMod p)ˣ) :
    RingGroup.Carries ψ h (dilWord ψ h u) !![(u : ZMod p), 0; 0, (↑u⁻¹ : ZMod p)] := by
  have hc := (RingGroup.carries_chirpBy ψ hh (↑u⁻¹ : ZMod p)).comp ((RingGroup.carries_fourier ψ hh).comp
    ((RingGroup.carries_chirpBy ψ hh (u : ZMod p)).comp ((RingGroup.carries_fourier ψ hh).comp
    ((RingGroup.carries_chirpBy ψ hh (↑u⁻¹ : ZMod p)).comp (RingGroup.carries_fourier ψ hh)))))
  rw [table_word_boost _ _ (Units.mul_inv u)] at hc
  exact hc

/-- [proved-standard] Fourier loses nothing on a prime ring: twice it is turning around times `p`, and `p ≠ 0`. -/
theorem fourier_injective {ψ : AddChar (ZMod p) K} (hψ : ψ.IsPrimitive) :
    Function.Injective (ShiftClock.fourier ψ) := by
  intro f g hfg
  funext a
  have h1 := RingFold.fourier_twice_turns_around hψ f (-a)
  have h2 := RingFold.fourier_twice_turns_around hψ g (-a)
  have e : ∀ k, ∑ l, ψ (k * l) * f l = ∑ l, ψ (k * l) * g l := fun k => congrFun hfg k
  simp_rw [e, neg_neg] at h1
  rw [h1, neg_neg] at h2
  exact mul_left_cancel₀ (card_ne_zero hψ) h2

/-- [proved-standard] A half shear loses nothing: it multiplies each site by a value of the character, never zero. -/
theorem chirpBy_injective (ψ : AddChar (ZMod p) K) (h t : ZMod p) : Function.Injective (chirpBy ψ h t) := by
  intro f g hfg
  funext a
  have e := congrFun hfg a
  simp only [chirpBy] at e
  have hne : ψ (h * t * (a * a)) ≠ 0 := by
    intro h0
    have := (AddChar.map_add_eq_mul ψ (h * t * (a * a)) (-(h * t * (a * a)))).symm
    rw [add_neg_cancel, AddChar.map_zero_eq_one, h0, zero_mul] at this
    exact zero_ne_one this
  exact mul_left_cancel₀ hne e

/-- [proved-standard] **The dilation is a word in Fourier and the half shears:** the word `Q_(u⁻¹)·F·Q_u·F·Q_(u⁻¹)·F` is
the dilation by `u` times a nonzero scalar. -/
theorem dilate_is_word {ψ : AddChar (ZMod p) K} (hψ : ψ.IsPrimitive) {h : ZMod p} (hh : 2 * h = 1) (u : (ZMod p)ˣ) :
    ∃ μ : K, μ ≠ 0 ∧ ∀ f, dilWord ψ h u f = μ • dilate u f := by
  obtain ⟨μ, hμ⟩ := RingGroup.Carries.unique hψ (dilWord ψ h u) (dilateL u) (dilateL u⁻¹) (carries_dilWord ψ hh u)
    (RingGroup.carries_dilate ψ h u)
    (fun f => by
      show dilate u⁻¹ (dilate u f) = f
      rw [RingGroup.dilate_dilate, inv_mul_cancel]; funext a; simp [dilate])
    (fun f => by
      show dilate u (dilate u⁻¹ f) = f
      rw [RingGroup.dilate_dilate, mul_inv_cancel]; funext a; simp [dilate])
  refine ⟨μ, fun hμ0 => ?_, fun f => hμ f⟩
  have hinj : Function.Injective (dilWord ψ h u) := by
    simp only [dilWord, LinearMap.coe_comp, fourierL, chirpL, LinearMap.coe_mk, AddHom.coe_mk]
    exact (chirpBy_injective ψ h _).comp ((fourier_injective hψ).comp ((chirpBy_injective ψ h _).comp
      ((fourier_injective hψ).comp ((chirpBy_injective ψ h _).comp (fourier_injective hψ)))))
  have h1 : dilWord ψ h u (fun _ => 1) = dilWord ψ h u 0 := by
    rw [hμ, hμ0, zero_smul, map_zero]
  have := congrFun (hinj h1) 0
  exact one_ne_zero this

/-- [proved-standard] **Fourier and the half shears keep the odd half whole:** a nonzero space of odd states kept by Fourier
and every half shear is the whole odd half. The dilations are words in those moves (`dilate_is_word`), so the two halves need
the same moves. -/
theorem odd_irreducible_of_fourier {ψ : AddChar (ZMod p) K} (hψ : ψ.IsPrimitive) {h : ZMod p} (hh : 2 * h = 1)
    (hK2 : (2 : K) ≠ 0) {V : Submodule K (ZMod p → K)} (hV : V ≤ oddHalf)
    (hF : ∀ f ∈ V, ShiftClock.fourier ψ f ∈ V) (hQ : ∀ t, ∀ f ∈ V, chirpBy ψ h t f ∈ V) (hne : V ≠ ⊥) :
    V = oddHalf := by
  refine odd_irreducible hψ hh hK2 hV hQ (fun u f hf => ?_) hne
  obtain ⟨μ, hμ0, hμ⟩ := dilate_is_word hψ hh u
  have hw : dilWord ψ h u f ∈ V := by
    simp only [dilWord, LinearMap.coe_comp, fourierL, chirpL, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply]
    exact hQ _ _ (hF _ (hQ _ _ (hF _ (hQ _ _ (hF _ hf)))))
  rw [hμ] at hw
  have := V.smul_mem μ⁻¹ hw
  rwa [inv_smul_smul₀ hμ0] at this

end Holonics.Geometry.RingHalves
