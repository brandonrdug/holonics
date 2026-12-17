import HolonicsResearch.HNN.OrderedContact
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic

/-!
# Which quantities can cross a change of chart?

A population supplies simultaneous readings on two charts. Their span
is a relation, even if no map from one chart to the other fits the data.
The receiver gets a determinate **class** on exactly the observed domain.
What is identifiable can shrink while that domain grows. In a chain of
receivers only losses that can actually cross the next boundary matter.

The results concern the span of the observations. Future observations
may disprove an extrapolation. No noise or causal assumptions are implicit.
-/

namespace Holonics.ChartRelation

section Fibres
variable {k A B C D : Type*} [CommRing k]
variable [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
variable [Module k A] [Module k B] [Module k C] [Module k D]
variable (R : Submodule k (A × B))

/-- The inputs for which this boundary has a reading. -/
def observed : Submodule k A where
  carrier := {a | ∃ b, (a,b) ∈ R}
  zero_mem' := ⟨0,R.zero_mem⟩
  add_mem' := by
    rintro a b ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u+v,R.add_mem hu hv⟩
  smul_mem' := by
    rintro r a ⟨u,hu⟩
    exact ⟨r • u,R.smul_mem r hu⟩

/-- Variations of the output with an unchanged input. -/
def hidden : Submodule k B where
  carrier := {b | ((0:A), b) ∈ R}
  zero_mem' := R.zero_mem
  add_mem' := by
    intro b c hb hc
    exact (show ((0:A),b+c) ∈ R by
      simpa using R.add_mem (show ((0:A),b) ∈ R from hb) (show ((0:A),c) ∈ R from hc))
  smul_mem' := by
    intro r b hb
    exact (show ((0:A),r • b) ∈ R by
      simpa using R.smul_mem r (show ((0:A),b) ∈ R from hb))

theorem fibre {a : A} {b c : B} (hb : (a,b) ∈ R) :
    (a,c) ∈ R ↔ c-b ∈ hidden R := by
  change _ ↔ ((0:A), c-b) ∈ R
  constructor
  · intro hc
    simpa using R.sub_mem hc hb
  · intro h
    simpa using R.add_mem h hb

theorem same_read {a : A} {b c : B} (hb : (a,b) ∈ R) (hc : (a,c) ∈ R) :
    (hidden R).mkQ b = (hidden R).mkQ c := by
  exact (Submodule.Quotient.eq (hidden R)).mpr ((fibre R hc).mp hb)

/-- A representative is selected only to give a definition. The next
theorem identifies the result with every compatible reading. -/
noncomputable def pick (a : observed R) : B := Classical.choose a.property

theorem picked (a : observed R) : (a.val,pick R a) ∈ R := Classical.choose_spec a.property

noncomputable def transfer : observed R →ₗ[k] B ⧸ hidden R where
  toFun a := (hidden R).mkQ (pick R a)
  map_add' a b := by
    rw [← map_add]
    exact same_read R (picked R (a+b)) (R.add_mem (picked R a) (picked R b))
  map_smul' r a := by
    simp only [RingHom.id_apply, ← map_smul]
    exact same_read R (picked R (r • a)) (R.smul_mem r (picked R a))

theorem transfer_eq {a : observed R} {b : B} (h : (a.val,b) ∈ R) :
    transfer R a = (hidden R).mkQ b := same_read R (picked R a) h

/-- The loss looking the other way is precisely the kernel of the map. -/
theorem transfer_zero (a : observed R) :
    transfer R a = 0 ↔ (a.val,(0:B)) ∈ R := by
  constructor
  · intro h
    have hp : pick R a ∈ hidden R := (Submodule.Quotient.mk_eq_zero (hidden R)).mp h
    exact (fibre R (picked R a)).mpr (by simpa using (hidden R).neg_mem hp)
  · intro h
    rw [transfer_eq R h, map_zero]

/-- On discarding the losses at each side the correspondence is invertible. -/
noncomputable def exchange :
    (observed R ⧸ LinearMap.ker (transfer R)) ≃ₗ[k] LinearMap.range (transfer R) :=
  (transfer R).quotKerEquivRange

def preserved (f : B →ₗ[k] D) : Prop :=
  ∀ ⦃a : A⦄ ⦃b c : B⦄, (a,b) ∈ R → (a,c) ∈ R → f b = f c

theorem annihilator (f : B →ₗ[k] D) :
    preserved R f ↔ hidden R ≤ LinearMap.ker f := by
  constructor
  · intro h b hb
    change f b = 0
    rw [h (show ((0:A),b) ∈ R from hb) (show ((0:A), (0:B)) ∈ R from R.zero_mem), map_zero]
  · intro h a b c hb hc
    have e : f (b-c) = 0 := h ((fibre R hc).mp hb)
    rwa [map_sub, sub_eq_zero] at e

/-- More pairs can refute identifiability without removing a single old input. -/
theorem growth {S : Submodule k (A × B)} (h : R ≤ S) :
    observed R ≤ observed S ∧ hidden R ≤ hidden S ∧
    ∀ f : B →ₗ[k] D, preserved S f → preserved R f := by
  refine ⟨?_, fun _ hb => h hb, ?_⟩
  · rintro a ⟨b,hb⟩
    exact ⟨b,h hb⟩
  · intro f hf a b c hb hc
    exact hf (h hb) (h hc)

def across (S : Submodule k (B × C)) : Submodule k (A × C) where
  carrier := {p | ∃ b, (p.1,b) ∈ R ∧ (b,p.2) ∈ S}
  zero_mem' := ⟨0,R.zero_mem,S.zero_mem⟩
  add_mem' := by
    rintro p q ⟨u,hu,hu'⟩ ⟨v,hv,hv'⟩
    exact ⟨u+v,R.add_mem hu hv,S.add_mem hu' hv'⟩
  smul_mem' := by
    rintro r p ⟨u,hu,hu'⟩
    exact ⟨r • u,R.smul_mem r hu,S.smul_mem r hu'⟩

theorem hidden_across (S : Submodule k (B × C)) (c : C) :
    c ∈ hidden (across R S) ↔ ∃ b ∈ hidden R, (b,c) ∈ S := Iff.rfl

theorem across_iff (S : Submodule k (B × C)) (f : C →ₗ[k] D) :
    preserved (across R S) f ↔ ∀ b ∈ hidden R, ∀ c, (b,c) ∈ S → f c = 0 := by
  rw [annihilator]
  constructor
  · intro h b hb c hc
    exact h ((hidden_across R S c).mpr ⟨b,hb,hc⟩)
  · rintro h c ⟨b,hb,hc⟩
    exact h b hb c hc

theorem across_assoc (S : Submodule k (B × C)) (T : Submodule k (C × D)) :
    across (across R S) T = across R (across S T) := by
  ext p
  constructor
  · rintro ⟨c,⟨b,hb,hc⟩,hd⟩
    exact ⟨b,hb,c,hc,hd⟩
  · rintro ⟨b,hb,c,hc,hd⟩
    exact ⟨c,⟨b,hb,hc⟩,hd⟩

end Fibres


section Exterior
variable {k A B D : Type*} [CommRing k] [AddCommGroup A] [AddCommGroup B]
variable [AddCommGroup D] [Module k A] [Module k B] [Module k D]
variable (R : Submodule k (A × B)) (β : B →ₗ[k] B →ₗ[k] D)

/-- Can a two-place measurement be read if only the first chart is available? -/
def contact : Prop :=
  ∀ ⦃a u : A⦄ ⦃b c v w : B⦄, (a,b) ∈ R → (a,c) ∈ R →
    (u,v) ∈ R → (u,w) ∈ R → β b v = β c w

/-- Only occupied directions need be tested. For an alternating form
the two conditions are equivalent by reversal of the path. -/
theorem contact_iff :
    contact R β ↔ ∀ h ∈ hidden R, ∀ a b, (a,b) ∈ R → β h b = 0 ∧ β b h = 0 := by
  constructor
  · intro H h hh a b hb
    have h₁ : ((0:A),h) ∈ R := hh
    have h₀ : ((0:A),(0:B)) ∈ R := R.zero_mem
    exact ⟨by simpa using H h₁ h₀ hb hb, by simpa using H hb hb h₁ h₀⟩
  · intro H a u b c v w hb hc hv hw
    have e := (H (b-c) ((fibre R hc).mp hb) u v hv).1
    have f := (H (v-w) ((fibre R hw).mp hv) a c hc).2
    simp only [map_sub, LinearMap.sub_apply, sub_eq_zero] at e f
    exact e.trans f

/-- The contribution of every ordered pair of observations. -/
def area : List B → D
  | [] => 0
  | b::bs => β b bs.sum + area bs

def indistinguishable (b c : B) : Prop := ∃ a, (a,b) ∈ R ∧ (a,c) ∈ R

theorem area_iff : contact R β ↔
    ∀ xs ys, List.Forall₂ (indistinguishable R) xs ys → area β xs = area β ys := by
  constructor
  · intro H
    have same : ∀ xs ys, List.Forall₂ (indistinguishable R) xs ys →
        indistinguishable R xs.sum ys.sum := by
      intro xs ys h
      induction h with
      | nil => exact ⟨0,R.zero_mem,R.zero_mem⟩
      | cons h _ ih =>
        rcases h with ⟨a,hb,hc⟩
        rcases ih with ⟨u,hv,hw⟩
        exact ⟨a+u,R.add_mem hb hv,R.add_mem hc hw⟩
    intro xs ys h
    induction h with
    | nil => rfl
    | cons h h' ih =>
      rcases h with ⟨a,hb,hc⟩
      rcases same _ _ h' with ⟨u,hv,hw⟩
      rw [area, area, H hb hc hv hw, ih]
  · intro H a u b c v w hb hc hv hw
    have e : List.Forall₂ (indistinguishable R) [b,v] [c,w] :=
      .cons ⟨a,hb,hc⟩ (.cons ⟨u,hv,hw⟩ .nil)
    simpa [area] using H _ _ e

end Exterior

open OrderedContact in
/-- Merging two channels preserves every sample of this sensor and
the entire original sum, yet the original oriented area changes sign. -/
theorem silent_reversal :
    let u : Bool → ℤ := fun i => if i then 1 else 0
    let v : Bool → ℤ := fun i => if i then 0 else 1
    u false + u true = v false + v true ∧
    (read [u,v]).mass = (read [v,u]).mass ∧
    (read [u,v]).area false true = -1 ∧ (read [v,u]).area false true = 1 := by
  refine ⟨rfl,?_,rfl,rfl⟩
  funext i
  cases i <;> rfl

section Orthogonal
variable {A ι : Type*} [AddCommGroup A] [Module ℚ A] [Fintype ι]
variable (R : Submodule ℚ (A × (ι → ℚ)))

def dot (x y : ι → ℚ) : ℚ := ∑ i, x i * y i

def normal (x : ι → ℚ) : Prop := ∀ h ∈ hidden R, dot x h = 0

theorem energy (x y : ι → ℚ) :
    dot y y = dot x x + dot (y-x) (y-x) + 2 * dot x (y-x) := by
  simp only [dot, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A normal representative charges the smallest squared amplitude.
The choice of this quadratic form is an extra convention, not data. -/
theorem least {a : A} {x y : ι → ℚ} (hx : (a,x) ∈ R) (hy : (a,y) ∈ R)
    (h : normal R x) : dot x x ≤ dot y y := by
  rw [energy x y,h _ ((fibre R hx).mp hy), mul_zero,add_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

/-- The fibre's intersection with its normal subspace is unique. -/
theorem unique {a : A} {x y : ι → ℚ} (hx : (a,x) ∈ R) (hy : (a,y) ∈ R)
    (h : normal R x) (g : normal R y) : x = y := by
  have h₁ := le_antisymm (least R hx hy h) (least R hy hx g)
  have h₂ := energy x y
  rw [h _ ((fibre R hx).mp hy), mul_zero,add_zero,← h₁] at h₂
  have z : dot (y-x) (y-x) = 0 := by linarith
  funext i
  have r := (Finset.sum_eq_zero_iff_of_nonneg
    (s := Finset.univ) (f := fun j => (y-x) j * (y-x) j)
    (fun _ _ => mul_self_nonneg _)).mp z i (Finset.mem_univ i)
  exact (sub_eq_zero.mp (mul_self_eq_zero.mp r)).symm

/-- One projection step in the exact normal section. -/
theorem step (x u : ι → ℚ) (hu : dot u u ≠ 0) :
    dot (x - (dot x u / dot u u) • u) u = 0 := by
  unfold dot
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, mul_assoc,
             Finset.sum_sub_distrib, ← Finset.mul_sum]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ hu).symm

end Orthogonal

section Cycle

/-- A public, adjacent sensor on a repeated sequence of channels. -/
def sensor (w : ℤ) (x : ℕ → ℤ) (i : ℕ) : ℤ := w*x i + x (i+1)

/-- Fold the released values of a channel cycle, carrying at radix -w.
The recurrence uses only the current folded value and the next sample. -/
def fold (w : ℤ) (y : ℕ → ℤ) (i : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => y (i+n) - w * fold w y i n

theorem release (w : ℤ) (x : ℕ → ℤ) (i n : ℕ) :
    fold w (sensor w x) i n = x (i+n) - (-w)^n * x i := by
  induction n with
  | zero => simp [fold]
  | succ n ih =>
    rw [fold, ih, ← Nat.add_assoc, pow_succ]
    unfold sensor
    ring

/-- Closing the cycle exposes the winding that a local release cannot see. -/
theorem winding {n : ℕ} (w : ℤ) (x : ℕ → ℤ)
    (hx : Function.Periodic x n) (i : ℕ) :
    fold w (sensor w x) i n = (1-(-w)^n)*x i := by
  rw [release, hx i]
  ring

/-- Unroll from an initial value, without assuming the cycle closes. -/
def unroll (w a : ℤ) (y : ℕ → ℤ) : ℕ → ℤ
  | 0 => a
  | n+1 => y n - w * unroll w a y n

/-- A single residue test is necessary and sufficient for an integral
periodic lift. When the divisor is zero it requires a vanishing fold. -/
theorem compatible {n : ℕ} (w : ℤ) (y : ℕ → ℤ) (hy : Function.Periodic y n) :
    (∃ x, Function.Periodic x n ∧ sensor w x = y) ↔ (1-(-w)^n) ∣ fold w y 0 n := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x 0,winding w x hx 0⟩
  · rintro ⟨a,ha⟩
    have he : sensor w (unroll w a y) = y := by
      funext i
      simp [sensor,unroll]
    refine ⟨unroll w a y,?_,he⟩
    intro i
    induction i with
    | zero =>
      have h := release w (unroll w a y) 0 n
      rw [he, ha, unroll] at h
      rw [unroll]
      linear_combination -h
    | succ i ih =>
      rw [Nat.succ_add, unroll, hy i, ih, unroll]

theorem propagation (w : ℤ) (x y : ℕ → ℤ) (h : sensor w x = sensor w y) (i j : ℕ) :
    x (i+j) - y (i+j) = (-w)^j * (x i - y i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have step := congrFun h (i+j)
    unfold sensor at step
    rw [pow_succ', mul_assoc, ← ih, ← Nat.add_assoc]
    linear_combination step

theorem cycle_unique {n : ℕ} (w : ℤ) (x y : ℕ → ℤ)
    (hx : Function.Periodic x n) (hy : Function.Periodic y n)
    (h : sensor w x = sensor w y) (cut : (-w)^n ≠ 1) : x = y := by
  funext i
  have e := propagation w x y h i n
  rw [hx i, hy i] at e
  have z : ((-w)^n - 1) * (x i - y i) = 0 := by linear_combination -e
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr cut))

theorem unequal_weights {n : ℕ} (hn : n ≠ 0) (x y : ℕ → ℤ)
    (hx : Function.Periodic x n) (hy : Function.Periodic y n)
    (h : sensor 2 x = sensor 2 y) : x = y := by
  apply cycle_unique 2 x y hx hy h
  have e : Even ((-2:ℤ)^n) := Even.pow_of_ne_zero (by exact ⟨-1, by norm_num⟩) hn
  rintro h'
  rw [h'] at e
  exact (by norm_num : ¬ Even (1:ℤ)) e

theorem odd_unique {n : ℕ} (hn : Odd n) (x y : ℕ → ℤ)
    (hx : Function.Periodic x n) (hy : Function.Periodic y n)
    (h : sensor 1 x = sensor 1 y) : x = y := by
  apply cycle_unique 1 x y hx hy h
  rw [hn.neg_one_pow]
  norm_num

/-- Exactly the alternating mode is lost on an even cycle. -/
theorem even_kernel {n : ℕ} (hn : Even n) (x : ℕ → ℤ) :
    Function.Periodic x n ∧ sensor 1 x = 0 ↔ ∃ a : ℤ, ∀ i, x i = (-1)^i*a := by
  constructor
  · rintro ⟨_,h⟩
    refine ⟨x 0,fun i => ?_⟩
    have e : sensor 1 x = sensor 1 0 := by simpa [sensor, funext_iff] using h
    simpa using propagation 1 x 0 e 0 i
  · rintro ⟨a,ha⟩
    constructor
    · intro i
      rw [ha, ha, pow_add, hn.neg_one_pow, mul_one]
    · funext i
      simp only [sensor, ha, pow_succ, Pi.zero_apply]
      ring

end Cycle

#print axioms transfer_eq
#print axioms annihilator
#print axioms across_iff
#print axioms area_iff
#print axioms unique
#print axioms step
#print axioms compatible
#print axioms even_kernel
#print axioms unequal_weights
end Holonics.ChartRelation
