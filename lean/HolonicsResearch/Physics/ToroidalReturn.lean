import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import HolonicsResearch.HNN.ExchangeWitness

/-!
# What survives one return on a flat torus?

The two direct periods of the rectangular cover are U and V.
Use q turns in the first direction and p in the second.
Frequencies are in cycles per unit length. The angular factor is
separate, so no convention for radians is hidden in the diffusivity.
The lemmas concern an ideal metric, a prescribed Fourier multiplier
and a threshold receiver. They do not assume a plasma equilibrium.
-/

set_option autoImplicit false
noncomputable section
namespace Holonics.ToroidalReturn

/-- The integer annihilator of a primitive winding has one generator.
This is a primitive integer pair, even when neither entry is prime. -/
theorem transverse_iff {q p : ℤ} (h : IsCoprime q p) (i j : ℤ) :
    q*i + p*j = 0 ↔ ∃ n : ℤ, i = -p*n ∧ j = q*n := by
  constructor
  · intro e
    obtain ⟨r,s,hrs⟩ := h
    refine ⟨r*j - s*i, ?_, ?_⟩
    · linear_combination r*e - i*hrs
    · linear_combination s*e - j*hrs
  · rintro ⟨n,rfl,rfl⟩
    ring

/-- A return at fraction t of a primitive traversal must be an integral
number of complete traversals. The two axis lengths cancel. -/
theorem return_time {q p : ℤ} (h : IsCoprime q p) {t : ℝ}
    {a b : ℤ} (ha : t*q = a) (hb : t*p = b) : ∃ k : ℤ, t = k := by
  obtain ⟨r,s,hrs⟩ := h
  refine ⟨r*a + s*b, ?_⟩
  have e : (r : ℝ)*q + (s : ℝ)*p = 1 := by exact_mod_cast hrs
  push_cast
  rw [← ha, ← hb]
  linear_combination -t*e

/-- Squared physical length in the cover. -/
def lengthSq (U V q p : ℝ) := (q*U)^2 + (p*V)^2

/-- The reciprocal normal to the lifted orbit. -/
def normalSq (U V q p : ℝ) := (p/U)^2 + (q/V)^2

theorem dual_area {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q p : ℝ) :
    (U*V)^2 * normalSq U V q p = lengthSq U V q p := by
  unfold normalSq lengthSq
  field_simp
  ring

/-- Negative log of the amplitude multiplier for harmonic n over one lap.
Use a = 2π for angular frequency. -/
def loss (a κ n L v A : ℝ) := κ * (a*n)^2 * L^3 / (v*A^2)

/-- What must scale along with the period and the cell to preserve
a transverse contrast? s scales space, r scales time. -/
theorem similarity {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (a κ n L v A : ℝ) :
    loss a (s^2/r*κ) n (s*L) (s/r*v) (s^2*A) = loss a κ n L v A := by
  unfold loss
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_pow]
  field_simp


theorem heat_per_lap {U V L v : ℝ} (hU : 0 < U) (hV : 0 < V)
    (q p a κ n : ℝ) (hL : lengthSq U V q p = L^2) :
    κ * (a*n)^2 * normalSq U V q p * (L/v) = loss a κ n L v (U*V) := by
  have e := (dual_area hU hV q p).trans hL
  have ha : (U*V)^2 ≠ 0 := by positivity
  rw [show normalSq U V q p = L^2/(U*V)^2 from
    (eq_div_iff ha).mpr ((mul_comm _ _).trans e)]
  unfold loss
  ring

/-- A repeated trip keeps the original frequency. It is a different
experiment from replacing the original harmonic by the r-th harmonic. -/
theorem repeats (a κ n L v A r : ℝ) :
    loss a κ (r*n) L v A = r^2 * loss a κ n L v A ∧
    loss a κ n (r*L) v A = r^3 * loss a κ n L v A := by
  unfold loss
  constructor <;> ring

def admitted (a κ n L v A recovery B : ℝ) : Prop :=
  recovery ≤ L/v ∧ loss a κ n L v A ≤ B

/-- For a fixed path and nonnegative log budget B, a slower clock
can help readiness while hurting retention. -/
theorem window {v A : ℝ} (hv : 0 < v) (hA : 0 < A)
    (a κ n L recovery B : ℝ) :
    admitted a κ n L v A recovery B ↔
      recovery*v ≤ L ∧ κ*(a*n)^2*L^3 ≤ B*(v*A^2) :=
  and_congr (le_div_iff₀ hv) (div_le_iff₀ (by positivity))

/-- Eliminate speed. Even arbitrary positive dilation cannot preserve
this harmonic after the earliest allowed return if this inequality fails. -/
theorem speed_exists {A L recovery : ℝ} (hA : 0 < A) (hL : 0 < L)
    (hr : 0 < recovery) (a κ n : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    (∃ v : ℝ, 0 < v ∧ admitted a κ n L v A recovery B) ↔
      κ*(a*n)^2*L^2*recovery ≤ B*A^2 := by
  constructor
  · rintro ⟨v,hv,h⟩
    obtain ⟨lo,hi⟩ := (window hv hA _ _ _ _ _ _).mp h
    apply le_of_mul_le_mul_right _ hL
    calc
      _ = κ*(a*n)^2*L^3*recovery := by ring
      _ ≤ B*(v*A^2)*recovery := mul_le_mul_of_nonneg_right hi hr.le
      _ = B*A^2*(recovery*v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left lo (by positivity)
  · intro h
    refine ⟨L/recovery, by positivity, (window (by positivity) hA _ _ _ _ _ _).mpr ⟨?_,?_⟩⟩
    · exact le_of_eq (by field_simp)
    · apply (le_div_iff₀ hr).mpr
        (show κ*(a*n)^2*L^3*recovery ≤ B*(L*A^2) by
          convert mul_le_mul_of_nonneg_right h hL.le using 1 <;> ring) |>.trans
      exact le_of_eq (by ring)

/-- Primitive directions can be far apart in winding yet close in pitch.
The determinant controls both their intersection and period recovery. -/
def period (x y q p : ℝ) := q*x + p*y

theorem recover_periods (x y q p r s : ℝ) :
    s*period x y q p - p*period x y r s = (q*s-p*r)*x ∧
    q*period x y r s - r*period x y q p = (q*s-p*r)*y := by
  unfold period
  constructor <;> ring

/-- Opposed interventions in a drift with the same diffusive cost.
A and B may include arbitrary target and medium offsets. -/
def price (common affinity : ℝ) (A B : Bool → ℝ) (target drive : Bool) :=
  common + A target + B drive +
    if target = drive then -affinity/2 else affinity/2

theorem exchange (u h : ℝ) (A B : Bool → ℝ) :
    price u h A B false true + price u h A B true false -
    price u h A B false false - price u h A B true true = 2*h := by
  simp [price]
  ring

/-- Reversal changes the sign of the period and cancels in the
unoriented partition. -/
theorem blind (u h : ℝ) :
    Real.exp (-u+h/2) + Real.exp (-u-h/2) =
    Real.exp (-u+(-h)/2) + Real.exp (-u-(-h)/2) := by
  rw [add_comm]
  congr 2 <;> ring

/-- A closed detector can sum over a reversible family of microscopic
realizations while preserving exactly the same forward/backward odds. -/
theorem aggregate {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J)
    (a : I → ℝ) (b : J → ℝ) (h : ℝ)
    (law : ∀ i, a i = Real.exp h * b (e i)) :
    (∑ i, a i) = Real.exp h * ∑ j, b j := by
  simp_rw [law, ← Finset.mul_sum, Equiv.sum_comp e]

/-- A biased Gaussian on a two-dimensional cover, evaluated after
time t. The norm uses inverse diffusivity along each principal axis.
This is the dimensionless action, before the heat-kernel prefactor. -/
def action (a b h t : ℝ) := (a/t + b*t - 2*h)/4

theorem reversal (a b h t : ℝ) :
    Real.exp (-action a b h t) / t =
      Real.exp h * (Real.exp (-action a b (-h) t) / t) := by
  rw [← mul_div_assoc, ← Real.exp_add]
  congr 2
  unfold action
  ring

/-- Fixed winding. Here a = b*s². The forward work h changes the
price of the traversal while leaving its optimal duration unchanged. -/
theorem excess (b h s t : ℝ) (_hs : 0 < s) (ht : 0 < t) :
    action (b*s^2) b h t - action (b*s^2) b h s = b*(t-s)^2/(4*t) := by
  unfold action
  field_simp
  ring

/-- In two dimensions the normalization also prices arrival time. -/
theorem kernel_price_deriv (a b h t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun u => action a b h u + Real.log u)
      ((b*t^2 + 4*t - a)/(4*t^2)) t := by
  have h₁ := (hasDerivAt_const t a).div (hasDerivAt_id' t) ht.ne'
  have h₂ := (hasDerivAt_id' t).const_mul b
  refine ((((h₁.add h₂).sub_const (2*h)).div_const 4).add
    (Real.hasDerivAt_log ht.ne')).congr_deriv ?_
  field_simp
  ring

/-- If the action and density have critical times, the peak density
precedes the minimum of the bare action. -/
theorem earlier {a b t s : ℝ} (hb : 0 < b) (ht : 0 < t) (hs : 0 < s)
    (h : b*t^2 + 4*t = a) (e : b*s^2 = a) : t < s := by
  by_contra! hle
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hle 2) hb.le
  linarith

/-- A local linear shear changes the transverse wave number from y
to y - S*x*t. This is the accumulated squared wavenumber. -/
def shearCost (S x y t : ℝ) :=
  (x^2+y^2)*t - S*x*y*t^2 + S^2*x^2*t^3/3

theorem shear_deriv (S x y t : ℝ) :
    HasDerivAt (shearCost S x y) (x^2 + (y - S*x*t)^2) t := by
  unfold shearCost
  convert (show HasDerivAt
    (fun u => (x^2+y^2)*u - S*x*y*u^2 + S^2*x^2*u^3/3) _ t from by
      exact (((hasDerivAt_id' t).const_mul (x^2+y^2)).sub
        (((hasDerivAt_id' t).pow 2).const_mul (S*x*y))).add
        ((((hasDerivAt_id' t).pow 3).const_mul (S^2*x^2)).div_const 3)) using 1
  ring

theorem shear_floor (S x y t : ℝ) :
    shearCost S x y t = t*(x^2+(y-S*x*t/2)^2) + S^2*x^2*t^3/12 := by
  unfold shearCost
  ring

theorem shear_exchange (S x y t : ℝ) :
    shearCost S x (-y) t + shearCost (-S) x y t -
    shearCost S x y t - shearCost (-S) x (-y) t = 4*S*x*y*t^2 := by
  unfold shearCost
  ring

/-- Undoing the deformation of the wavevector leaves a heat debt. -/
theorem echo (S x t : ℝ) :
    (-S*x*t) - (-S)*x*t = 0 ∧
    shearCost S x 0 t + shearCost (-S) x (-S*x*t) t =
      2*x^2*t + 2*S^2*x^2*t^3/3 := by
  unfold shearCost
  constructor <;> ring

/-- Neighbouring integer directions produce a primitive sum. -/
theorem primitive_sum {q p r s : ℤ} (h : q*s - p*r = 1) :
    IsCoprime (q+r) (p+s) := by
  refine ⟨s,-r,?_⟩
  linear_combination h

/-- Cost of a straight lift in Cartesian coordinates with isotropic
diffusivity one. u,v are the components of the imposed drift. -/
def flight (u v x y t : ℝ) :=
  ((x-u*t)^2 + (y-v*t)^2)/(4*t)

/-- Price of insisting on an intermediate visit. The uniform drive cancels. -/
theorem action_defect (u v x y a b : ℝ) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    flight u v x y t + flight u v a b s - flight u v (x+a) (y+b) (t+s) =
      ((s*x-t*a)^2+(s*y-t*b)^2)/(4*t*s*(t+s)) := by
  unfold flight
  have h : t+s ≠ 0 := by positivity
  field_simp
  ring

/-- Unit-area square torus. g prices an independent transverse
contrast channel, not a second copy of the transport likelihood.
On a primitive leg the lowest normal has squared frequency x²+y². -/
def route (u v g x y t : ℝ) :=
  flight u v x y t + g*t*(x^2+y^2)

/-- Direct minus relayed price. The two legs use times 1 and 1,
and a relay that renews the transverse label at price R. -/
theorem relay_defect (u v g R : ℝ) :
    route u v g 3 2 2 - (route u v g 2 1 1 + route u v g 1 1 1 + R) =
      19*g - 1/8 - R := by
  unfold route flight
  ring

theorem relay_crossover (u v g R : ℝ) :
    route u v g 2 1 1 + route u v g 1 1 1 + R < route u v g 3 2 2 ↔
      (1/8+R)/19 < g := by
  have h := relay_defect u v g R
  constructor <;> intro e <;> linarith

section Cuts
open Finset
variable {X Y : Type*} [Fintype X]
    (east : Equiv.Perm X) (north : Equiv.Perm Y) (a b : X → Y → ℤ)

/-- Oriented increments on the edges of a periodic cell. Divide by
the phase period for a winding charge when the increments are lifts. -/
def curl (x : X) (y : Y) :=
  a x y + b (east x) y - a x (north y) - b x y

/-- The winding on parallel cuts can change only by the enclosed curl. -/
theorem cut_jump (y : Y) :
    ∑ x, curl east north a b x y = (∑ x, a x y) - ∑ x, a x (north y) := by
  have e : (∑ x, b (east x) y) = ∑ x, b x y :=
    Equiv.sum_comp east (fun x => b x y)
  simp only [curl, sum_sub_distrib, sum_add_distrib, e]
  ring

theorem neutral [Fintype Y] :
    ∑ y, ∑ x, curl east north a b x y = 0 := by
  simp_rw [cut_jump]
  rw [sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp north (fun y => ∑ x, a x y)).symm

omit [Fintype X] in
theorem gradient_invisible (f : X → Y → ℤ) (x : X) (y : Y) :
    curl east north (fun i j => a i j + f (east i) j - f i j)
      (fun i j => b i j + f i (north j) - f i j) x y =
      curl east north a b x y := by
  unfold curl
  ring

end Cuts

#print axioms cut_jump
#print axioms neutral
#print axioms gradient_invisible
#print axioms primitive_sum
#print axioms action_defect
#print axioms relay_crossover


#print axioms reversal
#print axioms kernel_price_deriv
#print axioms earlier
#print axioms shear_deriv
#print axioms echo


#print axioms transverse_iff
#print axioms return_time
#print axioms dual_area
#print axioms heat_per_lap
#print axioms similarity
#print axioms speed_exists
#print axioms exchange
#print axioms aggregate
end Holonics.ToroidalReturn
