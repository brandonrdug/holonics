import Holonics.Physics.FluidReceiverClosure

/-!
# Finite conductive-fluid reflection

This is a finite Galerkin algebraic composition.  It uses the actual projected
advective interaction and diagonal Stokes owner to construct the normalized finite
Galerkin MHD vector field. Continuum existence and lightning calibration retain their
separate source obligations.
-/

noncomputable section

open Holonics
open Holonics.Fluid.NavierStokesFiniteFourierHeat
open Holonics.Fluid.NavierStokesFiniteGalerkin
open Holonics.Fluid.NavierStokesTorusFourier
open Holonics.Fluid.NavierStokesFourierTriads
open Holonics.Fluid.NavierStokesMildFourierNonlinearity
open Holonics.Physics.FluidReceiverClosure

namespace Holonics.Physics.ConductiveFluidReflection

variable {carrier : Finset Holonics.Fluid.NavierStokesTorusFourier.SpatialFrequency}
  (aperture : Finset Holonics.Fluid.NavierStokesTorusFourier.SpatialFrequency)

abbrev State (carrier : Finset Holonics.Fluid.NavierStokesTorusFourier.SpatialFrequency) :=
  FiniteGalerkinState carrier

def B (carrier aperture : Finset Holonics.Fluid.NavierStokesTorusFourier.SpatialFrequency)
    (u v : State carrier) : State carrier :=
  finiteGalerkinProjectedInteraction carrier aperture u v

def S (carrier : Finset Holonics.Fluid.NavierStokesTorusFourier.SpatialFrequency)
    (nu : ℝ) (u : State carrier) : State carrier :=
  finiteGalerkinStokesPart nu u

theorem diffusion_plus (nu eta : ℝ) (u b : State carrier) :
    S carrier ((nu+eta)/2) (u+b) + S carrier ((nu-eta)/2) (u-b) =
      S carrier nu u + S carrier eta b := by
  funext output component
  simp [S, finiteGalerkinStokesPart, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem diffusion_minus (nu eta : ℝ) (u b : State carrier) :
    S carrier ((nu+eta)/2) (u-b) + S carrier ((nu-eta)/2) (u+b) =
      S carrier nu u - S carrier eta b := by
  funext output component
  simp [S, finiteGalerkinStokesPart, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

def Fu (carrier aperture : Finset Holonics.Fluid.NavierStokesTorusFourier.SpatialFrequency)
    (nu : ℝ) (u b : State carrier) : State carrier :=
  S carrier nu u - B carrier aperture u u + B carrier aperture b b

def Fb (carrier aperture : Finset Holonics.Fluid.NavierStokesTorusFourier.SpatialFrequency)
    (eta : ℝ) (u b : State carrier) : State carrier :=
  S carrier eta b - B carrier aperture u b + B carrier aperture b u

def zPlus (carrier : Finset Holonics.Fluid.NavierStokesTorusFourier.SpatialFrequency)
    (u b : State carrier) : State carrier := u + b
def zMinus (carrier : Finset Holonics.Fluid.NavierStokesTorusFourier.SpatialFrequency)
    (u b : State carrier) : State carrier := u - b

theorem elsasser_identity_plus (nu eta : ℝ) (u b : State carrier) :
    Fu carrier aperture nu u b + Fb carrier aperture eta u b =
      S carrier ((nu + eta) / 2) (zPlus carrier u b) +
        S carrier ((nu - eta) / 2) (zMinus carrier u b) -
          B carrier aperture (zMinus carrier u b) (zPlus carrier u b) := by
  simp only [Fu, Fb, zPlus, zMinus]
  rw [diffusion_plus]
  simp only [B, finiteGalerkinProjectedInteraction_sub_left, finiteGalerkinProjectedInteraction_add_right]
  abel

theorem elsasser_identity_minus (nu eta : ℝ) (u b : State carrier) :
    Fu carrier aperture nu u b - Fb carrier aperture eta u b =
      S carrier ((nu + eta) / 2) (zMinus carrier u b) +
        S carrier ((nu - eta) / 2) (zPlus carrier u b) -
          B carrier aperture (zPlus carrier u b) (zMinus carrier u b) := by
  simp only [Fu, Fb, zPlus, zMinus]
  rw [diffusion_minus]
  simp only [B, finiteGalerkinProjectedInteraction_add_left, finiteGalerkinProjectedInteraction_sub_right]
  abel

def complexImaginaryEvolution
    (carrier aperture : Finset Holonics.Fluid.NavierStokesTorusFourier.SpatialFrequency)
    (nu : ℝ) (u b : State carrier) : State carrier :=
  S carrier nu b - B carrier aperture u b - B carrier aperture b u

theorem complexImaginaryEvolution_differs_from_mhd (nu : ℝ) (u b : State carrier) :
    complexImaginaryEvolution carrier aperture nu u b - Fb carrier aperture nu u b =
      -2 • B carrier aperture b u := by
  simp only [complexImaginaryEvolution, Fb, sub_eq_add_neg]
  module

theorem complexRealProjection_retains_Bbb (nu : ℝ) (u b : State carrier) :
    (S carrier nu u - B carrier aperture u u + B carrier aperture b b) -
      (S carrier nu u - B carrier aperture u u) = B carrier aperture b b := by module


/-! ## The complex fluid at a changing receiver

[agent-inferred] The complex and MHD laws share the real equation but not the
imaginary stretching sign.  The receiver must therefore consume the actual
complex pair before eliminating either hidden field.  The source ports below
retain forcing, boundary lifting and any unprojected pressure/connection
remainder.  Their identification with a bounded-domain PDE is a separate
attachment; the finite torus Leray operator is not such an attachment.
-/

/-- Complete real hidden-field return, with the complex `+B(b,b)` sign. -/
def complexRealHiddenFeedback (nu : ℝ) (u b r s : State carrier) : State carrier :=
  S carrier nu r - B carrier aperture r u - B carrier aperture u r -
    B carrier aperture r r + B carrier aperture s b +
      B carrier aperture b s + B carrier aperture s s

/-- Complete imaginary return. Both ordered stretching terms have minus signs. -/
def complexImaginaryHiddenFeedback (nu : ℝ) (u b r s : State carrier) : State carrier :=
  S carrier nu s - B carrier aperture r b - B carrier aperture u s -
    B carrier aperture r s - B carrier aperture s u -
      B carrier aperture b r - B carrier aperture s r

/-- Magnetic induction keeps the positive stretching returns, including the
quadratic hidden interaction. `eta` is resistivity, independent of viscosity. -/
def magneticHiddenFeedback (eta : ℝ) (u b r s : State carrier) : State carrier :=
  S carrier eta s - B carrier aperture r b - B carrier aperture u s -
    B carrier aperture r s + B carrier aperture s u +
      B carrier aperture b r + B carrier aperture s r

theorem complexReal_hidden_feedback (nu : ℝ) (u b r s : State carrier) :
    Fu carrier aperture nu (u + r) (b + s) - Fu carrier aperture nu u b =
      complexRealHiddenFeedback aperture nu u b r s := by
  funext output
  simp only [Fu, S, finiteGalerkinStokesPart, complexRealHiddenFeedback, B,
    finiteGalerkinProjectedInteraction_add_left,
    finiteGalerkinProjectedInteraction_add_right, Pi.add_apply, Pi.sub_apply]
  module

theorem complexImaginary_hidden_feedback (nu : ℝ) (u b r s : State carrier) :
    complexImaginaryEvolution carrier aperture nu (u + r) (b + s) -
        complexImaginaryEvolution carrier aperture nu u b =
      complexImaginaryHiddenFeedback aperture nu u b r s := by
  funext output
  simp only [complexImaginaryEvolution, S, finiteGalerkinStokesPart,
    complexImaginaryHiddenFeedback, B, finiteGalerkinProjectedInteraction_add_left,
    finiteGalerkinProjectedInteraction_add_right, Pi.add_apply, Pi.sub_apply]
  module

/-- The actual finite Galerkin induction field, rather than the imaginary
complex-fluid equation, supplies the magnetic receiver's complete return. -/
theorem magnetic_hidden_feedback (eta : ℝ) (u b r s : State carrier) :
    Fb carrier aperture eta (u + r) (b + s) - Fb carrier aperture eta u b =
      magneticHiddenFeedback aperture eta u b r s := by
  funext output
  simp only [Fb, S, finiteGalerkinStokesPart, magneticHiddenFeedback, B,
    finiteGalerkinProjectedInteraction_add_left,
    finiteGalerkinProjectedInteraction_add_right, Pi.add_apply, Pi.sub_apply]
  module

/-- At equal Stokes coefficients, using a complex phase return for a magnetic
field loses all three ordered stretching terms. Distinct viscosity/resistivity
add the separate Stokes difference; this theorem isolates the sign change. -/
theorem magnetic_hidden_feedback_differs_from_complex
    (eta : ℝ) (u b r s : State carrier) :
    magneticHiddenFeedback aperture eta u b r s -
      complexImaginaryHiddenFeedback aperture eta u b r s =
        2 • (B carrier aperture s u + B carrier aperture b r + B carrier aperture s r) := by
  simp only [magneticHiddenFeedback, complexImaginaryHiddenFeedback]
  module

/-- Finite nonlinear service, derived from the actual Galerkin interaction cost.
The quadratic remainder remains; this is not a linearization. -/
theorem norm_B_mixed_difference_le (u b r s : State carrier) :
    ‖B carrier aperture (u + r) (b + s) - B carrier aperture u b‖ ≤
      finiteGalerkinInteractionCost carrier aperture *
        (‖r‖ * ‖b‖ + ‖u‖ * ‖s‖ + ‖r‖ * ‖s‖) := by
  have hexpand : B carrier aperture (u + r) (b + s) - B carrier aperture u b =
      B carrier aperture r b + B carrier aperture u s + B carrier aperture r s := by
    simp only [B, finiteGalerkinProjectedInteraction_add_left,
      finiteGalerkinProjectedInteraction_add_right]
    abel
  rw [hexpand]
  -- [agent-inferred] The existing three-term triangle law fixes operand order;
  -- each interaction bound is combined as a real inequality, without norm metavariables.
  calc
    _ ≤ (‖B carrier aperture r b‖ + ‖B carrier aperture u s‖) +
        ‖B carrier aperture r s‖ := norm_add₃_le
    _ ≤ (finiteGalerkinInteractionCost carrier aperture * ‖r‖ * ‖b‖ +
        finiteGalerkinInteractionCost carrier aperture * ‖u‖ * ‖s‖) +
        finiteGalerkinInteractionCost carrier aperture * ‖r‖ * ‖s‖ := by
      exact add_le_add
        (add_le_add (norm_finiteGalerkinProjectedInteraction_le carrier aperture r b)
          (norm_finiteGalerkinProjectedInteraction_le carrier aperture u s))
        (norm_finiteGalerkinProjectedInteraction_le carrier aperture r s)
    _ = _ := by ring

/-- This finite induction service retains both ordered interactions and the
Stokes return. Its aperture cost is not a continuum-uniform kinetic closure. -/
theorem norm_magnetic_hidden_feedback_le (eta : ℝ) (u b r s : State carrier) :
    ‖magneticHiddenFeedback aperture eta u b r s‖ ≤
      ‖S carrier eta s‖ + finiteGalerkinInteractionCost carrier aperture *
        (2 * (‖r‖ * ‖b‖ + ‖u‖ * ‖s‖) + 2 * ‖r‖ * ‖s‖) := by
  have hs : S carrier eta (b + s) = S carrier eta b + S carrier eta s := by
    funext output
    simp only [S, finiteGalerkinStokesPart, Pi.add_apply, smul_add]
  have hreturn : magneticHiddenFeedback aperture eta u b r s = S carrier eta s -
      (B carrier aperture (u + r) (b + s) - B carrier aperture u b) +
      (B carrier aperture (b + s) (u + r) - B carrier aperture b u) := by
    rw [← magnetic_hidden_feedback]
    simp only [Fb, hs]
    abel
  rw [hreturn]
  have htriangle : ‖S carrier eta s -
      (B carrier aperture (u + r) (b + s) - B carrier aperture u b) +
      (B carrier aperture (b + s) (u + r) - B carrier aperture b u)‖ ≤
      ‖S carrier eta s‖ +
        ‖B carrier aperture (u + r) (b + s) - B carrier aperture u b‖ +
        ‖B carrier aperture (b + s) (u + r) - B carrier aperture b u‖ := by
    simpa only [sub_eq_add_neg, norm_neg] using
      (norm_add₃_le : ‖S carrier eta s +
        -(B carrier aperture (u + r) (b + s) - B carrier aperture u b) +
        (B carrier aperture (b + s) (u + r) - B carrier aperture b u)‖ ≤
        ‖S carrier eta s‖ +
          ‖-(B carrier aperture (u + r) (b + s) - B carrier aperture u b)‖ +
          ‖B carrier aperture (b + s) (u + r) - B carrier aperture b u‖)
  calc
    _ ≤ (‖S carrier eta s‖ +
        ‖B carrier aperture (u + r) (b + s) - B carrier aperture u b‖) +
        ‖B carrier aperture (b + s) (u + r) - B carrier aperture b u‖ := htriangle
    _ ≤ (‖S carrier eta s‖ + finiteGalerkinInteractionCost carrier aperture *
        (‖r‖ * ‖b‖ + ‖u‖ * ‖s‖ + ‖r‖ * ‖s‖)) +
        finiteGalerkinInteractionCost carrier aperture *
        (‖s‖ * ‖u‖ + ‖b‖ * ‖r‖ + ‖s‖ * ‖r‖) :=
      add_le_add (add_le_add (le_refl ‖S carrier eta s‖)
        (norm_B_mixed_difference_le aperture u b r s))
        (norm_B_mixed_difference_le aperture b u s r)
    _ = _ := by ring

/-- Joint complex hidden feedback has a finite quantitative bound. Its constant
belongs to this carrier and aperture, and need not survive their continuum limit. -/
theorem norm_complex_hidden_feedback_le (nu : ℝ) (u b r s : State carrier) :
    ‖complexRealHiddenFeedback aperture nu u b r s‖ +
      ‖complexImaginaryHiddenFeedback aperture nu u b r s‖ ≤
    ‖S carrier nu r‖ + ‖S carrier nu s‖ +
      finiteGalerkinInteractionCost carrier aperture *
        (2 * (‖u‖ + ‖b‖) + (‖r‖ + ‖s‖)) * (‖r‖ + ‖s‖) := by
  have hs (v w : State carrier) : S carrier nu (v + w) =
      S carrier nu v + S carrier nu w := by
    funext output
    simp only [S, finiteGalerkinStokesPart, Pi.add_apply, smul_add]
  have hu : (u + r) - u = r := by abel
  have hb : (b + s) - b = s := by abel
  have hreal : complexRealHiddenFeedback aperture nu u b r s = S carrier nu r -
      (B carrier aperture (u + r) (u + r) - B carrier aperture u u) +
      (B carrier aperture (b + s) (b + s) - B carrier aperture b b) := by
    rw [← complexReal_hidden_feedback]
    simp only [Fu, hs]
    abel
  have himag : complexImaginaryHiddenFeedback aperture nu u b r s = S carrier nu s -
      (B carrier aperture (u + r) (b + s) - B carrier aperture u b) -
      (B carrier aperture (b + s) (u + r) - B carrier aperture b u) := by
    rw [← complexImaginary_hidden_feedback]
    simp only [complexImaginaryEvolution, hs]
    abel
  -- [agent-inferred] State the two scalar services before composing them, so
  -- elaboration need not infer the large finite-state norm through a nested transitivity chain.
  have hru : ‖B carrier aperture (u + r) (u + r) - B carrier aperture u u‖ ≤
      finiteGalerkinInteractionCost carrier aperture * (2 * ‖u‖ + ‖r‖) * ‖r‖ := by
    simpa only [B, hu] using
      norm_finiteGalerkinProjectedInteraction_self_sub_self_le carrier aperture (u + r) u
  have hrs : ‖B carrier aperture (b + s) (b + s) - B carrier aperture b b‖ ≤
      finiteGalerkinInteractionCost carrier aperture * (2 * ‖b‖ + ‖s‖) * ‖s‖ := by
    simpa only [B, hb] using
      norm_finiteGalerkinProjectedInteraction_self_sub_self_le carrier aperture (b + s) b
  have hrealBound : ‖complexRealHiddenFeedback aperture nu u b r s‖ ≤
      ‖S carrier nu r‖ +
        finiteGalerkinInteractionCost carrier aperture * (2 * ‖u‖ + ‖r‖) * ‖r‖ +
        finiteGalerkinInteractionCost carrier aperture * (2 * ‖b‖ + ‖s‖) * ‖s‖ := by
    rw [hreal]
    have htriangle : ‖S carrier nu r -
        (B carrier aperture (u + r) (u + r) - B carrier aperture u u) +
        (B carrier aperture (b + s) (b + s) - B carrier aperture b b)‖ ≤
        ‖S carrier nu r‖ +
          ‖B carrier aperture (u + r) (u + r) - B carrier aperture u u‖ +
          ‖B carrier aperture (b + s) (b + s) - B carrier aperture b b‖ := by
      simpa only [sub_eq_add_neg, norm_neg] using
        (norm_add₃_le : ‖S carrier nu r +
          -(B carrier aperture (u + r) (u + r) - B carrier aperture u u) +
          (B carrier aperture (b + s) (b + s) - B carrier aperture b b)‖ ≤
          ‖S carrier nu r‖ +
            ‖-(B carrier aperture (u + r) (u + r) - B carrier aperture u u)‖ +
            ‖B carrier aperture (b + s) (b + s) - B carrier aperture b b‖)
    exact htriangle.trans (add_le_add (add_le_add (le_refl ‖S carrier nu r‖) hru) hrs)
  have himagBound : ‖complexImaginaryHiddenFeedback aperture nu u b r s‖ ≤
      ‖S carrier nu s‖ +
        finiteGalerkinInteractionCost carrier aperture *
          (‖r‖ * ‖b‖ + ‖u‖ * ‖s‖ + ‖r‖ * ‖s‖) +
        finiteGalerkinInteractionCost carrier aperture *
          (‖s‖ * ‖u‖ + ‖b‖ * ‖r‖ + ‖s‖ * ‖r‖) := by
    rw [himag]
    have htriangle : ‖S carrier nu s -
        (B carrier aperture (u + r) (b + s) - B carrier aperture u b) -
        (B carrier aperture (b + s) (u + r) - B carrier aperture b u)‖ ≤
        ‖S carrier nu s‖ +
          ‖B carrier aperture (u + r) (b + s) - B carrier aperture u b‖ +
          ‖B carrier aperture (b + s) (u + r) - B carrier aperture b u‖ := by
      simpa only [sub_eq_add_neg, norm_neg] using
        (norm_add₃_le : ‖S carrier nu s +
          -(B carrier aperture (u + r) (b + s) - B carrier aperture u b) +
          -(B carrier aperture (b + s) (u + r) - B carrier aperture b u)‖ ≤
          ‖S carrier nu s‖ +
            ‖-(B carrier aperture (u + r) (b + s) - B carrier aperture u b)‖ +
            ‖-(B carrier aperture (b + s) (u + r) - B carrier aperture b u)‖)
    exact htriangle.trans (add_le_add
      (add_le_add (le_refl ‖S carrier nu s‖) (norm_B_mixed_difference_le aperture u b r s))
      (norm_B_mixed_difference_le aperture b u s r))
  calc
    _ ≤ (‖S carrier nu r‖ +
        finiteGalerkinInteractionCost carrier aperture * (2 * ‖u‖ + ‖r‖) * ‖r‖ +
        finiteGalerkinInteractionCost carrier aperture * (2 * ‖b‖ + ‖s‖) * ‖s‖) +
      (‖S carrier nu s‖ + finiteGalerkinInteractionCost carrier aperture *
        (‖r‖ * ‖b‖ + ‖u‖ * ‖s‖ + ‖r‖ * ‖s‖) +
        finiteGalerkinInteractionCost carrier aperture *
          (‖s‖ * ‖u‖ + ‖b‖ * ‖r‖ + ‖s‖ * ‖r‖)) :=
      add_le_add hrealBound himagBound
    _ = _ := by ring

section Receiver
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The full receiver defect includes chart motion and source mismatch. The
source is never silently discarded because the nonlinear field is Leray projected. -/
def complexReceiverDefect
    (q chartRate : State carrier →L[ℝ] Y) (feedback source : State carrier)
    (coarseSource : Y) (state : State carrier) : Y :=
  chartRate state + q feedback + (q source - coarseSource)

/-- Actual derivative consumer for the complex pair, including both hidden
fields and both source discrepancies. Right-inverse laws are needed only to
identify the residuals as kernel fibres, not to establish this equation. -/
theorem moving_complex_receiver_equation
    (nu : ℝ) (q : ℝ → State carrier →L[ℝ] Y)
    (lift : Y →L[ℝ] State carrier) (chartRate : State carrier →L[ℝ] Y)
    (u b : ℝ → State carrier) (time : ℝ)
    (sourceU sourceB : State carrier) (coarseSourceU coarseSourceB : Y)
    (hq : HasDerivAt q chartRate time)
    (hu : HasDerivAt u (Fu carrier aperture nu (u time) (b time) + sourceU) time)
    (hb : HasDerivAt b
      (complexImaginaryEvolution carrier aperture nu (u time) (b time) + sourceB) time) :
    let U := resolvedState (q time) lift (u time)
    let V := resolvedState (q time) lift (b time)
    let r := hiddenState (q time) lift (u time)
    let s := hiddenState (q time) lift (b time)
    HasDerivAt (fun t ↦ q t (u t))
      (q time (Fu carrier aperture nu U V) + coarseSourceU +
        complexReceiverDefect (q time) chartRate
          (complexRealHiddenFeedback aperture nu U V r s) sourceU coarseSourceU (u time)) time ∧
    HasDerivAt (fun t ↦ q t (b t))
      (q time (complexImaginaryEvolution carrier aperture nu U V) + coarseSourceB +
        complexReceiverDefect (q time) chartRate
          (complexImaginaryHiddenFeedback aperture nu U V r s) sourceB coarseSourceB (b time)) time := by
  dsimp only
  have hur : resolvedState (q time) lift (u time) + hiddenState (q time) lift (u time) =
      u time := by unfold hiddenState; abel
  have hbr : resolvedState (q time) lift (b time) + hiddenState (q time) lift (b time) =
      b time := by unfold hiddenState; abel
  have hR := complexReal_hidden_feedback aperture nu
    (resolvedState (q time) lift (u time)) (resolvedState (q time) lift (b time))
    (hiddenState (q time) lift (u time)) (hiddenState (q time) lift (b time))
  have hI := complexImaginary_hidden_feedback aperture nu
    (resolvedState (q time) lift (u time)) (resolvedState (q time) lift (b time))
    (hiddenState (q time) lift (u time)) (hiddenState (q time) lift (b time))
  rw [hur, hbr] at hR hI
  have hdu := hq.clm_apply hu
  have hdb := hq.clm_apply hb
  constructor
  · convert hdu using 1
    simp only [complexReceiverDefect, ← hR, map_add, map_sub]
    abel
  · convert hdb using 1
    simp only [complexReceiverDefect, ← hI, map_add, map_sub]
    abel

/-- Quantitative complete receiver service: source/boundary mismatch and chart
motion are charged separately from the two hidden nonlinear returns. -/
theorem norm_complex_receiver_defect_le
    (nu : ℝ) (q chartRate : State carrier →L[ℝ] Y)
    (u b r s sourceU sourceB : State carrier) (coarseSourceU coarseSourceB : Y) :
    ‖complexReceiverDefect q chartRate
        (complexRealHiddenFeedback aperture nu u b r s) sourceU coarseSourceU (u + r)‖ +
      ‖complexReceiverDefect q chartRate
        (complexImaginaryHiddenFeedback aperture nu u b r s) sourceB coarseSourceB (b + s)‖ ≤
    ‖chartRate (u + r)‖ + ‖chartRate (b + s)‖ +
      ‖q‖ * (‖S carrier nu r‖ + ‖S carrier nu s‖ +
        finiteGalerkinInteractionCost carrier aperture *
          (2 * (‖u‖ + ‖b‖) + (‖r‖ + ‖s‖)) * (‖r‖ + ‖s‖)) +
      ‖q sourceU - coarseSourceU‖ + ‖q sourceB - coarseSourceB‖ := by
  have hbound (feedback source state : State carrier) (coarseSource : Y) :
      ‖complexReceiverDefect q chartRate feedback source coarseSource state‖ ≤
        ‖chartRate state‖ + ‖q‖ * ‖feedback‖ + ‖q source - coarseSource‖ := by
    unfold complexReceiverDefect
    calc
      _ ≤ ‖chartRate state‖ + ‖q feedback‖ + ‖q source - coarseSource‖ := norm_add₃_le
      _ ≤ _ := add_le_add
        (add_le_add (le_refl ‖chartRate state‖) (q.le_opNorm feedback))
        (le_refl ‖q source - coarseSource‖)
  have hR := hbound (complexRealHiddenFeedback aperture nu u b r s) sourceU (u + r) coarseSourceU
  have hI := hbound (complexImaginaryHiddenFeedback aperture nu u b r s) sourceB (b + s) coarseSourceB
  have hF := mul_le_mul_of_nonneg_left
    (norm_complex_hidden_feedback_le aperture nu u b r s) (norm_nonneg q)
  nlinarith

/-- The coupled conductive consumer includes magnetic back-reaction in its
momentum field, the actual induction sign, chart motion and both source
discrepancies. Pressure/traction lifting and unresolved kinetic stress must be
attached through the stated source ports; this finite theorem does not close
them. It imposes no identification of the magnetic field with a complex phase. -/
theorem moving_mhd_receiver_equation
    (nu eta : ℝ) (q : ℝ → State carrier →L[ℝ] Y)
    (lift : Y →L[ℝ] State carrier) (chartRate : State carrier →L[ℝ] Y)
    (u b : ℝ → State carrier) (time : ℝ)
    (sourceU sourceB : State carrier) (coarseSourceU coarseSourceB : Y)
    (hq : HasDerivAt q chartRate time)
    (hu : HasDerivAt u (Fu carrier aperture nu (u time) (b time) + sourceU) time)
    (hb : HasDerivAt b (Fb carrier aperture eta (u time) (b time) + sourceB) time) :
    let U := resolvedState (q time) lift (u time)
    let V := resolvedState (q time) lift (b time)
    let r := hiddenState (q time) lift (u time)
    let s := hiddenState (q time) lift (b time)
    HasDerivAt (fun t ↦ q t (u t))
      (q time (Fu carrier aperture nu U V) + coarseSourceU +
        (chartRate (u time) + q time (complexRealHiddenFeedback aperture nu U V r s) +
          (q time sourceU - coarseSourceU))) time ∧
    HasDerivAt (fun t ↦ q t (b t))
      (q time (Fb carrier aperture eta U V) + coarseSourceB +
        (chartRate (b time) + q time (magneticHiddenFeedback aperture eta U V r s) +
          (q time sourceB - coarseSourceB))) time := by
  dsimp only
  have hur : resolvedState (q time) lift (u time) + hiddenState (q time) lift (u time) =
      u time := by unfold hiddenState; abel
  have hbr : resolvedState (q time) lift (b time) + hiddenState (q time) lift (b time) =
      b time := by unfold hiddenState; abel
  have hR := complexReal_hidden_feedback aperture nu
    (resolvedState (q time) lift (u time)) (resolvedState (q time) lift (b time))
    (hiddenState (q time) lift (u time)) (hiddenState (q time) lift (b time))
  have hB := magnetic_hidden_feedback aperture eta
    (resolvedState (q time) lift (u time)) (resolvedState (q time) lift (b time))
    (hiddenState (q time) lift (u time)) (hiddenState (q time) lift (b time))
  rw [hur, hbr] at hR hB
  constructor
  · convert hq.clm_apply hu using 1
    simp only [← hR, map_add, map_sub]
    abel
  · convert hq.clm_apply hb using 1
    simp only [← hB, map_add, map_sub]
    abel

end Receiver

section Audit
#print axioms complexReal_hidden_feedback
#print axioms complexImaginary_hidden_feedback
#print axioms norm_B_mixed_difference_le
#print axioms norm_complex_hidden_feedback_le
#print axioms moving_complex_receiver_equation
#print axioms norm_complex_receiver_defect_le
#print axioms magnetic_hidden_feedback
#print axioms magnetic_hidden_feedback_differs_from_complex
#print axioms norm_magnetic_hidden_feedback_le
#print axioms moving_mhd_receiver_equation
end Audit

end Holonics.Physics.ConductiveFluidReflection
