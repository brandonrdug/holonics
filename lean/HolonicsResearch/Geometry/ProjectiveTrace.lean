import Mathlib

/-!
# The squared trace over the determinant is the one reading of a projective two-by-two transport, and a reading that varies obeys no relation

[proved-standard] The source is the record of December 5
(`research/records/2026-12-05_A_SUM_OVER_EVERY_LABELING_IS_HELD_AS_ONE_ROW_A_WIRE_ON_A_TREE_OF_CONTACTS_A_GRID_HAS_NO_SHORT_SUM_AND_A_GAIN_ONCE_A_STEP_AGAINST_A_COST_ONCE_A_PAIR_STOPS_AT_THE_SQUARE_ROOT.md`,
§4), which reads OpenAI's *Exotic four-spheres detected by Khovanov homology* (December 4, 2026) on the objects. That
paper identifies a pair of oppositely oriented parallel tori around a loop `γ` with the function
`t(γ) = tr(G)·tr(G⁻¹) = tr(G)²/det G` of the projective holonomy `G` around `γ`, and detects its spheres by the
independence of `1, t, t², …`. The tree reads a transport of two strands by the same two numbers:
`Holonics.Compression.Landmark.SiteKind.siteKind` sorts it into turn, null lock or boost by `tr²` against `4·det`.

What is proved.

1. **The trace of the adjugate is the trace** at size two (`trace_adjugate`), so `tr(G)·tr(G⁻¹) = tr(G)²/det G`
   (`trace_mul_trace_inv`).
2. **The reading is projective** (`sqTrace_smul`): `t(c·G) = t(G)` for `c ≠ 0`. It is a class function
   (`sqTrace_conj`): `t(P·G·P⁻¹) = t(G)`. It is the same for a transport and its inverse (`sqTrace_inv`), the two
   orientations.
3. **The trace identity of rank two** (`trace_mul_trace`): `tr(A)·tr(B) = tr(A·B) + tr(A·adj B)`, so for `det B = 1`
   the product of two traces is the sum of the traces of the two ways of composing.
4. **A reading that takes infinitely many values obeys no polynomial relation** (`no_relation_of_varying`): the
   powers `1, t, t², …` of such a reading are independent.

Limits. Nothing here concerns four-manifolds, link homology or skein modules: the paper's claim that the classes of
the torus pairs are independent in a homotopy sphere is not stated. Statement 4 is the elementary half of that
independence, the half that needs only a varying trace.

The computational object is the helical pair interaction: a transport of two strands around a loop is a cell's
holonomy, and its reading must not depend on the frame it is written in or on the scale of the strands. Of the
winding guide's six general objects this is cell holonomy; the helix, the pair, faces and placement, the tube and the
tower stay attached.

Consumers: atlas `trace.projective-squared-trace`; `Holonics/Compression/Landmark/SiteKind` (the three kinds by
`tr²` against `4·det`), `HolonicsResearch/Geometry/CellPassBand` (`cell_trace_sq`).

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Holonics.Geometry.ProjectiveTrace

open Matrix

section Ring

variable {R : Type*} [CommRing R]

/-- [proved-standard] **At size two the adjugate has the trace of the matrix.** -/
theorem trace_adjugate (G : Matrix (Fin 2) (Fin 2) R) : (adjugate G).trace = G.trace := by
  rw [Matrix.adjugate_fin_two]
  simp [Matrix.trace_fin_two]
  ring

/-- [proved-standard] **The trace identity of rank two:** `tr(A)·tr(B) = tr(A·B) + tr(A·adj B)`. -/
theorem trace_mul_trace (A B : Matrix (Fin 2) (Fin 2) R) :
    A.trace * B.trace = (A * B).trace + (A * adjugate B).trace := by
  rw [Matrix.adjugate_fin_two]
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

end Ring

section Field

variable {K : Type*} [Field K]

/-- The squared trace over the determinant: the reading of a projective transport of two strands. -/
def sqTrace (G : Matrix (Fin 2) (Fin 2) K) : K := G.trace ^ 2 / G.det

/-- [proved-standard] **The reading is the trace of the transport times the trace of its inverse.** -/
theorem trace_mul_trace_inv (G : Matrix (Fin 2) (Fin 2) K) :
    G.trace * (G⁻¹).trace = sqTrace G := by
  rw [Matrix.inv_def, Matrix.trace_smul, trace_adjugate, sqTrace, Ring.inverse_eq_inv', smul_eq_mul]
  ring

/-- [proved-standard] **The reading is projective:** a common scale of the strands leaves it. -/
theorem sqTrace_smul {c : K} (hc : c ≠ 0) (G : Matrix (Fin 2) (Fin 2) K) : sqTrace (c • G) = sqTrace G := by
  unfold sqTrace
  rw [Matrix.trace_smul, Matrix.det_smul, Fintype.card_fin, smul_eq_mul]
  by_cases hd : G.det = 0
  · simp [hd]
  · field_simp

/-- [proved-standard] **The reading is a class function:** a change of frame leaves it. -/
theorem sqTrace_conj (P : (Matrix (Fin 2) (Fin 2) K)ˣ) (G : Matrix (Fin 2) (Fin 2) K) :
    sqTrace ((P : Matrix (Fin 2) (Fin 2) K) * G *
      ((P⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K)) = sqTrace G := by
  unfold sqTrace
  rw [Matrix.trace_mul_cycle, Matrix.det_mul, Matrix.det_mul]
  have h1 : ((P⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) * (P : Matrix (Fin 2) (Fin 2) K) = 1 :=
    Units.inv_mul P
  have h2 : (P : Matrix (Fin 2) (Fin 2) K).det *
      ((P⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K).det = 1 := by
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  rw [h1, Matrix.one_mul]
  have h3 : (P : Matrix (Fin 2) (Fin 2) K).det * G.det *
      ((P⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K).det = G.det := by
    calc _ = G.det * ((P : Matrix (Fin 2) (Fin 2) K).det *
          ((P⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K).det) := by ring
      _ = G.det := by rw [h2, mul_one]
  rw [h3]

/-- [proved-standard] **The two orientations read alike:** a transport and its inverse have one reading. -/
theorem sqTrace_inv {G : Matrix (Fin 2) (Fin 2) K} (hG : G.det ≠ 0) : sqTrace G⁻¹ = sqTrace G := by
  unfold sqTrace
  rw [Matrix.inv_def, Matrix.trace_smul, trace_adjugate, Matrix.det_smul, Matrix.det_adjugate,
    Fintype.card_fin, Ring.inverse_eq_inv', smul_eq_mul]
  simp only [Nat.reduceSub, pow_one]
  field_simp

end Field

/-- [proved-standard] **A reading that takes infinitely many values obeys no polynomial relation:** its powers
`1, t, t², …` are independent. -/
theorem no_relation_of_varying {X K : Type*} [CommRing K] [IsDomain K] (t : X → K)
    (ht : (Set.range t).Infinite) (p : Polynomial K) (hp : ∀ x, p.eval (t x) = 0) : p = 0 :=
  Polynomial.eq_zero_of_infinite_isRoot p
    (ht.mono (by rintro _ ⟨x, rfl⟩; exact hp x))

end Holonics.Geometry.ProjectiveTrace
