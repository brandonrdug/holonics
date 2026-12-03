import Mathlib

/-!
# A reader joins her face as the meet behind a switch, and the join the fovea was built with is that join at a moved switch

[proved-standard] The source is the receipts of December 2 and 3
(`research/records/receipts/2026-12-02_unfolding/GUESSES.md`, guesses N1 and N1w; the ruler `n1_walk.py` beside it). It
stands beside the switch that runs along an act (atlas `receiver.fovea-switch-runs-along-the-act`), whose evidence at a place
is the factor proved here, and the population's mixture (`receiver.population-mixture`), which is the plain join below.

Her face at a place is `p`, a reader's face there is `f` (the pooled face of the walkers that read a written place), and the
reader's mass is `ρ`. Their pairing is `⟨p, f⟩ = Σ_c p(c) f(c)`, the share of her face that the reader's offer covers. Three
joins of the two faces are written, and what is proved is how they stand to each other:

1. **The voted join is a face** (`voted_sum`): `q(c) = p(c)((1 − ρ) + ρ f(c)/⟨p, f⟩)` sums to one. It is the plain mixture
   of her face with the meet `p f/⟨p, f⟩` (`voted_eq_mixture_meet`): her face votes among the reader's offers before they
   are mixed in.
2. **A reader that says nothing changes nothing** (`voted_silent`): where `f` is constant the voted join is her face, where
   the plain mixture `(1 − ρ) p + ρ f` (`mixture_silent`) has moved a share `ρ` of her face onto every symbol.
3. **A lone walker joins as in the mixture** (`voted_lone`): where `f` is one symbol the two joins are equal.
4. **An astray reader costs its mass and no more** (`voted_astray`, `voted_astray_code`, `voted_floor`): where the written
   symbol is one the reader does not offer, `q(x) = (1 − ρ) p(x)`, a code of `−log(1 − ρ)` over her face's own; at every
   symbol `q ≥ (1 − ρ) p`.
5. **A written symbol moves the reader's odds by `f(x)/⟨p, f⟩`** (`posterior_odds`): the factor whose logarithm the running
   switch sums along an act. A walker reading the written symbol gains `1/⟨p, f⟩` against no reader.
6. **The join as built is the voted join at a moved switch** (`built_eq_voted`, `moved_odds`): `m ∝ p((1 − ρ) u + ρ f)`
   with `u` the flat face's share is the voted join whose odds are `ρ/(1 − ρ) · ⟨p, f⟩/u`. On an alphabet of 257 symbols
   with her face at a half on a symbol the reader offers, a switch at a tenth acts at `257/275`
   (`moved_switch_at_a_tenth`). The pairing is read before the symbol is written, so the switch that acts moves with it
   from place to place whatever the switch's own state holds.
-/

namespace Holonics.WalkerJoin

open Finset

variable {α : Type*} [Fintype α]

/-- [definition] The pairing of her face with a reader's: the share of her face that the reader's offer covers. -/
def pairing (p f : α → ℝ) : ℝ := ∑ c, p c * f c

/-- [definition] The meet of the two faces: the reader's offers weighed by her face. -/
noncomputable def meet (p f : α → ℝ) (c : α) : ℝ := p c * f c / pairing p f

/-- [definition] The plain mixture of two faces at a reader's mass `ρ`. -/
def mixture (ρ : ℝ) (p f : α → ℝ) (c : α) : ℝ := (1 - ρ) * p c + ρ * f c

/-- [definition] The voted join: her face, lifted at each symbol by the reader's offer over the pairing. -/
noncomputable def voted (ρ : ℝ) (p f : α → ℝ) (c : α) : ℝ := p c * ((1 - ρ) + ρ * f c / pairing p f)

/-- [definition] The join as the fovea was built: her face times the flat share and the reader's face, renormalized. -/
noncomputable def built (u ρ : ℝ) (p f : α → ℝ) (c : α) : ℝ :=
  p c * ((1 - ρ) * u + ρ * f c) / ((1 - ρ) * u + ρ * pairing p f)

/-- [definition] The switch at which the join as built acts. -/
noncomputable def moved (u ρ : ℝ) (p f : α → ℝ) : ℝ := ρ * pairing p f / ((1 - ρ) * u + ρ * pairing p f)

/-- [definition] The reader's mass after the symbol `x` is written under the voted join. -/
noncomputable def posterior (ρ : ℝ) (p f : α → ℝ) (x : α) : ℝ :=
  ρ * f x / ((1 - ρ) * pairing p f + ρ * f x)

/-- [proved-standard] The voted join is the plain mixture of her face with the meet. -/
theorem voted_eq_mixture_meet (ρ : ℝ) (p f : α → ℝ) (c : α) : voted ρ p f c = mixture ρ p (meet p f) c := by
  unfold voted mixture meet
  ring

/-- [proved-standard] The voted join is a face: it sums to one where her face does and the pairing is not zero. -/
theorem voted_sum (ρ : ℝ) (p f : α → ℝ) (hp : ∑ c, p c = 1) (hZ : pairing p f ≠ 0) : ∑ c, voted ρ p f c = 1 := by
  have h : ∀ c, voted ρ p f c = (1 - ρ) * p c + ρ / pairing p f * (p c * f c) := by
    intro c
    unfold voted
    ring
  have hpair : ∑ c, p c * f c = pairing p f := rfl
  have hcancel : ρ / pairing p f * pairing p f = ρ := by field_simp
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, hp, hpair, hcancel]
  ring

/-- [proved-standard] A reader that says nothing changes nothing: where its face is constant the voted join is her face. -/
theorem voted_silent (ρ k : ℝ) (p : α → ℝ) (hp : ∑ c, p c = 1) (hk : k ≠ 0) (c : α) :
    voted ρ p (fun _ => k) c = p c := by
  have hpair : pairing p (fun _ => k) = k := by
    unfold pairing
    rw [← Finset.sum_mul, hp, one_mul]
  unfold voted
  rw [hpair]
  field_simp
  ring

omit [Fintype α] in
/-- [proved-standard] The plain mixture with a reader that says nothing has moved a share `ρ` of her face onto every symbol. -/
theorem mixture_silent (ρ k : ℝ) (p : α → ℝ) (c : α) : mixture ρ p (fun _ => k) c = p c - ρ * (p c - k) := by
  unfold mixture
  ring

/-- [proved-standard] A lone walker joins as in the mixture: where the reader offers one symbol the two joins are equal. -/
theorem voted_lone [DecidableEq α] (ρ : ℝ) (p : α → ℝ) (y : α) (hy : p y ≠ 0) (c : α) :
    voted ρ p (fun c => if c = y then 1 else 0) c = mixture ρ p (fun c => if c = y then 1 else 0) c := by
  have hpair : pairing p (fun c => if c = y then 1 else 0) = p y := by
    unfold pairing
    simp
  unfold voted mixture
  rw [hpair]
  by_cases h : c = y
  · subst h
    simp
    field_simp
  · simp [h]
    ring

/-- [proved-standard] An astray reader costs its mass: at a symbol the reader does not offer the voted join is her face
less the reader's share. -/
theorem voted_astray (ρ : ℝ) (p f : α → ℝ) (x : α) (hx : f x = 0) : voted ρ p f x = (1 - ρ) * p x := by
  unfold voted
  rw [hx]
  ring

/-- [proved-standard] The same in code: an astray reader adds `−log(1 − ρ)` to her face's own code and nothing else. -/
theorem voted_astray_code (ρ : ℝ) (p f : α → ℝ) (x : α) (hx : f x = 0) (hρ : ρ < 1) (hpx : 0 < p x) :
    -Real.log (voted ρ p f x) = -Real.log (p x) + -Real.log (1 - ρ) := by
  rw [voted_astray ρ p f x hx, Real.log_mul (by linarith) (ne_of_gt hpx)]
  ring

/-- [proved-standard] The floor at every symbol: the voted join never stands under her face less the reader's share. -/
theorem voted_floor (ρ : ℝ) (p f : α → ℝ) (c : α) (hρ : 0 ≤ ρ) (hp : 0 ≤ p c) (hf : 0 ≤ f c)
    (hZ : 0 < pairing p f) : (1 - ρ) * p c ≤ voted ρ p f c := by
  have h : voted ρ p f c = (1 - ρ) * p c + ρ * (p c * f c / pairing p f) := by
    unfold voted
    ring
  rw [h]
  have : 0 ≤ ρ * (p c * f c / pairing p f) := mul_nonneg hρ (div_nonneg (mul_nonneg hp hf) hZ.le)
  linarith

/-- [proved-standard] A written symbol moves the reader's odds by the reader's offer over the pairing. -/
theorem posterior_odds (ρ : ℝ) (p f : α → ℝ) (x : α) (hρ : ρ ≠ 1) (hZ : pairing p f ≠ 0)
    (hq : (1 - ρ) * pairing p f + ρ * f x ≠ 0) :
    posterior ρ p f x / (1 - posterior ρ p f x) = ρ / (1 - ρ) * (f x / pairing p f) := by
  have h1 : (1 : ℝ) - ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm hρ)
  have hrest : 1 - posterior ρ p f x = (1 - ρ) * pairing p f / ((1 - ρ) * pairing p f + ρ * f x) := by
    unfold posterior
    field_simp
    ring
  rw [hrest]
  unfold posterior
  field_simp

/-- [proved-standard] The join as built is the voted join at the moved switch. -/
theorem built_eq_voted (u ρ : ℝ) (p f : α → ℝ) (hZ : pairing p f ≠ 0)
    (hD : (1 - ρ) * u + ρ * pairing p f ≠ 0) (c : α) : built u ρ p f c = voted (moved u ρ p f) p f c := by
  unfold built voted moved
  field_simp
  ring

/-- [proved-standard] The moved switch's odds are the switch's own times the pairing over the flat share. -/
theorem moved_odds (u ρ : ℝ) (p f : α → ℝ) (hu : u ≠ 0) (hρ : ρ ≠ 1)
    (hD : (1 - ρ) * u + ρ * pairing p f ≠ 0) :
    moved u ρ p f / (1 - moved u ρ p f) = ρ / (1 - ρ) * (pairing p f / u) := by
  have h1 : (1 : ℝ) - ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm hρ)
  have hrest : 1 - moved u ρ p f = (1 - ρ) * u / ((1 - ρ) * u + ρ * pairing p f) := by
    unfold moved
    field_simp
    ring
  rw [hrest]
  unfold moved
  field_simp

/-- [proved-standard] On 257 symbols, with her face at a half on the symbol a reader offers, a switch at a tenth acts at
`257/275`. -/
theorem moved_switch_at_a_tenth :
    ((1 : ℝ) / 10 * (1 / 2)) / ((1 - 1 / 10) * (1 / 257) + 1 / 10 * (1 / 2)) = 257 / 275 := by
  norm_num

end Holonics.WalkerJoin
