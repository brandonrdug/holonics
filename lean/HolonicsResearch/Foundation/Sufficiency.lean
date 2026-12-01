import Mathlib
import HolonicsResearch.Foundation.Closure
import HolonicsResearch.Foundation.Play

/-!
# A why's descent stops where the next level no longer moves the act, a needless term kept in a loop stands at its loop's gain, a move that serves every set of symbols only chooses the place, and two reversals make a copy

Source: the record
`2026-12-01_THE_CHILDS_WHY_CLOSES_ON_SUFFICIENCY_A_NEEDLESS_TERM_IS_CUT_FROM_THE_ACTS_LOOP_AND_A_MOVE_THAT_SERVES_EVERY_SET_OF_SYMBOLS_ONLY_CHOOSES_THE_PLACE.md`
(atlas `release.why-descent-halts-on-sufficiency`, `receiver.needless-term-kept-in-a-loop`,
`helical.move-is-identity-on-symbols`, `helical.reverse-is-a-half-turn-of-the-lag`). The dwell's own rounds stand
as `release.dwell-halts-on-own-contraction` (`Foundation/Closure`); the joint wiggle as
`swing.joint-probe-reads-weave` (`Foundation/Play`); screw and dyad as `helical.dihedral-frames`.

What is proved.

1. **A why's descent** (`descent_depth`, `descent_shortens`): where each level's news at the act is `ρ` times
   the level above's, the news a held share `s` leaves at the top, `(1 − s) c`, falls under the act's spread `g`
   by level `k` once `k log(1/ρ) ≥ log((1 − s) c/g)`; and the depth that takes is no larger where the stores
   hold more of the levels: a child's descent is longer than an adult's by the log of their shares' ratio.
2. **A needless term kept in a loop** (`needless_loop_spread`, `needless_spread_grows`,
   `needless_term_reads_nothing`, `needless_term_free`): a fluctuation of power `σ²` a round, independent of the
   act, kept in a loop of gain `ρ`, stands at `σ²/(1 − ρ²)`, which grows without bound as the loop nears
   closure; a term that enters the response neither alone nor with another part leaves the joint wiggle at zero
   and the response the same at every value it takes.
3. **Moves on places** (`reverse_involution`, `two_reversals_copy`, `reverse_copy_reverse`, `reverse_lag_rate`):
   a reversal is a half-turn of the source index, `j ↦ 2a − j`; it undoes itself, two of them about different
   middles make a copy at the lag `2(a − b)`, a reversal conjugates a copy to the copy back, and a reversal's lag
   grows by two a place where a copy's is held.
4. **A move that serves every set of symbols only chooses the place** (`reusable_move_is_scalar`): an operator on
   the symbols' rows that commutes with every elementary change of their chart, `1 + E_ij` for `i ≠ j`, is a
   multiple of the identity (Schur's lemma in its matrix form).
5. **The rate's price** (`rate_costs_log_ratio`): locating a lag among `N` and a rate among `R` by coincidence
   over `A` symbols costs `log N/log A + log R/log A` places of evidence.

Limits: item 1 assumes a steady ratio of levels; item 2's loop is linear and its fluctuation independent of
the state; item 4 is over a field, with the elementary charts alone.

Computational object: the helical pair interaction; the pair (the act and a term read together), faces and
placement (a move's place), the helix (the source index's screw and dyad), and the tower thread (the levels of a
why).

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Holonics.Sufficiency

open Real

/-- [proved] The news left at the top falls under the act's spread by the level the place's own count reaches. -/
theorem descent_depth (s c g ρ : ℝ) (k : ℕ) (hρ : 0 < ρ) (hg : 0 < g) (hs : s < 1) (hc : 0 < c)
    (hk : Real.log ((1 - s) * c / g) ≤ k * Real.log (1 / ρ)) : ρ ^ k * ((1 - s) * c) ≤ g :=
  Holonics.Closure.rounds_to_close ρ g ((1 - s) * c) k hρ hg (mul_pos (sub_pos.mpr hs) hc) hk

/-- [proved] The more of the levels the stores hold, the shorter the descent. -/
theorem descent_shortens (s₁ s₂ c g : ℝ) (hc : 0 < c) (hg : 0 < g) (h12 : s₁ ≤ s₂) (h2 : s₂ < 1) :
    Real.log ((1 - s₂) * c / g) ≤ Real.log ((1 - s₁) * c / g) := by
  have hpos : 0 < (1 - s₂) * c / g := div_pos (mul_pos (sub_pos.mpr h2) hc) hg
  apply Real.log_le_log hpos
  refine div_le_div_of_nonneg_right ?_ hg.le
  refine mul_le_mul_of_nonneg_right ?_ hc.le
  linarith

/-- [proved] A needless fluctuation kept in a loop of gain `ρ` stands at `σ²/(1 − ρ²)`. -/
theorem needless_loop_spread (ρ σ v : ℝ) (hρ : ρ ^ 2 < 1) (h : v = ρ ^ 2 * v + σ ^ 2) :
    v = σ ^ 2 / (1 - ρ ^ 2) := by
  have hne : 1 - ρ ^ 2 ≠ 0 := (sub_pos.mpr hρ).ne'
  rw [eq_div_iff hne]
  linarith

/-- [proved] It grows as the loop nears closure. -/
theorem needless_spread_grows (ρ₁ ρ₂ σ : ℝ) (h12 : ρ₁ ^ 2 ≤ ρ₂ ^ 2) (h2 : ρ₂ ^ 2 < 1) :
    σ ^ 2 / (1 - ρ₁ ^ 2) ≤ σ ^ 2 / (1 - ρ₂ ^ 2) := by
  apply div_le_div_of_nonneg_left (sq_nonneg σ) (sub_pos.mpr h2)
  linarith

/-- [proved] A term that enters no pair with the act leaves the joint wiggle at zero. -/
theorem needless_term_reads_nothing (c p q A C s r : ℝ) :
    Holonics.Play.quad c p q A 0 C s r * (s * r) + Holonics.Play.quad c p q A 0 C (-s) r * (-s * r)
      + Holonics.Play.quad c p q A 0 C s (-r) * (s * -r)
      + Holonics.Play.quad c p q A 0 C (-s) (-r) * (-s * -r) = 0 := by
  have h := Holonics.Play.joint_probe_reads_weave c p q A 0 C s r
  rw [h]
  ring

/-- [proved] A term that enters the response neither alone nor with another part leaves it the same at every
value it takes. -/
theorem needless_term_free (c p A x y : ℝ) :
    Holonics.Play.quad c p 0 A 0 0 x y = Holonics.Play.quad c p 0 A 0 0 x 0 := by
  unfold Holonics.Play.quad
  ring

/-- [proved] A reversal: the source index half-turned about the middle `a`. -/
def reverse (a j : ℤ) : ℤ := 2 * a - j

/-- [proved] A copy: the source index translated by `d`. -/
def copy (d j : ℤ) : ℤ := j + d

/-- [proved] A reversal undoes itself. -/
theorem reverse_involution (a j : ℤ) : reverse a (reverse a j) = j := by
  unfold reverse
  ring

/-- [proved] Two reversals about different middles make a copy. -/
theorem two_reversals_copy (a b j : ℤ) : reverse a (reverse b j) = copy (2 * (a - b)) j := by
  unfold reverse copy
  ring

/-- [proved] A reversal conjugates a copy to the copy back. -/
theorem reverse_copy_reverse (a d j : ℤ) : reverse a (copy d (reverse a j)) = copy (-d) j := by
  unfold reverse copy
  ring

/-- [proved] A reversal's lag grows by two a place. -/
theorem reverse_lag_rate (a t : ℤ) : (t + 1) - reverse a (t + 1) = (t - reverse a t) + 2 := by
  unfold reverse
  ring

/-- [proved] A move that commutes with every elementary change of the symbols' chart is a multiple of the
identity: it carries every symbol through unchanged and may only choose the place. -/
theorem reusable_move_is_scalar {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ)
    (hM : ∀ i j : n, i ≠ j → Commute (1 + Matrix.single i j (1 : ℝ)) M) :
    M ∈ Set.range (Matrix.scalar n) := by
  refine Matrix.mem_range_scalar_of_commute_single ?_
  intro i j hij
  have h := (hM i j hij).sub_left (Commute.one_left M)
  simpa using h

/-- [proved] Locating a lag and a rate by coincidence costs the rate's log over the symbols' log more places. -/
theorem rate_costs_log_ratio (N R A : ℝ) (hN : 0 < N) (hR : 0 < R) :
    Real.log (N * R) / Real.log A = Real.log N / Real.log A + Real.log R / Real.log A := by
  rw [Real.log_mul hN.ne' hR.ne', add_div]

end Holonics.Sufficiency
