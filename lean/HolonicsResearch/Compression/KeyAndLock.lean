import Mathlib

/-!
# Key and lock in an order: a code's price on a line is the time its bits are held, an exchange of neighbours moves freedom and keeps it, and a group code's digits are whole

The derivation of December 12 (the document *The December 12 mathematics, derived for Athena*, sections "A price on a line
is the time a bit is held" and "Key and lock") reads Arithmetic tensor geometry's appendices on a code placed on a line.
A code's places are read in an order; the digit of a place is what is still free there once the places before it are
known. This file holds the finite part.

[proved-standard; formal-checked] What is proved.

1. **The rank across a cut is a sum of digits** (`rank_eq_sum_digits`). With `f j` the bits free at place `j` read forward
   (so the first `k + 1` places hold `∑_{j ≤ k} f j`), `b j` the bits free there read backward (so the places after `k`
   hold `∑_{j > k} b j`) and `T` the whole, the rank across the cut after place `k`, what the two sides hold less the
   whole, is `∑_{j > k} (b j − f j)`.
2. **The price by cuts is the time the bits are held** (`price_by_cuts`, `price_by_cuts_eq_bits_held`). Placed at times
   `x j`, the price `∑_k (x (k + 1) − x k) · rank k` over the cuts equals `∑_j (x j − x 0) · (b j − f j)`, and, the two
   readings holding the same whole, `∑_j x j · (b j − f j)`: bit by bit, the time between where the bit is free and where
   it is bound. Summation by parts; no rank is computed.
3. **An exchange of neighbours moves freedom and keeps it** (`exchange_later`, `exchange_earlier`, `exchange_conserves`).
   For any set function `H` (the bits a set of places holds), exchanging neighbours `i`, `j` after the places `B` takes
   from the one now read later and gives to the one now read earlier the same amount, `I(i; j | B)`; their sum is kept.
   Where `H` is submodular the amount is not below nought, so a place read later is never freer (`later_never_freer`).
4. **A group code's digits are whole** (`extensions_card_eq_ker`, `extensions_whole`). Where reading a prefix of the
   places is an additive map `φ` of the code, every prefix that occurs has as many codewords extending it as the map's
   kernel holds; and where a longer prefix's map `ψ` has its kernel inside `φ`'s, `|ker φ| = [ker φ : ker ψ] · |ker ψ|`:
   the codewords one more place leaves open from any prefix are a whole number, the same for every prefix. Ruler: the
   sum code `(a, b, a + b)` over `ZMod 3` read in its own order has three, three and one (`sum_code_digits`).

Limits. Statement 2 takes the digits as given numbers; for a code they are logarithms of the counts statement 4 makes
whole, and the price of a tensor that is no code is not a sum of ranks, so nothing is said of it. Statement 3 is the
identity for any set function; that the bits a code's places hold are submodular is the standard Shannon inequality and
is taken as the hypothesis of `later_never_freer`. Where the code is no group (a decimal sum with its carry) the
extensions of a prefix depend on the prefix and statement 4 says nothing.

The computational object is the helical pair interaction: a place is a contact read in an order, a digit the freedom a
contact still has given those read before it, and a key and its lock one code read two ways round. Of the winding
guide's six general objects this touches placement (the order and the gaps) and faces (a cut's rank is what one side
shows the other); the pair, cell holonomy, tube and tower thread stay attached.

Neighbours, not repeated here: `HolonicsResearch/Computation/StateSumCut.lean` (a tree's sum held as one row a wire),
`HolonicsResearch/Compression/CipherCode.lean` (`pad_bijective`: a code read without its key), and
`HolonicsResearch/Computation/FormulaPrice.lean`.
-/

namespace HolonicsResearch.Compression.KeyAndLock

open Finset

/-- What the first `k + 1` places hold, read forward, and what the places after `k` hold, read backward, less the whole:
the rank across the cut after place `k`, as a sum of the two readings' digits. -/
theorem rank_eq_sum_digits (n k : ℕ) (hk : k < n) (f b : ℕ → ℤ) (T : ℤ) (hf : ∑ j ∈ range n, f j = T) :
    (∑ j ∈ range (k + 1), f j) + (∑ j ∈ Ico (k + 1) n, b j) - T = ∑ j ∈ Ico (k + 1) n, (b j - f j) := by
  have hsplit : ∑ j ∈ range n, f j = ∑ j ∈ range (k + 1), f j + ∑ j ∈ Ico (k + 1) n, f j :=
    (sum_range_add_sum_Ico f (show k + 1 ≤ n by omega)).symm
  rw [sum_sub_distrib, ← hf, hsplit]
  ring

/-- Summation by parts: the price by cuts, each gap times the rank across it, is each place's time since the first times its
two digits' difference. -/
theorem price_by_cuts (n : ℕ) (x d : ℕ → ℤ) :
    ∑ k ∈ range n, (x (k + 1) - x k) * ∑ j ∈ Ico (k + 1) (n + 1), d j
      = ∑ j ∈ range (n + 1), (x j - x 0) * d j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ∀ k ∈ range (n + 1), (x (k + 1) - x k) * ∑ j ∈ Ico (k + 1) (n + 1 + 1), d j
        = (x (k + 1) - x k) * ∑ j ∈ Ico (k + 1) (n + 1), d j + (x (k + 1) - x k) * d (n + 1) := by
      intro k hk
      rw [mem_range] at hk
      rw [sum_Ico_succ_top (by omega), mul_add]
    rw [sum_congr rfl hstep, sum_add_distrib, sum_range_succ (fun k => (x (k + 1) - x k) * ∑ j ∈ Ico (k + 1) (n + 1), d j),
      ih, Ico_self, sum_empty, mul_zero, add_zero, ← sum_mul, sum_range_sub (fun k => x k), sum_range_succ _ (n + 1)]

/-- The price by cuts is the time the bits are held: where the two readings hold the same whole, the first place's time
drops out, and what is left is each place's time times what is bound there less what is free there. -/
theorem price_by_cuts_eq_bits_held (n : ℕ) (x f b : ℕ → ℤ) (hsame : ∑ j ∈ range (n + 1), f j = ∑ j ∈ range (n + 1), b j) :
    ∑ k ∈ range n, (x (k + 1) - x k) * ∑ j ∈ Ico (k + 1) (n + 1), (b j - f j)
      = ∑ j ∈ range (n + 1), x j * (b j - f j) := by
  rw [price_by_cuts n x (fun j => b j - f j)]
  have hzero : ∑ j ∈ range (n + 1), (b j - f j) = 0 := by rw [sum_sub_distrib, hsame, sub_self]
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, hzero, mul_zero, sub_zero]

variable {ι : Type*} [DecidableEq ι]

/-- `I(i; j | B)` for a set function `H`: what `i` and `j` hold apart after `B`, less what they hold together. -/
def shared (H : Finset ι → ℤ) (B : Finset ι) (i j : ι) : ℤ :=
  H (insert i B) + H (insert j B) - H B - H (insert i (insert j B))

/-- Exchanged, the place now read later (`i`, read after `j`) holds `I(i; j | B)` less than it held read first. -/
theorem exchange_later (H : Finset ι → ℤ) (B : Finset ι) (i j : ι) :
    H (insert i (insert j B)) - H (insert j B) = (H (insert i B) - H B) - shared H B i j := by
  unfold shared; ring

/-- And the place now read earlier (`j`, read before `i`) holds the same amount more. -/
theorem exchange_earlier (H : Finset ι → ℤ) (B : Finset ι) (i j : ι) :
    H (insert j B) - H B = (H (insert j (insert i B)) - H (insert i B)) + shared H B i j := by
  unfold shared; rw [insert_comm]; ring

/-- Freedom is moved and kept: the two digits sum to the same in either order. -/
theorem exchange_conserves (H : Finset ι → ℤ) (B : Finset ι) (i j : ι) :
    (H (insert j B) - H B) + (H (insert i (insert j B)) - H (insert j B))
      = (H (insert i B) - H B) + (H (insert j (insert i B)) - H (insert i B)) := by
  rw [insert_comm]; ring

/-- Where the bits held are submodular, what is shared is not below nought, so a place read later is never freer. -/
theorem later_never_freer (H : Finset ι → ℤ) (B : Finset ι) (i j : ι)
    (hsub : H (insert i (insert j B)) + H B ≤ H (insert i B) + H (insert j B)) :
    H (insert i (insert j B)) - H (insert j B) ≤ H (insert i B) - H B := by
  rw [exchange_later]; unfold shared; linarith

/-- A group code: where reading a prefix is an additive map of the code, every prefix that occurs has as many codewords
extending it as the map's kernel holds. -/
theorem extensions_card_eq_ker {C P : Type*} [AddGroup C] [AddGroup P] (φ : C →+ P) (c : C) :
    Nat.card (φ ⁻¹' {φ c}) = Nat.card φ.ker :=
  Nat.card_congr (AddMonoidHom.fiberEquivKer φ c)

/-- And the codewords one more place leaves open are a whole number, the same from every prefix: a longer prefix's kernel
inside a shorter one's, `|ker φ| = [ker φ : ker ψ] · |ker ψ|`. -/
theorem extensions_whole {C P Q : Type*} [AddGroup C] [AddGroup P] [AddGroup Q] (φ : C →+ P) (ψ : C →+ Q)
    (hle : ψ.ker ≤ φ.ker) : Nat.card φ.ker = ψ.ker.relIndex φ.ker * Nat.card ψ.ker := by
  have h := AddSubgroup.relIndex_mul_relIndex (⊥ : AddSubgroup C) ψ.ker φ.ker bot_le hle
  rw [AddSubgroup.relIndex_bot_left, AddSubgroup.relIndex_bot_left] at h
  rw [← h, mul_comm]

/-- The sum code `(a, b, a + b)` over `ZMod 3`, read in its own order: each first place leaves three codewords open, the
first two leave one. -/
theorem sum_code_digits :
    (∀ a : ZMod 3, ((univ : Finset (ZMod 3 × ZMod 3)).filter (fun p => p.1 = a)).card = 3) ∧
    (∀ a b : ZMod 3, ((univ : Finset (ZMod 3 × ZMod 3)).filter (fun p => p.1 = a ∧ p.2 = b)).card = 1) := by
  decide

end HolonicsResearch.Compression.KeyAndLock
