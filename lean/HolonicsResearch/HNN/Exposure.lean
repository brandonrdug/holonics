import Mathlib.Data.Nat.Size
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# A price for a previously invisible distinction

Two receivers quote binary outcomes *before* a crossing. One may use
information that the other forgets. Widening an address or replacing a
historical rate is allowed only after an interval of comparative success.

A run of the comparison in `warrant_step` starts with a unit stake. The
mantissa is rounded down when it is renormalised. This module proves the
one-step inequality of that exact rounding rule and its consequence on a
binary history tree. All rates may depend on the previous outcomes. The
mass bound is relative to the incumbent's own law. It is not a claim that
the environment follows that law.

The next observation is about finite words. A paired word can carry a
relation which is invisible in every pair of marginal word counts.
-/

namespace Holonics.Exposure

/-- The unnormalised value of the register. The unit is 2^H. -/
def value (m e : ℕ) : ℕ := m * 2^e

/-- The quotient released by the C step, then the places below the next
mantissa. The exponent condition excludes the reset on a loss. -/
theorem release_le (H m e p q s k : ℕ) (h : k + H = e + s) :
    p * value ((m * 2^H * q / p) / 2^s) k ≤ q * value m e := by
  let x := m * 2^H * q / p
  have h₁ : x / 2^s * 2^s ≤ x := Nat.div_mul_le_self _ _
  have h₂ : x * p ≤ m * 2^H * q := Nat.div_mul_le_self _ _
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^H)
  unfold value
  calc
    _ = p * (x / 2^s) * 2^(k+H) := by dsimp [x]; ring
    _ = x / 2^s * 2^s * p * 2^e := by rw [h]; ring
    _ ≤ x * p * 2^e := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₁)
    _ ≤ (m * 2^H * q) * 2^e := Nat.mul_le_mul_right _ h₂
    _ = _ := by ring

/-- Either outcome may amplify the challenger. Their cost weighted by
the original forecast cannot exceed the stake before the observation. -/
theorem one_step {u p q w hit miss : ℕ} (hq : q ≤ u)
    (h : p * hit ≤ q * w) (m : (u-p) * miss ≤ (u-q) * w) :
    p * hit + (u-p) * miss ≤ u * w := by
  exact (Nat.add_le_add h m).trans_eq (by rw [← add_mul, Nat.add_sub_of_le hq])

/-- Weighted sum over continuations. Histories are newest first. -/
def tree (u : ℕ) (p f : List Bool → ℕ) : ℕ → List Bool → ℕ
  | 0, x => f x
  | n+1, x => p x * tree u p f n (true::x) + (u-p x) * tree u p f n (false::x)

/-- A retained or frozen stake on a history tree. Freezing on a first
crossing counts that crossing once, regardless of later fluctuations. -/
theorem event_bound {u fee : ℕ} {p w event : List Bool → ℕ}
    (h : ∀ x, p x * w (true::x) + (u-p x) * w (false::x) ≤ u * w x)
    (mark : ∀ x, fee * event x ≤ w x) (n : ℕ) (x : List Bool) :
    fee * tree u p event n x ≤ u^n * w x := by
  induction n generalizing x with
  | zero => simpa [tree] using mark x
  | succ n ih =>
    rw [tree]
    calc
      _ = p x * (fee * tree u p event n (true::x)) +
          (u - p x) * (fee * tree u p event n (false::x)) := by ring
      _ ≤ p x * (u^n * w (true::x)) + (u - p x) * (u^n * w (false::x)) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (ih _)) (Nat.mul_le_mul_left _ (ih _))
      _ = u^n * (p x * w (true::x) + (u-p x) * w (false::x)) := by ring
      _ ≤ u^n * (u * w x) := Nat.mul_le_mul_left _ (h x)
      _ = _ := by ring

/-- The current tick pays at least the address of any start j before it. -/
theorem covers_start {j t : ℕ} (h : j ≤ t) :
    j*(j+1) ≤ 2^(2*t.size) := by
  have h₁ : t < 2^t.size := Nat.size_le.mp le_rfl
  rw [two_mul, pow_add]
  exact Nat.mul_le_mul (by omega) (by omega)

/-- The possible starting positions fit in one initial budget, even if a
new account is attempted at every crossing of this receiver. -/
theorem start_budget (n : ℕ) :
    (∑ j ∈ Finset.range n, (1:ℚ) / ((j+1)*(j+2))) = 1 - 1 / ((n:ℚ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

/-- A quote for a single event is an absolute frequency. Only the
missing part can be offered by a mixture that also includes the old
reader. The division automatically gives zero on a stronger base. -/
def surplus (u w f q : ℕ) : ℕ := (q*w-u*f)/(w-f)

theorem covered {u w f q : ℕ} (h : q*w ≤ u*f) : surplus u w f q = 0 := by
  simp [surplus,Nat.sub_eq_zero_of_le h]

theorem surplus_bound {u w f q : ℕ} (hp : q < u) (h : u*f < q*w) :
    let s := surplus u w f q
    s < u ∧ s*w + (u-s)*f ≤ q*w ∧ q*w < s*w + (u-s)*f + (w-f) := by
  let s := surplus u w f q
  have hf : f < w := by
    by_contra! h'
    exact (not_le.mpr h) (Nat.mul_le_mul hp.le h')
  have hu : s < u := by
    change (q*w-u*f)/(w-f) < u
    rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_sub]
    have : q*w < u*w := Nat.mul_lt_mul_of_pos_right hp (by omega)
    omega
  have eq : s*w+(u-s)*f = u*f + s*(w-f) := by
    rw [Nat.sub_mul, Nat.mul_sub]
    have := Nat.mul_le_mul_right f hu.le
    have := Nat.mul_le_mul_left s hf.le
    omega
  have a : s*(w-f) ≤ q*w-u*f := Nat.div_mul_le_self _ _
  have b : q*w-u*f < (s+1)*(w-f) := by
    rw [Nat.mul_comm (s+1)]
    exact Nat.lt_mul_div_succ (q*w-u*f) (show 0 < w-f by omega)
  rw [Nat.add_mul, one_mul] at b
  exact ⟨hu, by change s*w+(u-s)*f ≤ _; omega, by change _ < s*w+(u-s)*f+_; omega⟩

section
variable {α : Type*}

/-- The answer records agreement at each position. -/
def chord (a b : α → Bool) (i : α) : Bool := a i == b i

theorem reflect_word (a b : α → Bool) : chord a (chord a b) = b := by
  funext i
  simp only [chord]
  cases a i <;> cases b i <;> rfl

/-- Replacing either voice by the agreement pattern is a bijection on
pairs of whole words. Uniform word counts therefore survive projection. -/
def twoVoices (α : Type*) : ((α → Bool) × (α → Bool)) ≃ ((α → Bool) × (α → Bool)) where
  toFun x := (x.1, chord x.1 x.2)
  invFun x := (x.1, chord x.1 x.2)
  left_inv := by rintro ⟨a,b⟩; exact congrArg (Prod.mk a) (reflect_word a b)
  right_inv := by rintro ⟨a,b⟩; exact congrArg (Prod.mk a) (reflect_word a b)

theorem needs_both (i : α) (f : (α → Bool) → Bool) (a : α → Bool) :
    f a ≠ chord a a i ∨ f a ≠ chord a (fun j => !(a j)) i := by
  simp only [chord]
  cases a i <;> cases f a <;> decide

end

#print axioms release_le
#print axioms event_bound
#print axioms start_budget
#print axioms surplus_bound
#print axioms needs_both

/-! ## A held class, its support and its contribution to the lower level -/

namespace Bag

/-- G and N count all and local observations on the same set of
complete stretches. The representation keeps both counts, including
the unreduced ground count in an absent entry. -/
def pair (G N c g : ℕ) : ℕ × ℕ := (c*G+g, (N+1)*g)

theorem absent (G N g : ℕ) : pair G N 0 g = (g,(N+1)*g) := by
  simp [pair]

/-- Summing before forming a ratio also covers the single pool
of symbols outside a path. -/
theorem merge {α : Type*} (s : Finset α) (c g : α → ℕ) (G N : ℕ) :
    pair G N (∑ i ∈ s, c i) (∑ i ∈ s, g i) =
      ((∑ i ∈ s, (pair G N (c i) (g i)).1), (∑ i ∈ s, (pair G N (c i) (g i)).2)) := by
  simp [pair,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]

/-- Ground mass times the local-to-ground ratio has exactly the
original total denominator. -/
theorem balance {α : Type*} (s : Finset α) (c g : α → ℕ) (G N : ℕ)
    (hc : ∑ i ∈ s, c i = N) (hg : ∑ i ∈ s, g i = G) :
    (∑ i ∈ s, (pair G N (c i) (g i)).1) = (N+1)*G := by
  have h := congrArg Prod.fst (merge s c g G N)
  rw [hc,hg] at h
  simpa [pair,add_mul] using h.symm

/-- The gain in the voice is the positive excess over the sum of
the two readings. Its remainder is measured in the same sum. -/
def gain (u a b : ℕ) : ℕ := u * (a-b) / (a+b)

theorem offered (u a b : ℕ) (h : b < a) :
    2*u*a / (a+b) = u + gain u a b := by
  have e : 2*u*a = u*(a-b) + u*(a+b) := by
    rw [Nat.mul_sub]
    have hu := Nat.mul_le_mul_left u (Nat.le_of_lt h)
    rw [mul_add, Nat.mul_assoc 2 u a]
    omega
  unfold gain
  rw [e, Nat.add_mul_div_right _ _ (show 0 < a+b by omega), Nat.add_comm]

theorem bounded (u a b : ℕ) (hu : 0 < u) (hb : 0 < b) :
    gain u a b < u := by
  rw [gain,Nat.div_lt_iff_lt_mul (by omega)]
  exact Nat.mul_lt_mul_of_pos_left (by omega) hu

theorem gain_exact (u a b : ℕ) :
    (a+b)*gain u a b + (u*(a-b))%(a+b) = u*(a-b) :=
  Nat.div_add_mod _ _

#print axioms merge
#print axioms balance
#print axioms offered
#print axioms bounded
#print axioms gain_exact
end Bag
end Holonics.Exposure
