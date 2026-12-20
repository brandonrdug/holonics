import Mathlib.Tactic

/-!
# Preserving the carried choice when an observation changes the widths

The register's low digit locates a port and an ordinal in it. A new
distribution of the same wave can keep all common (port, ordinal) pairs.
Match the surplus tails in order. This attains the largest possible
number of agreements among all bijective placements of the new widths.
No probabilistic assumption on the actual carried remainder is needed
to count the cells, or warranted by that count.
-/

namespace Holonics.PreservedPhase
open Finset
variable {n : ℕ}

abbrev Widths (n : ℕ) := Fin n → ℕ
abbrev Cell (a : Widths n) := (i : Fin n) × Fin (a i)

def splitAt (t a : Widths n) (h : t ≤ a) : Cell a ≃ Cell t ⊕ Cell (a-t) where
  toFun p := if b : p.2.val < t p.1 then .inl ⟨p.1,⟨p.2.val,b⟩⟩
    else .inr ⟨p.1,⟨p.2.val-t p.1,by
      simp only [Pi.sub_apply]
      have := p.2.isLt
      omega⟩⟩
  invFun p := match p with
    | .inl x => ⟨x.1,⟨x.2.val,x.2.isLt.trans_le (h x.1)⟩⟩
    | .inr x => ⟨x.1,⟨t x.1+x.2.val,by
        have b := x.2.isLt
        simp only [Pi.sub_apply] at b
        omega⟩⟩
  left_inv := by
    rintro ⟨i,k⟩
    dsimp
    by_cases e : k.val < t i
    · rw [dif_pos e]
    · rw [dif_neg e]
      simp [Nat.add_sub_of_le (le_of_not_gt e)]
  right_inv := by
    rintro (⟨i,k⟩|⟨i,k⟩)
    · simp [k.isLt]
    · simp

variable {a b : Widths n}

theorem balance (h : ∑ i, a i = ∑ i, b i) (t : Widths n) (ha : t ≤ a) (hb : t ≤ b) :
    ∑ i, (a-t) i = ∑ i, (b-t) i := by
  have f {v : Widths n} (hv : t ≤ v) : (∑ i, (v-t) i) + ∑ i, t i = ∑ i, v i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => Nat.sub_add_cancel (hv i)
  exact Nat.add_right_cancel ((f ha).trans (h.trans (f hb).symm))

/-- The ordinal within the stream of tails is the sum of all earlier
tails and the offset in this tail. Zero width ports are admissible. -/
def matchTails (h : ∑ i, a i = ∑ i, b i) : Cell a ≃ Cell b :=
  finSigmaFinEquiv.trans ((finCongr h).trans finSigmaFinEquiv.symm)

def rank (x : Cell a) := ∑ i : Fin x.1, a (Fin.castLE x.1.2.le i) + x.2

theorem sameRank (h : ∑ i, a i = ∑ i, b i) (x : Cell a) :
    rank (matchTails h x) = rank x := by
  unfold rank
  rw [← finSigmaFinEquiv_apply,← finSigmaFinEquiv_apply]
  simp [matchTails]

def carry (h : ∑ i, a i = ∑ i, b i) : Cell a ≃ Cell b :=
  let t := a ⊓ b
  (splitAt t a inf_le_left).trans
    ((Equiv.sumCongr (Equiv.refl _) (matchTails (balance h t inf_le_left inf_le_right))).trans
      (splitAt t b inf_le_right).symm)

theorem shared (h : ∑ i, a i = ∑ i, b i) (x : Cell a) (hx : x.2.val < b x.1) :
    (carry h x).1 = x.1 ∧ (carry h x).2.val = x.2.val := by
  have H : x.2.val < (a ⊓ b) x.1 := lt_min x.2.isLt hx
  have common : splitAt (a ⊓ b) a inf_le_left x =
      Sum.inl (⟨x.1,⟨x.2.val,H⟩⟩ : Cell (a ⊓ b)) := by
    simp only [splitAt,Equiv.coe_fn_mk,dif_pos H]
  have fixed : carry h x = ⟨x.1,⟨x.2.val,hx⟩⟩ := by
    simp only [carry,Equiv.trans_apply,common]
    rfl
  rw [fixed]
  exact ⟨rfl,rfl⟩

def agreements (f : Cell a ≃ Cell b) :=
  ∑ x : Cell a, if x.1 = (f x).1 then 1 else 0

/-- Even allowing a new ordinal in the same port cannot improve this
number of agreements. Count small sources in the domain, and small
targets in the codomain. -/
theorem bound (f : Cell a ≃ Cell b) : agreements f ≤ ∑ i, min (a i) (b i) := by
  let s (x : Cell a) := if a x.1 ≤ b x.1 then 1 else 0
  let t (x : Cell b) := if b x.1 < a x.1 then 1 else 0
  have count : agreements f ≤ ∑ x : Cell a, (s x + t (f x)) := by
    refine sum_le_sum fun x _ => ?_
    by_cases e : x.1 = (f x).1
    · unfold s t
      rw [if_pos e,e]
      split_ifs <;> omega
    · simp [e]
  rw [sum_add_distrib,Equiv.sum_comp f t,Fintype.sum_sigma,Fintype.sum_sigma,
    ← sum_add_distrib] at count
  refine count.trans_eq (sum_congr rfl fun i _ => ?_)
  rcases le_or_gt (a i) (b i) with e|e
  · simp [s,t,e,not_lt_of_ge e]
  · simp [s,t,not_le_of_gt e,e,min_eq_right e.le]

theorem attained (h : ∑ i, a i = ∑ i, b i) : agreements (carry h) = ∑ i, min (a i) (b i) := by
  let t := a ⊓ b
  let e := splitAt t a inf_le_left
  let g := matchTails (balance h t inf_le_left inf_le_right)
  have kept (x : Cell t) : (e.symm (.inl x)).1 = (carry h (e.symm (.inl x))).1 := by
    change _ = ((splitAt t b inf_le_right).symm
      (Equiv.sumCongr (Equiv.refl _) g (e (e.symm (.inl x))))).1
    rw [e.apply_symm_apply]
    rfl
  have moved (x : Cell (a-t)) : (e.symm (.inr x)).1 ≠ (carry h (e.symm (.inr x))).1 := by
    change _ ≠ ((splitAt t b inf_le_right).symm
      (Equiv.sumCongr (Equiv.refl _) g (e (e.symm (.inr x))))).1
    rw [e.apply_symm_apply]
    change x.1 ≠ (g x).1
    have u := x.2.isLt
    have v := (g x).2.isLt
    simp only [Pi.sub_apply] at u v
    intro c
    have hu : t x.1 < a x.1 := by omega
    have hv : t (g x).1 < b (g x).1 := by omega
    rw [c] at hu
    simp only [t,Pi.inf_apply] at hu hv
    omega
  unfold agreements
  rw [← Equiv.sum_comp e.symm,Fintype.sum_sum_type]
  simp [kept,moved,Fintype.card_sigma,t]

def narrow (q : ℕ) (x : Cell a) := a x.1 * q + x.2.val

/-- A shared ordinal can still lead to a different next remainder.
At positive quotient this happens exactly when the width changed. -/
theorem next (h : ∑ i, a i = ∑ i, b i) (x : Cell a) (hx : x.2.val < b x.1)
    {q : ℕ} (hq : 0 < q) :
    narrow q (carry h x) = narrow q x ↔ b x.1 = a x.1 := by
  obtain ⟨hi,hk⟩ := shared h x hx
  unfold narrow
  rw [hk,hi,Nat.add_right_cancel_iff]
  exact ⟨fun e => Nat.eq_of_mul_eq_mul_right hq e,fun e => by rw [e]⟩

/-- Allowing a different ordinal cannot preserve the next register at
two distinct quotients unless both the width and ordinal coincide. -/
theorem rigid (x : Cell a) (y : Cell b) {q r : ℕ} (ne : q ≠ r) :
    narrow q x = narrow q y ∧ narrow r x = narrow r y ↔
      a x.1 = b y.1 ∧ x.2.val = y.2.val := by
  unfold narrow
  constructor
  · rintro ⟨hq,hr⟩
    have eq : ((a x.1 : ℤ)-b y.1) * ((q : ℤ)-r) = 0 := by
      zify at hq hr
      linarith
    have w : a x.1 = b y.1 := by
      rcases mul_eq_zero.mp eq with e|e <;> omega
    rw [congrArg (· * q) w] at hq
    exact ⟨w,Nat.add_left_cancel hq⟩
  · rintro ⟨w,k⟩
    exact ⟨congrArg₂ (· + ·) (congrArg (· * q) w) k,
           congrArg₂ (· + ·) (congrArg (· * r) w) k⟩

theorem inverse (x : Cell a) (q : ℕ) :
    narrow q x / a x.1 = q ∧ narrow q x % a x.1 = x.2.val := by
  have h := x.2.isLt
  have hp : 0 < a x.1 := by omega
  unfold narrow
  rw [Nat.add_comm,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt h,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  exact ⟨rfl,rfl⟩

#print axioms sameRank
#print axioms bound
#print axioms attained
#print axioms next
#print axioms rigid
#print axioms inverse
end Holonics.PreservedPhase
