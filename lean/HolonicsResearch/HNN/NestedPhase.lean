import Mathlib.Tactic

/-!
# The cost of carrying a common radix through two decisions

The outer wave has W cells. In an interval of width A the next
decision uses A as its radix. Reading the resulting digit in radix
W instead can alias two different positions in A. For a nontrivial
first subinterval the quotient has exactly A / gcd A W distinguishable
classes. This concerns the complete register before any stack shifts.
-/

namespace Holonics.NestedPhase
variable {W A b : ℕ}

def take (w start n x : ℕ) := n*(x/w) + (x%w - start)
def put (w start n x : ℕ) := w*(x/n) + (start + x%n)

theorem parts {a q r : ℕ} (h : r < a) :
    (a*q+r)/a = q ∧ (a*q+r)%a = r := by
  have pos : 0 < a := by omega
  rw [Nat.add_comm,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt h,Nat.zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  exact ⟨rfl,rfl⟩

theorem bought {x start : ℕ} (lo : start ≤ x%W) (hi : x%W < start+A) :
    put W start A (take W start A x) = x := by
  obtain ⟨q,r⟩ := parts (q := x/W) (show x%W-start < A by omega)
  unfold put take
  rw [q,r, Nat.add_sub_of_le lo,Nat.div_add_mod]

theorem returned {x start : ℕ} (ha : 0 < A) (fits : start+A ≤ W) :
    take W start A (put W start A x) = x := by
  have : start+x%A < W := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt x ha) _) fits
  obtain ⟨q,r⟩ := parts (q := x/A) this
  unfold take put
  rw [q,r,Nat.add_sub_cancel_left,Nat.div_add_mod]

/-- Every proposed inner register really does occur in a single
outer register. This includes quotient zero. -/
theorem image {start z : ℕ} (ha : 0 < A) (fits : start+A ≤ W) (hz : z < A*W) :
    ∃ x < W*W, start ≤ x%W ∧ x%W < start+A ∧ take W start A x = z := by
  refine ⟨put W start A z,?_,?_,?_,returned ha fits⟩
  all_goals
    have r := Nat.mod_lt z ha
    have h := parts (q := z/A) (show start+z%A < W by omega)
    unfold put
  · rw [← Nat.div_lt_iff_lt_mul (show 0 < W by omega),h.1,Nat.div_lt_iff_lt_mul ha,Nat.mul_comm]
    exact hz
  · rw [h.2]; omega
  · rw [h.2]; omega

theorem flatten {x start off : ℕ} (lo : start+off ≤ x%W) (hi : x%W < start+off+b)
    (inside : off+b ≤ A) :
    take A off b (take W start A x) = take W (start+off) b x := by
  obtain ⟨q,r⟩ := parts (q := x/W) (show x%W-start < A by omega)
  simp only [take,q,r,Nat.sub_sub]

theorem expand {x : ℕ} (start off : ℕ) (hb : 0 < b) (inside : off+b ≤ A) :
    put W start A (put A off b x) = put W (start+off) b x := by
  have : off+x%b < A := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt x hb) _) inside
  obtain ⟨q,r⟩ := parts (q := x/b) this
  simp only [put,q,r,add_assoc]

/-- Any two phases of a proper initial interval can be separated by
the same further displacement within one period. -/
theorem witness {x y : ℕ} (hb : 0 < b) (small : b < A) (lt : x < y) (top : y < A) :
    ∃ d < A, ¬ ((x+d)%A < b ↔ (y+d)%A < b) := by
  by_cases e : y < b
  · refine ⟨b-y,by omega,?_⟩
    rw [Nat.mod_eq_of_lt (show x+(b-y)<A by omega), Nat.mod_eq_of_lt (show y+(b-y)<A by omega)]
    omega
  by_cases g : x < b
  · refine ⟨0,by omega,?_⟩
    rw [Nat.add_zero,Nat.add_zero,Nat.mod_eq_of_lt (lt.trans top),Nat.mod_eq_of_lt top]
    omega
  · refine ⟨A-y,by omega,?_⟩
    rw [Nat.mod_eq_of_lt (show x+(A-y)<A by omega),Nat.add_sub_of_le top.le,Nat.mod_self]
    omega

def states (A W : ℕ) := A/A.gcd W

theorem phase (ha : 0 < A) (W u v : ℕ) :
    W*u % A = W*v % A ↔ u % states A W = v % states A W := by
  change Nat.ModEq A (W*u) (W*v) ↔ Nat.ModEq (states A W) u v
  refine ⟨Nat.ModEq.cancel_left_div_gcd ha,fun h => ?_⟩
  have div : A ∣ W*states A W := by
    have h' : A.gcd W * states A W ∣ W * states A W :=
      mul_dvd_mul (Nat.gcd_dvd_right A W) dvd_rfl
    rwa [states,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at h'
  exact (h.mul_left' W).of_dvd div

/-- The reader receives the residue in radix W and some message
about its quotient. Only a single register of range [0,A*W)
is tested, the image of the outer interval in [0,W*W). -/
def Reads {S : Type*} (W A b : ℕ) (message : ℕ → S) :=
  ∃ read : S → ℕ → Prop, ∀ q d, q < A → d < W → (read (message q) d ↔ (W*q+d)%A < b)

theorem sufficient {S : Type*} (message : ℕ → S) (fits : A ≤ W)
    (hb : 0 < b) (small : b < A) :
    Reads W A b message ↔
      ∀ x y, x < A → y < A → message x = message y → x % states A W = y % states A W := by
  have ha := hb.trans small
  constructor
  · rintro ⟨read,h⟩ x y hx hy same
    apply (phase ha W x y).mp
    have indistinguishable (d : ℕ) (hd : d < A) :
        ((W*x%A+d)%A < b ↔ (W*y%A+d)%A < b) := by
      rw [Nat.mod_add_mod,Nat.mod_add_mod,← h _ d hx (hd.trans_le fits),
          ← h _ d hy (hd.trans_le fits),same]
    rcases lt_trichotomy (W*x%A) (W*y%A) with lt|e|gt
    · obtain ⟨d,hd,fail⟩ := witness hb small lt (Nat.mod_lt _ ha)
      exact (fail (indistinguishable d hd)).elim
    · exact e
    · obtain ⟨d,hd,fail⟩ := witness hb small gt (Nat.mod_lt _ ha)
      exact (fail (indistinguishable d hd).symm).elim
  · intro refinePhase
    refine ⟨fun s d => ∃ q, q < A ∧ message q = s ∧ (W*q+d)%A < b,fun q d hq _ => ⟨?_,?_⟩⟩
    · rintro ⟨r,hr,e,h⟩
      have c := (phase ha W r q).mpr (refinePhase r q hr hq e)
      rwa [← Nat.mod_add_mod, c,Nat.mod_add_mod] at h
    · exact fun h => ⟨q,hq,rfl,h⟩

theorem needed {S : Type*} [Fintype S] {message : ℕ → S} (fits : A ≤ W)
    (hb : 0 < b) (small : b < A) (h : Reads W A b message) :
    states A W ≤ Fintype.card S := by
  let f (i : Fin (states A W)) := message i.val
  have hp : Function.Injective f := by
    intro i j e
    have size : states A W ≤ A := Nat.div_le_self _ _
    have a := (sufficient message fits hb small).mp h i j (i.isLt.trans_le size) (j.isLt.trans_le size) e
    rw [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at a
    exact Fin.ext a
  simpa using Fintype.card_le_of_injective _ hp

theorem enough (fits : A ≤ W) (hb : 0 < b) (small : b < A) :
    ∃ f : ℕ → Fin (states A W), Reads W A b f := by
  have ha := hb.trans small
  have hg : 0 < states A W := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ ha)
  refine ⟨fun q => ⟨q % states A W,Nat.mod_lt _ hg⟩,?_⟩
  exact (sufficient _ fits hb small).mpr fun _ _ _ _ h => congrArg Fin.val h

/-- Even when a more general reader needs no extra information,
a single threshold in the outer radix fails on a proper subinterval. -/
theorem no_cut (less : A < W) (hb : 0 < b) (small : b < A) :
    ¬ ∃ c : ℕ, ∀ z : ℕ, (z%W < c ↔ z%A < b) := by
  rintro ⟨c,h⟩
  have x := h b
  have y := h A
  rw [Nat.mod_eq_of_lt (small.trans less),Nat.mod_eq_of_lt small] at x
  rw [Nat.mod_eq_of_lt less,Nat.mod_self] at y
  omega

#print axioms bought
#print axioms returned
#print axioms image
#print axioms flatten
#print axioms expand
#print axioms sufficient
#print axioms needed
#print axioms enough
#print axioms no_cut
end Holonics.NestedPhase
