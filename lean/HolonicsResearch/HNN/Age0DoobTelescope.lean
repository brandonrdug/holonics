/-
  Exact integer Doob h-transform prefix-tree telescoping from age 0 vs age 1,
  first-symbol distortion proof, and two-policy carried mixture zero-splice theorem.
  Pure Lean 4 core (Init/Nat): zero Mathlib imports, zero sorry, zero custom axioms.
-/

namespace Age0DoobTelescope

/-! ### Part 1: Finite Variable-Length Prefix Trie & Exact Conservation -/

def fsum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, g => g 0 + fsum n (fun i => g i.succ)

/-- A finite prefix-free spelling trie over alphabet `Fin A`, carrying positive integer
    target masses at complete word leaves (matching variable-length `Runs` tries). -/
inductive Trie (A : Nat) where
  | leaf (mass : Nat) : Trie A
  | node (kids : Fin A → Trie A) : Trie A

/-- Exact prefix potential `H(p)` = sum of target masses over all leaves extending `p`. -/
def Trie.potential {A : Nat} : Trie A → Nat
  | .leaf m => m
  | .node kids => fsum A (fun a => (kids a).potential)

/-- Exact tree conservation at every internal prefix node. -/
theorem potential_conserves {A : Nat} (kids : Fin A → Trie A) :
    (Trie.node kids).potential = fsum A (fun a => (kids a).potential) :=
  rfl

/-! ### Part 2: Exact Integer Doob h-Transform Telescope from Age 0 -/

/-- Follow a symbol path `p` from `t` starting at `age = 0`:
    collect the numerator product `∏ H(u_{<=t})` and denominator product `∏ H(u_{<t})`
    along with the reached terminal mass `Some m` if `p` terminates at a leaf. -/
def walk {A : Nat} : Trie A → List (Fin A) → Option (Nat × Nat × Nat)
  | .leaf m, [] => some (1, 1, m)
  | .node kids, a :: rest =>
    match walk (kids a) rest with
    | none => none
    | some (num, den, m) =>
      some ((kids a).potential * num, (Trie.node kids).potential * den, m)
  | _, _ => none

/-- **Exact Integer Doob Telescope from Age 0**:
    Along ANY complete leaf path `p` from the root (`age = 0`), the cross-multiplied
    product of step transitions `H(u_{<=t}) / H(u_{<t})` cancels every intermediate
    prefix potential identically, reproducing the exact whole-word target share
    `m / H([])` with ZERO floats and ZERO per-letter double-counting! -/
theorem age0_doob_telescope {A : Nat} : ∀ (t : Trie A) (p : List (Fin A)) (num den m : Nat),
    walk t p = some (num, den, m) →
    num * t.potential = m * den
  | .leaf m', [], num, den, m, h => by
    simp [walk] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [Trie.potential]
  | .leaf _, _ :: _, _, _, _, h => by simp [walk] at h
  | .node _, [], _, _, _, h => by simp [walk] at h
  | .node kids, a :: rest, num, den, m, h => by
    unfold walk at h
    cases hw : walk (kids a) rest with
    | none => rw [hw] at h; cases h
    | some triple =>
      rcases triple with ⟨n', d', m'⟩
      rw [hw] at h
      simp at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have ih := age0_doob_telescope (kids a) rest n' d' m' hw
      calc
        ((kids a).potential * n') * (Trie.node kids).potential
            = (n' * (kids a).potential) * (Trie.node kids).potential := by
                rw [Nat.mul_comm (kids a).potential n']
        _ = (m' * d') * (Trie.node kids).potential := by rw [ih]
        _ = m' * ((Trie.node kids).potential * d') := by
                rw [Nat.mul_assoc, Nat.mul_comm d' (Trie.node kids).potential]

/-! ### Part 3: Age-1 First-Symbol Distortion vs Age-0 Exact Marginal -/

/-- Explicit 4-word lexicon `{00, 01, 10, 11}` with target counts `(3, 3, 1, 1)` (total 8):
    - Starting at **age 0**: first letter gets `6/8`, second letter given `0` gets `3/6`,
      so `00` gets `(6/8)*(3/6) = 3/8` (exact match!).
    - Starting at **age 1** (blind uniform base `1/2` picks first letter `0`, then upper
      conditions on `0` with `3/6`): `00` gets `(1/2)*(3/6) = 1/4 ≠ 3/8`! -/
theorem age0_vs_age1_concrete :
    let q00 := 3; let q01 := 3; let q10 := 1; let q11 := 1
    let Hroot := q00 + q01 + q10 + q11
    let H0 := q00 + q01
    let H1 := q10 + q11
    -- Age 0 recovers exact target share on all 4 words (cross-multiplied):
    (H0 * q00) * Hroot = q00 * (Hroot * H0) ∧
    (H0 * q01) * Hroot = q01 * (Hroot * H0) ∧
    (H1 * q10) * Hroot = q10 * (Hroot * H1) ∧
    (H1 * q11) * Hroot = q11 * (Hroot * H1) ∧
    -- Age 1 with blind uniform first-byte P(0) = 1/2 strictly distorts q00 (1/4 ≠ 3/8):
    (1 * q00) * Hroot ≠ q00 * (2 * H0) := by
  decide

/-- **Universal Age-1 Ceiling Theorem**:
    Whenever the true target word mass `q / Hroot` exceeds the blind lower first-symbol
    probability `p0 / Ptot` (i.e. `p0 * Hroot < q * Ptot`), NO continuation law `c / d ≤ 1`
    applied at `age ≥ 1` can EVER reproduce the target word probability `q / Hroot`! -/
theorem age1_impossible_bound (p0 Ptot c d q Hroot : Nat)
    (hc : c ≤ d) (hd : 0 < d) (hgt : p0 * Hroot < q * Ptot) :
    (p0 * c) * Hroot < q * (Ptot * d) := by
  have h1 : (p0 * c) * Hroot ≤ (p0 * d) * Hroot :=
    Nat.mul_le_mul_right Hroot (Nat.mul_le_mul_left p0 hc)
  have h2 : (p0 * d) * Hroot = (p0 * Hroot) * d := by
    rw [Nat.mul_assoc, Nat.mul_comm d Hroot, ← Nat.mul_assoc]
  have h3 : (p0 * Hroot) * d < (q * Ptot) * d :=
    Nat.mul_lt_mul_of_pos_right hgt hd
  have h4 : (q * Ptot) * d = q * (Ptot * d) := Nat.mul_assoc q Ptot d
  omega

/-! ### Part 4: Two-Policy Carried Integer Mixture from Age 0 (Conservation & Zero-Splice) -/

/-- Exact two-step joint mass numerator under carried integer capitals `(B, A)`:
    step 0 mixes `B * P0 + A * Q0`, updates `(B1, A1) = (B * P0, A * Q0)`,
    step 1 mixes `B1 * P1 + A1 * Q1`.
    The two-step telescoping numerator equals `B * (P0 * P1) + A * (Q0 * Q1)`. -/
def carriedStep1 (B A P0 Q0 P1 Q1 : Nat) : Nat :=
  (B * P0) * P1 + (A * Q0) * Q1

theorem age0_carried_conserves (B A P0 Q0 P1 Q1 : Nat) :
    carriedStep1 B A P0 Q0 P1 Q1 = B * (P0 * P1) + A * (Q0 * Q1) := by
  unfold carriedStep1
  rw [Nat.mul_assoc, Nat.mul_assoc]

/-- **Zero-Splice Theorem from Age 0**:
    Suppose policy P supports only word `00` (`P0(0)=W, P0(1)=0, P1(0|0)=W, P1(1|0)=0`)
    and policy Q supports only word `11` (`Q0(0)=0, Q0(1)=W, Q1(0|1)=0, Q1(1|1)=W`),
    with positive capitals `B > 0, A > 0` and wave `W > 0`.
    1. Starting at `age = 0` with carried `(B, A)` assigns **exact 0** to both splices `01` and `10`.
    2. Resetting capitals `(B, A)` at `age = 1` assigns strictly positive mass to splices! -/
theorem age0_carried_no_splice (B A W : Nat) (hB : 0 < B) (hA : 0 < A) (hW : 0 < W) :
    -- Carried from age 0: splices 01 and 10 have exact 0 mass
    carriedStep1 B A W 0 0 W = 0 ∧
    carriedStep1 B A 0 W W 0 = 0 ∧
    -- Whereas resetting (B, A) at age 1 gives strictly positive splice product:
    0 < (B * W + A * 0) * (B * 0 + A * W) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [carriedStep1]
  · simp [carriedStep1]
  · simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]
    exact Nat.mul_pos (Nat.mul_pos hB hW) (Nat.mul_pos hA hW)

#print axioms potential_conserves
#print axioms age0_doob_telescope
#print axioms age0_vs_age1_concrete
#print axioms age1_impossible_bound
#print axioms age0_carried_conserves
#print axioms age0_carried_no_splice

end Age0DoobTelescope
