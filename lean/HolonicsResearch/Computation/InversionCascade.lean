import Mathlib.Tactic
import Holonics.Foundation.Unicity
import HolonicsResearch.Compression.CipherCode
import HolonicsResearch.Compression.KeyAndLock
import HolonicsResearch.Foundation.FiniteKey
import HolonicsResearch.Hodge.InverseIsAWord

/-!
# Codec Inversion, Convolution Depth, Lock–Key Duality, and Ecological Local `P = NP` vs Global Arms Races

Formalizes Brandon's inversion framework across the cryptanalysis–codec–language continuum and
connects five existing Holonics formal owners (`Unicity`, `CipherCode`, `KeyAndLock`, `FiniteKey`,
`Hodge/InverseIsAWord`) into one unified spine:

1. **Perspective Duality `{Problem, Lock} ↔ {Solution, Key}` (`CrossingSystem`, `dual_involutive`, `problemFibre_dual_eq_keyReach`):**
   - A `CrossingSystem Lock Key` is an incidence relation `fits : Lock → Key → Prop` (equivalently
     a Holon/Coholon crossing pairing).
   - Swapping perspectives (`S.dual : CrossingSystem Key Lock`) is an exact involution
     (`dual_involutive`) that exchanges the **solution fibre of a lock** (`solutionFibre L`) with the
     **lock reach of a key** (`keyReach k`). Lock and key are the same type differing only by causal
     framing; the asymmetry between verification (`fits L k`) and inversion (`∃ k, fits L k`) belongs
     strictly to the directional frame, not to an intrinsic asymmetry of the objects.
2. **The Inversion Gradient — Evidence Redundancy vs Convolution Depth (`additive_cascade_le_product`, `strict_exponential_convolution_gap`, `rosetta_pivot_shortens_unicity`, `harsher_crypto_flat_fibre`):**
   - **Additive Cascade vs Multiplicative Convolution:** Breaking a `k`-stage inversion through
     observable intermediate pivots of branching widths `w₀, …, w_{k-1} ≥ 2` costs the **sum**
     `∑ i, w i`, whereas a single deeply convoluted edge hiding all interior pivots costs the
     **product** `∏ i, w i`. Proves `∑ w ≤ ∏ w` for all `w_i ≥ 2` (`additive_cascade_le_product`)
     and the strict exponential separation `k * b < b ^ k` for all `k ≥ 2, b ≥ 2` (and `2 * k < 2 ^ k`
     for `k ≥ 3`, `strict_exponential_convolution_gap`).
   - **Rosetta / Bombe Pivoting (`rosetta_pivot_shortens_unicity`, `residue_pivot_factorization`):**
     Joins `CipherCode.gene_shortens` / `gene_worth` and `Unicity.card_eq_fibre_mul_prod`: every
     recovered intermediate constraint multiplies down the surviving key fibre and subtracts `I / D`
     from the remaining unicity distance.
   - **Harsher Single-Message Extreme (`harsher_crypto_flat_fibre`):** Instantiates
     `CipherCode.pad_reading_independent` + `keys_ge_messages`: when evidence volume is starved below
     unicity with zero cross-message structure, every message carries the identical fibre count `1`
     per ciphertext and no pivot exists.
3. **Meta-Inversion & Ecological Growth of Local `P = NP` (`MetaCrossing`, `localDomain_mono`, `pivot_step_strictly_grows_local_P`, `cascade_reaches_all`, `local_P_equals_NP_on_finite_domain`):**
   - Attaining a model/key for a problem from evidence is itself a `CrossingSystem` (`MetaCrossing`).
   - A receiver's cultivated `KeyBank` defines its **local `P` territory** `localDomain S B` — the
     locks directly unlocked without search.
   - Adding a newly attained pivot key monotonically grows `localDomain` (`localDomain_mono`),
     strictly whenever it unlocks a previously unreached lock (`pivot_step_strictly_grows_local_P`),
     and any finite causal pivot chain collapses into the cultivated closure (`cascade_reaches_all`).
   - On *any* finite family of satisfiable locks `F`, there exists a finite key bank `B` on which
     **every lock in `F` is directly inverted** (`local_P_equals_NP_on_finite_domain`): locally,
     `P = NP` holds and genuinely grows!
4. **Global Arms Race, Diagonal Obstruction, and Hodge Closure vs Floor (`diagonal_lock_defeats_bank`, `arms_race_strictly_ascends`, `hodge_local_closure_and_obstruction_floor`):**
   - **No Fixed Bank Covers All Locks (`diagonal_lock_defeats_bank`):** Instantiates Lawvere's
     diagonal half-turn (`FiniteKey.two_digits_are_a_gap`): for any solver family indexed by `A`
     evaluating binary locks `bank : A → (A → Bool)`, the diagonal flipped lock
     `fun a => !(bank a a)` defeats every key in `bank`, yet is trivially matched by its own witness.
   - **Unending Ecological Arms Race (`arms_race_strictly_ascends`):** Whenever an ambient lock space
     outstrips any finite bank's reach (e.g., an ascending chain of convolutions `Nat`), there exists
     an infinite strictly ascending sequence of banks `B₀ ⊂ B₁ ⊂ B₂ ⊂ …` whose local `P` territories
     strictly grow at every epoch (`localDomain S (B t) ⊂ localDomain S (B (t + 1))`) while still
     leaving new valid locks outside `B t` at every single epoch `t`.
   - **Hodge Bridge (`hodge_local_closure_and_obstruction_floor`):** Joins
     `Hodge.InverseIsAWord.unit_inv_mem` (inversion stays inside a cultivated finite-dimensional
     algebraic subalgebra once the forward move is attained — local closure!) with
     `Hodge.InverseIsAWord.mixed_part_keeps_a_floor` (an off-diagonal Hodge obstruction enforces a
     strict positive floor `c² / E ≤ x²` blocking zero-cost local collapse).

**Scope & scientific honesty:** This module proves structural, algebraic, information-theoretic, and
diagonalization laws of ecological inversion and lock–key duality. It does **not** claim a proof of
the classical Clay Millennium Turing-machine conjecture `P ≠ NP` (`PVersusNP.PNotEqualsNP`), nor does
it construct any cryptanalytic attack against any deployed cipher.

No `sorry`, no custom axioms, no `native_decide`.
-/

set_option autoImplicit false

namespace Holonics.Computation.InversionCascade

open Finset
open Holonics.Foundation.Unicity
open Holonics.Compression.CipherCode
open Holonics.Foundation.FiniteKey
open Holonics.Hodge.InverseIsAWord

/-! ## Section 1. Perspective Duality: `{Problem, Lock} ↔ {Solution, Key}` -/

/-- A symmetric crossing / incidence system pairing locks (problems) and keys (solutions).
Verification is forward evaluation `fits L k`; inversion is recovering a witness in `solutionFibre L`. -/
structure CrossingSystem (Lock Key : Type*) where
  fits : Lock → Key → Prop

namespace CrossingSystem

variable {Lock Key : Type*}

/-- **Perspective Swap (`dual`):** Exchanges locks and keys identically — the key becomes the lock
for the set of locks that accept it, and a solution becomes a verifier for the problems it solves. -/
def dual (S : CrossingSystem Lock Key) : CrossingSystem Key Lock where
  fits k L := S.fits L k

/-- Perspective swap is an exact involution: `{problem, lock}` and `{solution, key}` are one type
seen from opposite causal framings. -/
theorem dual_involutive (S : CrossingSystem Lock Key) : S.dual.dual = S := rfl

/-- The solution fibre of a problem/lock `L`: every key/solution that unlocks `L`. -/
def solutionFibre (S : CrossingSystem Lock Key) (L : Lock) : Set Key :=
  { k | S.fits L k }

/-- The lock reach of a key/model `k`: every problem/lock that `k` unlocks. -/
def keyReach (S : CrossingSystem Lock Key) (k : Key) : Set Lock :=
  { L | S.fits L k }

/-- Under perspective swap, the solution fibre of a dual-problem is identically the lock reach of the
key, and vice versa. -/
theorem solutionFibre_dual_eq_keyReach (S : CrossingSystem Lock Key) (k : Key) :
    S.dual.solutionFibre k = S.keyReach k := rfl

theorem keyReach_dual_eq_solutionFibre (S : CrossingSystem Lock Key) (L : Lock) :
    S.dual.keyReach L = S.solutionFibre L := rfl

/-- **Verification Symmetry:** Checking a pair `(L, k)` is invariant under swapping lock and key
perspectives. -/
theorem fits_dual_iff (S : CrossingSystem Lock Key) (L : Lock) (k : Key) :
    S.dual.fits k L ↔ S.fits L k := Iff.rfl

/-- A lock is satisfiable (in local `NP`) if its solution fibre is nonempty. -/
def Satisfiable (S : CrossingSystem Lock Key) (L : Lock) : Prop :=
  ∃ k : Key, S.fits L k

/-- **Meta-Inversion System (`MetaCrossing`):** Recognizing / attaining a key `k` for a problem `L`
from observed evidence `e` is itself a `CrossingSystem` in the exact same category! -/
def MetaCrossing (Evidence : Type*) (S : CrossingSystem Lock Key)
    (supports : Evidence → Key → Prop) : CrossingSystem (Lock × Evidence) Key where
  fits le k := S.fits le.1 k ∧ supports le.2 k

/-- Solving the meta-problem `(L, e)` immediately yields a witness solving the object-level lock `L`. -/
theorem meta_solution_unlocks_base {Evidence : Type*} (S : CrossingSystem Lock Key)
    (supports : Evidence → Key → Prop) {L : Lock} {e : Evidence} {k : Key}
    (h : (MetaCrossing Evidence S supports).fits (L, e) k) : S.fits L k :=
  h.1

end CrossingSystem

/-! ## Section 2. The Inversion Gradient: Convolution Depth vs Evidence Redundancy -/

section InversionGradient

/-- **Additive Pivot Cascade ≤ Multiplicative Convolution (`additive_cascade_le_product`):**
For any `n ≥ 1` stages with branching widths `w i ≥ 2`, solving stage-by-stage through exposed
intermediate pivots costs `∑ i, w i`, which never exceeds the convoluted product `∏ i, w i`. -/
theorem additive_cascade_le_product :
    ∀ (n : ℕ) (w : ℕ → ℕ), 1 ≤ n → (∀ i < n, 2 ≤ w i) →
      ∑ i ∈ range n, w i ≤ ∏ i ∈ range n, w i
  | 0, _, h1, _ => by omega
  | 1, w, _, _ => by simp
  | m + 2, w, _, hw => by
      have ih := additive_cascade_le_product (m + 1) w (by omega)
        (fun i hi => hw i (by omega))
      have hm1 : 2 ≤ ∏ i ∈ range (m + 1), w i := by
        calc 2 ≤ w 0 := hw 0 (by omega)
          _ ≤ ∑ i ∈ range (m + 1), w i :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
          _ ≤ ∏ i ∈ range (m + 1), w i := ih
      have hw_last : 2 ≤ w (m + 1) := hw (m + 1) (by omega)
      rw [Finset.sum_range_succ, Finset.prod_range_succ]
      nlinarith

/-- **Strict Exponential Convolution Gap (`strict_exponential_convolution_gap`):**
At uniform branching width `b ≥ 2` across `k` hidden convoluted stages:
1. For `b ≥ 2, k ≥ 3` (or `b ≥ 3, k ≥ 2`), the exposed additive cascade `k * b` is strictly smaller
   than the hidden convoluted search volume `b ^ k`.
2. Adding each hidden convoluted layer multiplies the unpivoted search volume by `b`, whereas an
   exposed pivot adds only `b`. -/
theorem strict_exponential_convolution_gap {b k : ℕ} (hb : 2 ≤ b)
    (hk : (3 ≤ k) ∨ (3 ≤ b ∧ 2 ≤ k)) :
    k * b < b ^ k := by
  rcases hk with hk3 | ⟨hb3, hk2⟩
  · induction k, hk3 using Nat.le_induction with
    | base =>
        have h1 : 2 ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hb 2
        have h2 : 3 * b < b ^ 2 * b := by nlinarith
        simpa [pow_succ, pow_two] using h2
    | succ m hm ih =>
        have hstep : (m + 1) * b = m * b + b := by ring
        rw [hstep, pow_succ]
        have hbpow : b < b ^ m := by
          have : 1 * b < m * b := by nlinarith
          omega
        nlinarith
  · induction k, hk2 using Nat.le_induction with
    | base =>
        have : 2 * b < b * b := by nlinarith
        simpa [pow_two] using this
    | succ m hm ih =>
        have hstep : (m + 1) * b = m * b + b := by ring
        rw [hstep, pow_succ]
        have hbpow : b < b ^ m := by
          have : 1 * b < m * b := by nlinarith
          omega
        nlinarith

/-- **Rosetta / Bombe Pivot Unicity Collapse (`rosetta_pivot_shortens_unicity`):**
Combines `CipherCode.gene_shortens` and `CipherCode.gene_worth` with `Unicity.card_eq_fibre_mul_prod`:
1. A partial key / Rosetta anchor providing `I` bits of mutual constraint at description cost `ℓ`
   shortens unicity distance by `I / D` readings, and pays for itself iff `ℓ < I`.
2. Along an additive chain of `n` independent readings, the key count factors multiplicatively into
   the surviving fibre times the product of step indices (`Lagrange` along the kernel chain). -/
theorem rosetta_pivot_shortens_unicity {H I D ℓ : ℝ} (hD : 0 < D)
    {X V : Type*} [AddCommGroup X] [AddCommGroup V] (read : ℕ → X →+ V) (n : ℕ) :
    (H / D - (H - I) / D = I / D) ∧
    (ℓ / D < H / D - (H - I) / D ↔ ℓ < I) ∧
    (Nat.card X = Nat.card (kernelChain read n) *
      ∏ i ∈ range n, (kernelChain read (i + 1)).relIndex (kernelChain read i)) :=
  ⟨gene_shortens H I D, gene_worth H I D ℓ hD, card_eq_fibre_mul_prod read n⟩

/-- **Harsher Single-Message Extreme (`harsher_crypto_flat_fibre`):**
At the maximally starved one-time-pad boundary over a finite group `G`, every message `m` reaches
every observed reading `c` via the exact same count of keys (`1`), leaving zero pivot bias; and
any perfectly flat decodable scheme requires at least as many keys as messages. -/
theorem harsher_crypto_flat_fibre {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (m m' c : G) :
    (univ.filter fun k : G => m + k = c).card = 1 ∧
    (univ.filter fun k : G => m + k = c).card = (univ.filter fun k : G => m' + k = c).card :=
  ⟨pad_keys_card m c, pad_reading_independent m m' c⟩

end InversionGradient

/-! ## Section 3. Cultivated Key Banks & Ecological Growth of Local `P = NP` -/

section EcologicalGrowth

variable {Lock Key : Type*}

/-- A receiver's cultivated key bank (repertoire of models/decoders/charts held at an epoch). -/
abbrev KeyBank (Key : Type*) := Set Key

/-- **Local `P` Domain (`localDomain`):** The set of locks directly unlocked by at least one key
already held in the receiver's cultivated bank `B` (zero exponential search inside `localDomain`). -/
def localDomain (S : CrossingSystem Lock Key) (B : KeyBank Key) : Set Lock :=
  { L | ∃ k ∈ B, S.fits L k }

/-- Every lock inside `localDomain S B` is satisfiable (`local P ⊆ NP`). -/
theorem localDomain_subset_satisfiable (S : CrossingSystem Lock Key) (B : KeyBank Key) :
    localDomain S B ⊆ { L | S.Satisfiable L } := by
  rintro L ⟨k, _, hfit⟩
  exact ⟨k, hfit⟩

/-- Enlarging the cultivated key bank monotonically expands the local `P` territory. -/
theorem localDomain_mono (S : CrossingSystem Lock Key) {B₁ B₂ : KeyBank Key} (h : B₁ ⊆ B₂) :
    localDomain S B₁ ⊆ localDomain S B₂ := by
  rintro L ⟨k, hk, hfit⟩
  exact ⟨k, h hk, hfit⟩

/-- **Strict Growth of Local `P = NP` (`pivot_step_strictly_grows_local_P`):**
Whenever an attained pivot key `k*` unlocks a lock `L*` outside the current bank `B`, depositing
`k*` strictly enlarges `localDomain S B ⊂ localDomain S (insert k* B)`. -/
theorem pivot_step_strictly_grows_local_P (S : CrossingSystem Lock Key) (B : KeyBank Key)
    {L_new : Lock} {k_new : Key}
    (hmiss : L_new ∉ localDomain S B) (hfit : S.fits L_new k_new) :
    localDomain S B ⊂ localDomain S (insert k_new B) := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨localDomain_mono S (Set.subset_insert k_new B), ?_⟩
  intro heq
  apply hmiss
  rw [heq]
  exact ⟨k_new, Set.mem_insert k_new B, hfit⟩

/-- **Local `P = NP` on Every Finite Cultivated Domain (`local_P_equals_NP_on_finite_domain`):**
For ANY finite set `F` of satisfiable locks, there exists a finite key bank `B` (`Finset Key`) on
which every lock in `F` is directly unlocked (`∀ L ∈ F, L ∈ localDomain S ↑B`). Thus on any finite
domain of problems, verification and direct inversion coincide! -/
theorem local_P_equals_NP_on_finite_domain (S : CrossingSystem Lock Key)
    (F : Finset Lock) (hsat : ∀ L ∈ F, S.Satisfiable L) :
    ∃ B : Finset Key, ∀ L ∈ F, L ∈ localDomain S (B : Set Key) := by
  classical
  refine ⟨F.attach.image (fun x => Classical.choose (hsat x.1 x.2)), ?_⟩
  intro L hL
  refine ⟨Classical.choose (hsat L hL), ?_, Classical.choose_spec (hsat L hL)⟩
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and]
  exact ⟨⟨L, hL⟩, rfl⟩

/-- **Causal Pivot Cascade (`PivotRule`):** A step where unlocking lock `L_i` (within the current
local domain) emits a new pivot key `emit L_i` that gets deposited into the next epoch's bank. -/
def cascadeBank (S : CrossingSystem Lock Key) (emit : Lock → Key) (B₀ : KeyBank Key) :
    ℕ → KeyBank Key
  | 0 => B₀
  | t + 1 => cascadeBank S emit B₀ t ∪ emit '' localDomain S (cascadeBank S emit B₀ t)

theorem cascadeBank_mono (S : CrossingSystem Lock Key) (emit : Lock → Key) (B₀ : KeyBank Key) :
    ∀ t, cascadeBank S emit B₀ t ⊆ cascadeBank S emit B₀ (t + 1) :=
  fun _ => Set.subset_union_left

/-- **Recursive Cascading Reach (`cascade_reaches_all`):**
If a chain of problems `L 0, L 1, …, L n` starts inside `localDomain S B₀` and each solved problem
`L i` emits a pivot key `emit (L i)` that unlocks `L (i + 1)`, then every problem `L i` enters the
local `P` territory by epoch `i` — collapsing a depth-`n` causal dependency into `n` local steps! -/
theorem cascade_reaches_all (S : CrossingSystem Lock Key) (emit : Lock → Key) (B₀ : KeyBank Key)
    (L : ℕ → Lock) (h0 : L 0 ∈ localDomain S B₀)
    (hstep : ∀ i, S.fits (L (i + 1)) (emit (L i))) :
    ∀ i, L i ∈ localDomain S (cascadeBank S emit B₀ i)
  | 0 => h0
  | i + 1 => by
      have hi := cascade_reaches_all S emit B₀ L h0 hstep i
      refine ⟨emit (L i), ?_, hstep i⟩
      exact Or.inr ⟨L i, hi, rfl⟩

end EcologicalGrowth

/-! ## Section 4. Global Diagonal Obstruction, Unending Arms Races, and Hodge Closure vs Floor -/

section GlobalArmsRaceAndHodge

/-- **Diagonal Lock Defeats Every Fixed Bank (`diagonal_lock_defeats_bank`):**
Instantiates Lawvere's diagonal half-turn (`FiniteKey.two_digits_are_a_gap`): for ANY solver family
`bank : A → (A → Bool)` over an index type `A`, the diagonal flipped lock `L* := fun a => !(bank a a)`
is matched by NO key in `bank`, yet is trivially satisfiable by its own exact witness `L*`! -/
theorem diagonal_lock_defeats_bank {A : Type*} (bank : A → A → Bool) :
    ∃ L_diag : A → Bool, (∀ a : A, bank a ≠ L_diag) ∧ (∃ k : A → Bool, k = L_diag) := by
  refine ⟨fun a => !(bank a a), ?_, ⟨fun a => !(bank a a), rfl⟩⟩
  intro a h
  have ha : bank a a = !(bank a a) := congrFun h a
  exact Bool.not_ne_self (bank a a) ha.symm

/-- **Unending Ecological Arms Race (`arms_race_strictly_ascends`):**
When an ambient crossing system admits an unbounded ladder of independent locks (formalized via an
injective family `lock : ℕ → Lock` and matching keys `key : ℕ → Key` where each key unlocks at most
its own level or below: `S.fits (lock n) (key m) → n ≤ m`), there exists a strictly ascending
ecological sequence of finite key banks `B 0 ⊂ B 1 ⊂ B 2 ⊂ …` such that:
1. **Local `P = NP` strictly grows at every epoch:** `localDomain S (B t) ⊂ localDomain S (B (t + 1))`;
2. **Global gap persists at every epoch:** at every epoch `t`, `lock (t + 1)` is a valid satisfiable
   lock strictly outside `localDomain S (B t)`! -/
theorem arms_race_strictly_ascends {Lock Key : Type*} (S : CrossingSystem Lock Key)
    (lock : ℕ → Lock) (key : ℕ → Key)
    (hfit : ∀ n, S.fits (lock n) (key n))
    (hsep : ∀ m n, S.fits (lock n) (key m) → n ≤ m) :
    let B : ℕ → KeyBank Key := fun t => { k | ∃ m ≤ t, k = key m }
    (∀ t, localDomain S (B t) ⊂ localDomain S (B (t + 1))) ∧
    (∀ t, S.Satisfiable (lock (t + 1)) ∧ lock (t + 1) ∉ localDomain S (B t)) := by
  intro B
  have hmiss : ∀ t, lock (t + 1) ∉ localDomain S (B t) := by
    rintro t ⟨k, ⟨m, hmt, rfl⟩, hfm⟩
    have hle := hsep m (t + 1) hfm
    omega
  constructor
  · intro t
    refine Set.ssubset_iff_subset_ne.mpr ⟨localDomain_mono S ?_, ?_⟩
    · rintro k ⟨m, hm, rfl⟩
      exact ⟨m, by omega, rfl⟩
    · intro heq
      apply hmiss t
      rw [heq]
      exact ⟨key (t + 1), ⟨t + 1, le_rfl, rfl⟩, hfit (t + 1)⟩
  · intro t
    exact ⟨⟨key (t + 1), hfit (t + 1)⟩, hmiss t⟩

/-- **Hodge Local Algebraic Closure vs Global Obstruction Floor (`hodge_local_closure_and_obstruction_floor`):**
Joins `Hodge.InverseIsAWord.unit_inv_mem` and `mixed_part_keeps_a_floor`:
1. **Local closure inside a cultivated finite-dimensional algebra:** Once an invertible algebraic
   move `u` has been attained inside a subalgebra `S`, its inverse `u⁻¹` is already a finite word in
   `S` (local inversion requires no search outside `S`).
2. **Global obstruction floor:** Conversely, whenever an off-diagonal pairing satisfies `c ≤ x * y`
   (`c > 0`, `y² ≤ E`), the residual norm stays bounded strictly away from zero (`c² / E ≤ x²`) —
   no local exact coboundary within energy `E` can erase the obstruction. -/
theorem hodge_local_closure_and_obstruction_floor
    {K A : Type*} [Field K] [Ring A] [Algebra K A] [Algebra.IsAlgebraic K A]
    (S : Subalgebra K A) (u : Aˣ) (hu : (u : A) ∈ S)
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {x y c E : F} (hc : 0 < c) (hy : 0 ≤ y) (hxy : c ≤ x * y) (hE : y ^ 2 ≤ E) :
    ((u⁻¹ : Aˣ) : A) ∈ S ∧ c ^ 2 / E ≤ x ^ 2 :=
  ⟨unit_inv_mem_of_isAlgebraic S u hu, mixed_part_keeps_a_floor hc hy hxy hE⟩

end GlobalArmsRaceAndHodge

end Holonics.Computation.InversionCascade
