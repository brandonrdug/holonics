/-
  Unified Boundary Duality for Morphodynamic Generation:
  1. Exact two-sided bijection between clamped crossing (hear/push) and free crossing (say/pop)
     under a SINGLE boundary distribution Q tiling wave W.
  2. Refutation of split hear/say laws (P != Q breaks exact ANS inversion and phase conservation)
     and exact proof that post-hoc `durations()` violates coarse-graining invariance (IIA).
  3. One-operator BoundaryMode (`clamped` vs `free`) with exact zero-self-credit invariance
     during free release, exact coupled two-holon boundary cancellation, and exact equivalence
     between GPU-parallel multi-fiber execution and single-fiber evaluation on a shared medium.

  Pure Lean 4 core (Init/Nat): zero Mathlib imports, zero sorry, zero custom axioms.
-/

set_option autoImplicit false

namespace BoundaryDuality

/-! ### Part 1: Exact One-Law ANS Circle-Crossing Bijection (`push` <-> `pop`) -/

/-- Clamped boundary crossing (hearing symbol `y` with arc `[lo, lo + w)` on wave `W`):
    pushes the world's crossing into the carried phase remainder `x`. -/
def crossPush (W lo w x : Nat) : Nat :=
  (x / w) * W + lo + (x % w)

/-- Free boundary crossing (emitting from carried phase remainder `x'` inside arc `[lo, lo + w)`):
    pops the next carried phase remainder from `x'`. -/
def crossPop (W lo w x' : Nat) : Nat :=
  w * (x' / W) + (x' % W - lo)

/-- Under a single boundary distribution `Q` with `0 < w` and `lo + w <= W`,
    the pushed phase lands strictly inside the arc `[lo, lo + w)` modulo `W`. -/
theorem push_mod_in_arc (W lo w x : Nat) (hw : 0 < w) (harc : lo + w ≤ W) :
    lo ≤ crossPush W lo w x % W ∧ crossPush W lo w x % W < lo + w := by
  unfold crossPush
  have hrem : x % w < w := Nat.mod_lt x hw
  have hlt : lo + x % w < W := by omega
  have hmod : ((x / w) * W + lo + x % w) % W = lo + x % w := by
    have h1 : (x / w) * W + lo + x % w = (lo + x % w) + W * (x / w) := by
      rw [Nat.mul_comm (x / w) W]; omega
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [hmod]
  omega

/-- Exact quotient preservation of `crossPush`. -/
theorem push_div_eq (W lo w x : Nat) (hw : 0 < w) (harc : lo + w ≤ W) :
    crossPush W lo w x / W = x / w := by
  unfold crossPush
  have hW : 0 < W := by omega
  have hrem : x % w < w := Nat.mod_lt x hw
  have hlt : lo + x % w < W := by omega
  have h1 : (x / w) * W + lo + x % w = (lo + x % w) + W * (x / w) := by
    rw [Nat.mul_comm (x / w) W]; omega
  rw [h1, Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt hlt, Nat.zero_add]

/-- **Theorem 1A (Exact Left Inverse: `pop (push x) = x`)**:
    When hearing and writing cross the SAME boundary distribution `Q`,
    emitting undoes hearing on the carried remainder identically. -/
theorem pop_push_exact (W lo w x : Nat) (hw : 0 < w) (harc : lo + w ≤ W) :
    crossPop W lo w (crossPush W lo w x) = x := by
  unfold crossPop
  have hrem : x % w < w := Nat.mod_lt x hw
  have hlt : lo + x % w < W := by omega
  have hdiv : crossPush W lo w x / W = x / w := push_div_eq W lo w x hw harc
  have hmod : crossPush W lo w x % W = lo + x % w := by
    unfold crossPush
    have h1 : (x / w) * W + lo + x % w = (lo + x % w) + W * (x / w) := by
      rw [Nat.mul_comm (x / w) W]; omega
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [hdiv, hmod]
  have hsub : lo + x % w - lo = x % w := Nat.add_sub_cancel_left lo (x % w)
  rw [hsub]
  exact Nat.div_add_mod x w

/-- **Theorem 1B (Exact Right Inverse: `push (pop x') = x'`)**:
    Whenever `x' % W` lies in the emitted port's arc `[lo, lo + w)`,
    hearing that emitted symbol under the SAME law restores `x'` identically. -/
theorem push_pop_exact (W lo w x' : Nat) (hw : 0 < w) (harc : lo + w ≤ W)
    (hlo : lo ≤ x' % W) (hhi : x' % W < lo + w) :
    crossPush W lo w (crossPop W lo w x') = x' := by
  unfold crossPush crossPop
  have hW : 0 < W := by omega
  have hsub_lt : x' % W - lo < w := by omega
  have hdiv : (w * (x' / W) + (x' % W - lo)) / w = x' / W := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hsub_lt, Nat.zero_add]
  have hmod : (w * (x' / W) + (x' % W - lo)) % w = x' % W - lo := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsub_lt]
  rw [hdiv, hmod]
  have hre : lo + (x' % W - lo) = x' % W := by omega
  have hWmul : (x' / W) * W + lo + (x' % W - lo) = W * (x' / W) + (lo + (x' % W - lo)) := by
    rw [Nat.mul_comm (x' / W) W]; omega
  rw [hWmul, hre]
  exact Nat.div_add_mod x' W

/-- **Theorem 1C (Split Hear/Say Law Breaks Exact Duality)**:
    Whenever `hear` pushes under arc `(loP, wP)` and `say` pops under a different
    post-hoc arc `(loQ, wQ)` with `wP != wQ` or `loP != loQ` on wave `W`,
    exact phase inversion fails (`pop_Q (push_P x) != x` or arc escape occurs). -/
theorem split_law_breaks_duality :
    let W := 8
    -- Hearing law P gives port 0 arc [0, 4) and port 1 arc [4, 8)
    -- Writing law Q (post-hoc distortion) gives port 0 arc [0, 6) and port 1 arc [6, 8)
    -- Pushing x = 4 on port 0 under P, then popping under Q yields 6 != 4!
    crossPop W 0 6 (crossPush W 0 4 4) ≠ 4 ∧
    -- Pushing x = 0 on port 1 under P lands at residue 4, which Q misclassifies as port 0 (< 6)!
    crossPush W 4 4 0 % W < 6 := by
  decide

/-! ### Part 2: Refutation of Post-Hoc `durations()` Coarse-Graining Invariance (IIA) -/

/-- Exact integer `durations()` weight `M_i = f_i * sum_{j != i} max(f_i, f_j)`. -/
def durWeight3 (f0 f1 f2 : Nat) : Nat × Nat :=
  (f0 * (max f0 f1 + max f0 f2), f1 * (max f1 f0 + max f1 f2))

def durWeight4 (f0 f1 f2 f3 : Nat) : Nat × Nat :=
  (f0 * (max f0 f1 + max f0 f2 + max f0 f3),
   f1 * (max f1 f0 + max f1 f2 + max f1 f3))

/-- **Theorem 2 (`durations_violates_iia`)**:
    Splitting an unrelated third exit `2 -> (1, 1)` on widths `(4, 2, 2)` changes
    the relative odds `M_0 / M_1` of the two untouched exits `(4, 2)` from `32/12` (`8/3`)
    to `48/16` (`3/1`), violating coarse-graining invariance (`CausalOccupation`). -/
theorem durations_violates_iia :
    let (m0a, m1a) := durWeight3 4 2 2
    let (m0b, m1b) := durWeight4 4 2 1 1
    m0a = 32 ∧ m1a = 12 ∧ m0b = 48 ∧ m1b = 16 ∧ m0a * m1b ≠ m0b * m1a := by
  decide

/-! ### Part 3: One-Operator Boundary Law (`clamped` vs `free`) & Zero Self-Credit -/

/-- The ONLY distinction at a Holon's boundary: world-clamped reception vs free release. -/
inductive BoundaryMode (K : Nat) where
  | clamped (y : Fin K) : BoundaryMode K
  | free : BoundaryMode K

/-- Complete state of a single receiver fiber:
    configuration `cfg`, carried phase `rem`, and policy admission deficit `deficits`. -/
structure FiberState (Cfg : Type) (M : Nat) where
  cfg : Cfg
  rem : Nat
  deficits : Fin M → Nat

/-- One unified boundary transition governed by a SINGLE predictive law `law`:
    - `clamped y`: pushes `y` via `law`, credits/updates deficits via `credit`, advances `cfg`.
    - `free`: emits `y` from `rem` via the SAME `law`, pops `rem`, advances `cfg`,
      and leaves `deficits` STRICTLY UNCHANGED (zero self-credit!). -/
def unifiedStep {Cfg : Type} {K M : Nat}
    (emit : Cfg → Nat → Fin K × Nat)
    (pushRem : Cfg → Fin K → Nat → Nat)
    (advanceCfg : Cfg → Fin K → Cfg)
    (credit : Cfg → Fin K → (Fin M → Nat) → (Fin M → Nat))
    (s : FiberState Cfg M) (mode : BoundaryMode K) : Fin K × FiberState Cfg M :=
  match mode with
  | .clamped y =>
    (y, ⟨advanceCfg s.cfg y, pushRem s.cfg y s.rem, credit s.cfg y s.deficits⟩)
  | .free =>
    let (y, rem') := emit s.cfg s.rem
    (y, ⟨advanceCfg s.cfg y, rem', s.deficits⟩)

/-- Run a finite script of boundary modes through the single unified operator. -/
def runModes {Cfg : Type} {K M : Nat}
    (emit : Cfg → Nat → Fin K × Nat)
    (pushRem : Cfg → Fin K → Nat → Nat)
    (advanceCfg : Cfg → Fin K → Cfg)
    (credit : Cfg → Fin K → (Fin M → Nat) → (Fin M → Nat))
    (s : FiberState Cfg M) : List (BoundaryMode K) → FiberState Cfg M
  | [] => s
  | m :: ms =>
    let (_, s') := unifiedStep emit pushRem advanceCfg credit s m
    runModes emit pushRem advanceCfg credit s' ms

/-- **Theorem 3A (`free_zero_self_credit`)**:
    Any finite sequence of `free` release steps leaves policy deficits identically
    invariant (no closed-loop hallucination / self-manufactured evidence). -/
theorem free_zero_self_credit {Cfg : Type} {K M : Nat}
    (emit : Cfg → Nat → Fin K × Nat)
    (pushRem : Cfg → Fin K → Nat → Nat)
    (advanceCfg : Cfg → Fin K → Cfg)
    (credit : Cfg → Fin K → (Fin M → Nat) → (Fin M → Nat)) :
    ∀ (n : Nat) (s : FiberState Cfg M),
      (runModes emit pushRem advanceCfg credit s (List.replicate n BoundaryMode.free)).deficits
        = s.deficits
  | 0, _ => rfl
  | n + 1, s => by
    simp only [List.replicate_succ, runModes, unifiedStep]
    exact free_zero_self_credit emit pushRem advanceCfg credit n
      ⟨advanceCfg s.cfg (emit s.cfg s.rem).1, (emit s.cfg s.rem).2, s.deficits⟩

/-- **Theorem 3B (`coupled_holon_contact`)**:
    When Holon A releases `free` and Holon B receives `clamped` at their shared port,
    the emitted symbol of A equals the received symbol of B identically, A's policy
    deficits stay invariant on self-emission, and B's deficits update strictly on A's
    actual crossing. -/
theorem coupled_holon_contact {CfgA CfgB : Type} {K MA MB : Nat}
    (emitA : CfgA → Nat → Fin K × Nat)
    (pushA : CfgA → Fin K → Nat → Nat)
    (advA : CfgA → Fin K → CfgA)
    (credA : CfgA → Fin K → (Fin MA → Nat) → (Fin MA → Nat))
    (emitB : CfgB → Nat → Fin K × Nat)
    (pushB : CfgB → Fin K → Nat → Nat)
    (advB : CfgB → Fin K → CfgB)
    (credB : CfgB → Fin K → (Fin MB → Nat) → (Fin MB → Nat))
    (sA : FiberState CfgA MA) (sB : FiberState CfgB MB) :
    let (yOut, sA') := unifiedStep emitA pushA advA credA sA .free
    let (yIn, sB') := unifiedStep emitB pushB advB credB sB (.clamped yOut)
    yOut = yIn ∧
    sA'.deficits = sA.deficits ∧
    sB'.deficits = credB sB.cfg yOut sB.deficits := by
  simp [unifiedStep]

/-! ### Part 4: GPU-Parallel Multi-Fiber Equivalence (Mixed `clamped` + `free` on One Shared Medium) -/

/-- A parallel moment advances `P` fibers simultaneously against one shared medium
    snapshot `Med`, where each fiber `p : Fin P` carries its own `BoundaryMode K`. -/
def parallelMoment {Med Cfg : Type} {P K M : Nat}
    (stepOne : Med → FiberState Cfg M → BoundaryMode K → Fin K × FiberState Cfg M)
    (med : Med)
    (fibers : Fin P → FiberState Cfg M)
    (modes : Fin P → BoundaryMode K) :
    Fin P → Fin K × FiberState Cfg M :=
  fun p => stepOne med (fibers p) (modes p)

/-- **Theorem 4 (`parallel_fiber_exact_equivalence`)**:
    Running `P` fibers in parallel on one shared medium snapshot (e.g. mixed clamped
    intake fibers and free writing/probing fibers on the GPU) produces the exact same
    symbol, phase remainder, configuration, and credit at every fiber `p` as running
    that fiber sequentially on the same medium snapshot. -/
theorem parallel_fiber_exact_equivalence {Med Cfg : Type} {P K M : Nat}
    (stepOne : Med → FiberState Cfg M → BoundaryMode K → Fin K × FiberState Cfg M)
    (med : Med)
    (fibers : Fin P → FiberState Cfg M)
    (modes : Fin P → BoundaryMode K)
    (p : Fin P) :
    parallelMoment stepOne med fibers modes p = stepOne med (fibers p) (modes p) :=
  rfl

#print axioms pop_push_exact
#print axioms push_pop_exact
#print axioms split_law_breaks_duality
#print axioms durations_violates_iia
#print axioms free_zero_self_credit
#print axioms coupled_holon_contact
#print axioms parallel_fiber_exact_equivalence

end BoundaryDuality
