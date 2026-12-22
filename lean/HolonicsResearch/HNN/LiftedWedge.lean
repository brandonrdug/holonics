/-
  Lifted spacetime exterior wedge for discrete voice-leading, on unsigned rails.

  Core `Init`/`Nat` only: no Mathlib, no `Int`, no `omega`, no `sorry`, no custom axioms.

  A rail `(up, dn)` stands for the formal difference `up - dn`.
  With `tau` the unit clock direction,
    Omega = (u + tau) /\ (v + tau) = u /\ v + (u - v) /\ tau,
  so Omega has three pitch components (`pitchWedge`) and three clock components (`deltaI`).
-/

namespace VoiceLeading

/-! ## Rails -/

/-- A two-rail number `(up, dn)`. -/
abbrev Rail := Nat × Nat

/-- Equality modulo rail cancellation: `(u1,d1) ~ (u2,d2) <-> u1 + d2 = u2 + d1`. -/
def railEq (a b : Rail) : Prop := a.1 + b.2 = b.1 + a.2

/-- A rail vanishes when its two sides cancel. -/
def railZero (a : Rail) : Prop := a.1 = a.2

/-- The unit rail, used as the clock coordinate of `tau`. -/
def rone : Rail := (1, 0)

/-- Negation swaps the rails. -/
def rneg (a : Rail) : Rail := (a.2, a.1)

/-- Subtraction in two-rail form. -/
def rsub (a b : Rail) : Rail := (a.1 + b.2, b.1 + a.2)

/-- Multiplication in two-rail form. -/
def rmul (a b : Rail) : Rail :=
  (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1)

/-- The 2x2 minor `a * d - b * c` in two-rail form. -/
def minor (a b c d : Rail) : Rail := rsub (rmul a d) (rmul b c)

/-! ## Auxiliary facts about `Nat` -/

theorem nat_rail_trans {a1 a2 b1 b2 c1 c2 : Nat}
    (h1 : a1 + b2 = b1 + a2) (h2 : b1 + c2 = c1 + b2) :
    a1 + c2 = c1 + a2 := by
  have key : (a1 + c2) + (b1 + b2) = (c1 + a2) + (b1 + b2) :=
    calc (a1 + c2) + (b1 + b2)
        = (a1 + b2) + (b1 + c2) := by
          simp only [Nat.add_comm, Nat.add_left_comm]
      _ = (b1 + a2) + (c1 + b2) := by rw [h1, h2]
      _ = (c1 + a2) + (b1 + b2) := by
          simp only [Nat.add_comm, Nat.add_left_comm]
  exact Nat.add_right_cancel key

theorem nat_rail_mul (a1 a2 : Nat) {b1 b2 c1 c2 : Nat}
    (h : b1 + c2 = c1 + b2) :
    (a1 * b1 + a2 * b2) + (a1 * c2 + a2 * c1)
      = (a1 * c1 + a2 * c2) + (a1 * b2 + a2 * b1) :=
  calc (a1 * b1 + a2 * b2) + (a1 * c2 + a2 * c1)
      = a1 * (b1 + c2) + a2 * (c1 + b2) := by
        simp only [Nat.mul_add, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
    _ = a1 * (c1 + b2) + a2 * (b1 + c2) := by rw [h]
    _ = (a1 * c1 + a2 * c2) + (a1 * b2 + a2 * b1) := by
        simp only [Nat.mul_add, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

theorem nat_double_cancel {m n : Nat} (h : m + m = n + n) : m = n := by
  rcases Nat.lt_trichotomy m n with hl | he | hg
  · exact absurd h (Nat.ne_of_lt (Nat.add_lt_add hl hl))
  · exact he
  · exact absurd h.symm (Nat.ne_of_lt (Nat.add_lt_add hg hg))

/-! ## Rail lemmas -/

theorem railEq_refl (a : Rail) : railEq a a := by
  show a.1 + a.2 = a.1 + a.2
  rfl

theorem railEq_symm {a b : Rail} (h : railEq a b) : railEq b a := by
  have h' : a.1 + b.2 = b.1 + a.2 := h
  show b.1 + a.2 = a.1 + b.2
  exact h'.symm

theorem railEq_trans {a b c : Rail} (h1 : railEq a b) (h2 : railEq b c) :
    railEq a c := by
  have h1' : a.1 + b.2 = b.1 + a.2 := h1
  have h2' : b.1 + c.2 = c.1 + b.2 := h2
  show a.1 + c.2 = c.1 + a.2
  exact nat_rail_trans h1' h2'

/-- A difference vanishes exactly when its two arguments agree modulo cancellation. -/
theorem rsub_zero_iff (a b : Rail) : railZero (rsub a b) ↔ railEq a b := Iff.rfl

theorem railZero_of_railEq {a b : Rail} (h : railEq a b) (ha : railZero a) :
    railZero b := by
  have h1 : a.1 + b.2 = b.1 + a.2 := h
  have h2 : a.1 = a.2 := ha
  rw [h2, Nat.add_comm b.1 a.2] at h1
  show b.1 = b.2
  exact Eq.symm (Nat.add_left_cancel h1)

/-- A rail equal to its own negation is zero. -/
theorem railZero_of_eq_neg {a : Rail} (h : railEq a (rneg a)) : railZero a := by
  have h' : a.1 + a.1 = a.2 + a.2 := h
  show a.1 = a.2
  exact nat_double_cancel h'

theorem rmul_congr (a : Rail) {b c : Rail} (h : railEq b c) :
    railEq (rmul a b) (rmul a c) := by
  have h' : b.1 + c.2 = c.1 + b.2 := h
  show (a.1 * b.1 + a.2 * b.2) + (a.1 * c.2 + a.2 * c.1)
      = (a.1 * c.1 + a.2 * c.2) + (a.1 * b.2 + a.2 * b.1)
  exact nat_rail_mul a.1 a.2 h'

theorem rmul_comm (a b : Rail) : rmul a b = rmul b a := by
  show ((a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1) : Rail)
      = (b.1 * a.1 + b.2 * a.2, b.1 * a.2 + b.2 * a.1)
  rw [Nat.mul_comm a.1 b.1, Nat.mul_comm a.2 b.2,
      Nat.mul_comm a.1 b.2, Nat.mul_comm a.2 b.1,
      Nat.add_comm (b.2 * a.1) (b.1 * a.2)]

/-- `a * (-b) = b * (-a)`. -/
theorem rmul_neg_swap (a b : Rail) : rmul a (rneg b) = rmul b (rneg a) := by
  show ((a.1 * b.2 + a.2 * b.1, a.1 * b.1 + a.2 * b.2) : Rail)
      = (b.1 * a.2 + b.2 * a.1, b.1 * a.1 + b.2 * a.2)
  rw [Nat.mul_comm a.1 b.2, Nat.mul_comm a.2 b.1,
      Nat.mul_comm a.1 b.1, Nat.mul_comm a.2 b.2,
      Nat.add_comm (b.2 * a.1) (b.1 * a.2)]

theorem rmul_rone (a : Rail) : rmul a rone = a := by
  cases a with
  | mk x y =>
    show ((x * 1 + y * 0, x * 0 + y * 1) : Rail) = (x, y)
    simp only [Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.zero_add]

theorem rone_rmul (a : Rail) : rmul rone a = a := by
  cases a with
  | mk x y =>
    show ((1 * x + 0 * y, 1 * y + 0 * x) : Rail) = (x, y)
    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero]

/-- A minor against two unit clock coordinates is a plain difference. -/
theorem minor_clock (a c : Rail) : minor a rone c rone = rsub a c := by
  show rsub (rmul a rone) (rmul rone c) = rsub a c
  rw [rmul_rone, rone_rmul]

/-- Minors with equal rows vanish. -/
theorem minor_zero_of_eq {a b c d : Rail} (hac : railEq a c) (hbd : railEq b d) :
    railZero (minor a b c d) := by
  have h1 : railEq (rmul a d) (rmul a b) := rmul_congr a (railEq_symm hbd)
  have h2 : railEq (rmul b a) (rmul b c) := rmul_congr b hac
  rw [rmul_comm b a] at h2
  exact (rsub_zero_iff (rmul a d) (rmul b c)).mpr (railEq_trans h1 h2)

/-- Minors with opposite rows vanish. -/
theorem minor_zero_of_neg {a b c d : Rail}
    (hca : railEq c (rneg a)) (hdb : railEq d (rneg b)) :
    railZero (minor a b c d) := by
  have h1 : railEq (rmul a d) (rmul a (rneg b)) := rmul_congr a hdb
  have h2 : railEq (rmul b (rneg a)) (rmul b c) := rmul_congr b (railEq_symm hca)
  rw [← rmul_neg_swap a b] at h2
  exact (rsub_zero_iff (rmul a d) (rmul b c)).mpr (railEq_trans h1 h2)

/-! ## (1) Pitch steps and the lifted wedge -/

/-- A three-voice pitch step. -/
abbrev Vec3 := Rail × Rail × Rail

/-- Componentwise equality modulo rail cancellation. -/
def vecEq (u v : Vec3) : Prop :=
  railEq u.1 v.1 ∧ railEq u.2.1 v.2.1 ∧ railEq u.2.2 v.2.2

/-- All components vanish; for a pitch step, this means the motion is stationary. -/
def vecZero (u : Vec3) : Prop :=
  railZero u.1 ∧ railZero u.2.1 ∧ railZero u.2.2

/-- The opposite pitch step. -/
def vecNeg (u : Vec3) : Vec3 := (rneg u.1, rneg u.2.1, rneg u.2.2)

/-- Clock-wedge components `u - v`. -/
def deltaI (u v : Vec3) : Vec3 :=
  (rsub u.1 v.1, rsub u.2.1 v.2.1, rsub u.2.2 v.2.2)

/-- Pitch-wedge components of `u /\ v`, in the order (23, 31, 12). -/
def pitchWedge (u v : Vec3) : Vec3 :=
  (minor u.2.1 u.2.2 v.2.1 v.2.2,
   minor u.2.2 u.1 v.2.2 v.1,
   minor u.1 u.2.1 v.1 v.2.1)

/-- A spacetime vector: three pitch coordinates and one clock coordinate. -/
structure Vec4 where
  space : Vec3
  time : Rail

/-- A spacetime bivector: three pitch-pitch and three pitch-clock components. -/
structure BiVec4 where
  pitch : Vec3
  clock : Vec3

/-- The full exterior product of spacetime vectors, given by all six 2x2 minors. -/
def wedge4 (x y : Vec4) : BiVec4 where
  pitch := pitchWedge x.space y.space
  clock :=
    (minor x.space.1 x.time y.space.1 y.time,
     minor x.space.2.1 x.time y.space.2.1 y.time,
     minor x.space.2.2 x.time y.space.2.2 y.time)

/-- The lift `u + tau`. -/
def liftTau (u : Vec3) : Vec4 := ⟨u, rone⟩

/-- The lifted wedge `Omega = (u + tau) /\ (v + tau)`. -/
def Omega (u v : Vec3) : BiVec4 := wedge4 (liftTau u) (liftTau v)

/-- All six components vanish up to rail cancellation. -/
def biZero (B : BiVec4) : Prop := vecZero B.pitch ∧ vecZero B.clock

/-- The pitch part of `Omega` is the unlifted wedge. -/
theorem Omega_pitch (u v : Vec3) : (Omega u v).pitch = pitchWedge u v := rfl

/-- The clock part of `Omega` is `u - v`. -/
theorem Omega_clock (u v : Vec3) : (Omega u v).clock = deltaI u v := by
  show ((minor u.1 rone v.1 rone,
         minor u.2.1 rone v.2.1 rone,
         minor u.2.2 rone v.2.2 rone) : Vec3)
      = (rsub u.1 v.1, rsub u.2.1 v.2.1, rsub u.2.2 v.2.2)
  simp only [minor_clock]

/-! ## (2) Vanishing criterion -/

theorem deltaI_zero_iff (u v : Vec3) : vecZero (deltaI u v) ↔ vecEq u v := Iff.rfl

theorem pitchWedge_zero_of_vecEq {u v : Vec3} (h : vecEq u v) :
    vecZero (pitchWedge u v) := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨minor_zero_of_eq h2 h3, minor_zero_of_eq h3 h1, minor_zero_of_eq h1 h2⟩

/-- The lifted wedge vanishes iff the two steps agree
    (strictly parallel or jointly stationary motion). -/
theorem lifted_wedge_zero_iff (u v : Vec3) : biZero (Omega u v) ↔ vecEq u v := by
  constructor
  · intro h
    have hc : vecZero (Omega u v).clock := h.2
    rw [Omega_clock] at hc
    exact (deltaI_zero_iff u v).mp hc
  · intro h
    have hp : vecZero (Omega u v).pitch := by
      rw [Omega_pitch]
      exact pitchWedge_zero_of_vecEq h
    have hc : vecZero (Omega u v).clock := by
      rw [Omega_clock]
      exact (deltaI_zero_iff u v).mpr h
    exact ⟨hp, hc⟩

/-! ## (3) Oblique and mirror-contrary motion -/

/-- Oblique motion: if `u` is stationary and `v` moves, the lifted wedge is nonzero. -/
theorem oblique_nonzero (u v : Vec3) (hu : vecZero u) (hv : ¬ vecZero v) :
    ¬ biZero (Omega u v) := by
  intro h
  obtain ⟨e1, e2, e3⟩ := (lifted_wedge_zero_iff u v).mp h
  obtain ⟨z1, z2, z3⟩ := hu
  exact hv ⟨railZero_of_railEq e1 z1, railZero_of_railEq e2 z2,
    railZero_of_railEq e3 z3⟩

/-- The unlifted pitch wedge cannot detect opposite motion. -/
theorem mirror_pitchWedge_zero (u v : Vec3) (hopp : vecEq v (vecNeg u)) :
    vecZero (pitchWedge u v) := by
  obtain ⟨h1, h2, h3⟩ := hopp
  exact ⟨minor_zero_of_neg h2 h3, minor_zero_of_neg h3 h1, minor_zero_of_neg h1 h2⟩

/-- Mirror-contrary motion: for nonzero opposite steps the unlifted pitch wedge
    vanishes, while the lifted wedge is nonzero. -/
theorem mirror_contrary_nonzero (u v : Vec3)
    (hu : ¬ vecZero u) (hopp : vecEq v (vecNeg u)) :
    vecZero (pitchWedge u v) ∧ ¬ biZero (Omega u v) := by
  refine ⟨mirror_pitchWedge_zero u v hopp, ?_⟩
  intro h
  obtain ⟨e1, e2, e3⟩ := (lifted_wedge_zero_iff u v).mp h
  obtain ⟨o1, o2, o3⟩ := hopp
  exact hu ⟨railZero_of_eq_neg (railEq_trans e1 o1),
    railZero_of_eq_neg (railEq_trans e2 o2),
    railZero_of_eq_neg (railEq_trans e3 o3)⟩

end VoiceLeading
