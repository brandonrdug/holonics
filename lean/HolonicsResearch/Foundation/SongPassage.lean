import Mathlib.Tactic
import Holonics.Geometry.Motion

/-!
# A song is a recursive passage, read as Holons per epoch

Brandon's notation of October 9 (provisional, eyeballed), lifted:

`[prelude & overture → ballad(s) → coda] = song/story (recursive)
  = [Holon_(x,y,z) …] × [Epoch_(r,s,t) …]⁻¹ = Holarchy_([Aeon …])`.

The declarations below are agent-decided from the existing owners (the research record
`2026-10-09_A_SONG_IS_HOLONS_PER_EPOCH_JOINED_INTO_A_HOLARCHY_OF_ITS_AEONS.md` §5):

* **The passage** (`Song`): a grammar with three constructors. A `swing` is one move (a ballad's
  atom). `seq` composes two passages in clock order (the ballads). `frame` wraps a body with its
  prelude (the key, the navigators' initial configuration, before play), its overture (the opening
  region: a bounding surface around an interior coupled to, not determined by, its exterior) and
  its coda (the tail). A ballad is itself a song, so the grammar is recursive.
* **Holons per epoch** (`Face`): at one spatial cell (`x, y, z`) and one receiver (`r, s, t`), the
  undivided pair of the current's flux through the cell along the passage and the receiver's
  elapsed pairing `⟨ω_R | γ⟩` (whole windings plus open phase: the lifted phase `φ`). It is a
  Ratio, "one per two", never divided into one scalar. The `× [Epoch]⁻¹` of the notation is this
  pairing of the spatial groups with the inverse of the temporal ones.
* **Composition is the mediant**: flux and elapsed pairing are additive along a passage, so the
  face of a composed passage is the componentwise sum of its parts' faces (`Face.join`). Its value
  lies between its parts' values (`join_between`), and a whole song's value lies in the hull of its
  parts' values (`Song.value_mem_hull`).
* **The coordinates of a move** are those of the existing Iwasawa factorization
  (`Geometry/Motion.iwasawa`, unique by `iwasawa_unique`): `θ` is the turn's exact unit point
  `(x, y)` with `x² + y² = 1`; `α` is the boost's exact positive multiplier `s` (the rapidity
  `log s` is a reading of it); `u` is the shear, free fall. The passage's `φ` is the face's elapsed
  coordinate. A supplied boost squeezes one axis and preserves area (`boostChart_det`); neither this theorem nor a section arrival identifies every coda with a boost.

* **Parity** (Brandon, October 10: "None end nor begin … but there is parity"). Read as a word of
  half-turns, a song's linear part is its hand `(−1)^length` (`Motion.swing_word_linear_part`). The
  hand of a composed passage is the product of its parts' hands (`Song.hand_seq`, `Song.hand_frame`),
  and a cyclic reading has the same hand from whichever point it starts (`linear_part_rotate`). The
  displacement `transportWord swing w 0` depends on the order and on the starting point; the hand
  depends on neither. Determinant one is area, a different reading from this hand.
* **Order.** The face's join commutes, so the face is an order-blind reading. The song term and its
  word keep the clock order. `Song.face_eq_sum_parts` is not a retention theorem.

The functions `move`, `opening` and `coda` supply the readings and half-turn anchors. No declaration constructs physical cells, flux, causal aeons, a Holarchy, a future-sufficient retained state or runtime generation. Hull statements require every supplied part to have positive elapsed pairing. A half-turn hand is a scalar linear part, not planar orientation.

These are exact field statements outside the HNN; The scoped owner and independent importer now passed with standard axioms; the receipt is
`research/records/receipts/2026-10-13-notation-and-ratio-local-join/RECEIPT.json`.
-/

namespace Holonics.SongPassage

open Holonics.Geometry.Motion

section Face

variable {F : Type*} [Field F]

/-- [definition] **Holons per epoch** at one spatial cell and one receiver: the undivided pair of
the flux through the cell and the receiver's elapsed pairing (the lifted phase `φ`). -/
@[ext]
structure Face (F : Type*) where
  /-- The current's flux through the spatial cell along the passage. -/
  flux : F
  /-- The receiver's elapsed pairing `⟨ω_R | γ⟩`: whole windings plus open phase. -/
  elapsed : F

/-- [definition] The empty passage's face. -/
def Face.zero : Face F := ⟨0, 0⟩

/-- [definition] **Composition**: flux and elapsed pairing add along a passage, so the face of two
passages in clock order is the componentwise sum, the mediant of the two pairs. -/
def Face.join (a b : Face F) : Face F := ⟨a.flux + b.flux, a.elapsed + b.elapsed⟩

theorem Face.join_assoc (a b c : Face F) : (a.join b).join c = a.join (b.join c) := by
  ext <;> simp [Face.join, add_assoc]

theorem Face.join_comm (a b : Face F) : a.join b = b.join a := by
  ext <;> simp [Face.join, add_comm]

theorem Face.join_zero (a : Face F) : a.join Face.zero = a := by
  ext <;> simp [Face.join, Face.zero]

theorem Face.zero_join (a : Face F) : Face.zero.join a = a := by
  ext <;> simp [Face.join, Face.zero]

/-- [definition] The face's value, read only where the elapsed pairing is positive. -/
def Face.value (a : Face F) : F := a.flux / a.elapsed

end Face

section Between

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- [proved] **The mediant lies between.** For positive elapsed pairings, a composed passage's
Holons per epoch lies between its two parts' values. -/
theorem join_between (a b : Face F) (ha : 0 < a.elapsed) (hb : 0 < b.elapsed)
    (hle : a.value ≤ b.value) :
    a.value ≤ (a.join b).value ∧ (a.join b).value ≤ b.value := by
  unfold Face.value at *
  have hab : 0 < (a.join b).elapsed := by simp [Face.join]; linarith
  rw [div_le_div_iff₀ ha hb] at hle
  simp only [Face.join] at hab ⊢
  constructor
  · rw [div_le_div_iff₀ ha hab]; nlinarith
  · rw [div_le_div_iff₀ hab hb]; nlinarith

/-- [proved] **A positive-elapsed hull is closed under composition**: if both parts' values lie in
`[m, M]`, so does the composed passage's. -/
theorem join_mem_hull (a b : Face F) (ha : 0 < a.elapsed) (hb : 0 < b.elapsed) {m M : F}
    (ham : m ≤ a.value) (haM : a.value ≤ M) (hbm : m ≤ b.value) (hbM : b.value ≤ M) :
    m ≤ (a.join b).value ∧ (a.join b).value ≤ M := by
  rcases le_total a.value b.value with h | h
  · obtain ⟨h1, h2⟩ := join_between a b ha hb h
    exact ⟨le_trans ham h1, le_trans h2 hbM⟩
  · obtain ⟨h1, h2⟩ := join_between b a hb ha h
    rw [Face.join_comm]
    exact ⟨le_trans hbm h1, le_trans h2 haM⟩

end Between

section Song

/-- [definition] **The recursive passage.** A `swing` is one move; `seq` composes two passages in
clock order (the ballads); `frame` wraps a body with its prelude (the key), its overture (the
opening region) and its coda (the tail). A ballad is itself a song. -/
inductive Song (Key Region Move Tail : Type*)
  | swing : Move → Song Key Region Move Tail
  | seq : Song Key Region Move Tail → Song Key Region Move Tail → Song Key Region Move Tail
  | frame : Key → Region → Song Key Region Move Tail → Tail → Song Key Region Move Tail

variable {Key Region Move Tail F : Type*} [Field F]

/-- [definition] **A song's face** at one spatial cell and one receiver, from its parts' faces:
each move's, each opening's (prelude and overture together) and each coda's. -/
def Song.face (move : Move → Face F) (opening : Key → Region → Face F) (coda : Tail → Face F) :
    Song Key Region Move Tail → Face F
  | .swing m => move m
  | .seq a b => (a.face move opening coda).join (b.face move opening coda)
  | .frame k r body t => ((opening k r).join (body.face move opening coda)).join (coda t)

/-- [definition] **The parts of a song**, in clock order: its moves, its openings and its codas. -/
def Song.parts (move : Move → Face F) (opening : Key → Region → Face F) (coda : Tail → Face F) :
    Song Key Region Move Tail → List (Face F)
  | .swing m => [move m]
  | .seq a b => a.parts move opening coda ++ b.parts move opening coda
  | .frame k r body t => opening k r :: (body.parts move opening coda ++ [coda t])

/-- [proved] Folding parts onto a starting face is joining their sum to it. -/
theorem foldr_join_init (l : List (Face F)) (z : Face F) :
    l.foldr Face.join z = (l.foldr Face.join Face.zero).join z := by
  induction l with
  | nil => simp [Face.zero_join]
  | cons x xs ih => simp [ih, Face.join_assoc]

/-- [proved] **A song's face is the sum of its parts' faces**: its flux and its elapsed pairing are
the sums over its moves, openings and codas. The recursion adds nothing and loses nothing. -/
theorem Song.face_eq_sum_parts (move : Move → Face F) (opening : Key → Region → Face F)
    (coda : Tail → Face F) (s : Song Key Region Move Tail) :
    s.face move opening coda = (s.parts move opening coda).foldr Face.join Face.zero := by
  induction s with
  | swing m => simp [Song.face, Song.parts, Face.join_zero]
  | seq a b iha ihb =>
      simp only [Song.face, Song.parts, List.foldr_append, iha, ihb]
      exact (foldr_join_init _ _).symm
  | frame k r body t ih =>
      simp only [Song.face, Song.parts, List.foldr_cons, List.foldr_append, List.foldr_nil, ih,
        Face.join_zero]
      rw [foldr_join_init (body.parts move opening coda) (coda t), Face.join_assoc]

end Song

section Hull

variable {Key Region Move Tail F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- [proved] **A song's Holons per epoch lies in the hull of its parts' values.** If every move,
opening and coda has a positive elapsed pairing and a value in `[m, M]`, then the whole song's
value lies in `[m, M]`. However the passage nests, the whole stays inside its parts' hull. -/
theorem Song.value_mem_hull (move : Move → Face F) (opening : Key → Region → Face F)
    (coda : Tail → Face F) {m M : F}
    (hpos : ∀ f, (∃ x, move x = f) ∨ (∃ k r, opening k r = f) ∨ (∃ t, coda t = f) → 0 < f.elapsed)
    (hin : ∀ f, (∃ x, move x = f) ∨ (∃ k r, opening k r = f) ∨ (∃ t, coda t = f) →
      m ≤ f.value ∧ f.value ≤ M)
    (s : Song Key Region Move Tail) :
    0 < (s.face move opening coda).elapsed ∧
      m ≤ (s.face move opening coda).value ∧ (s.face move opening coda).value ≤ M := by
  induction s with
  | swing x =>
      exact ⟨hpos _ (Or.inl ⟨x, rfl⟩), hin _ (Or.inl ⟨x, rfl⟩)⟩
  | seq a b iha ihb =>
      obtain ⟨pa, ma, Ma⟩ := iha
      obtain ⟨pb, mb, Mb⟩ := ihb
      refine ⟨by simp [Song.face, Face.join]; linarith, ?_⟩
      exact join_mem_hull _ _ pa pb ma Ma mb Mb
  | frame k r body t ih =>
      obtain ⟨pb, mb, Mb⟩ := ih
      have po := hpos _ (Or.inr (Or.inl ⟨k, r, rfl⟩))
      have pt := hpos _ (Or.inr (Or.inr ⟨t, rfl⟩))
      obtain ⟨mo, Mo⟩ := hin _ (Or.inr (Or.inl ⟨k, r, rfl⟩))
      obtain ⟨mt, Mt⟩ := hin _ (Or.inr (Or.inr ⟨t, rfl⟩))
      have p1 : 0 < ((opening k r).join (body.face move opening coda)).elapsed := by
        simp [Face.join]; linarith
      obtain ⟨m1, M1⟩ := join_mem_hull _ _ po pb mo Mo mb Mb
      refine ⟨by simp [Song.face, Face.join] at p1 ⊢; linarith, ?_⟩
      exact join_mem_hull _ _ p1 pt m1 M1 mt Mt

end Hull

section Coordinates

variable {K : Type*} [Field K]

/-- [proved] **A supplied boost preserves area.** The boost squeezes one axis by `s⁻¹` and stretches
the other by `s`, with determinant one. -/
theorem boostChart_det {s : K} (hs : s ≠ 0) : (boostChart s).det = 1 := by
  simp [boostChart, Matrix.det_fin_two, hs]

/-- [proved] **A turn is a rigid rotation**: its exact unit point keeps determinant one. -/
theorem turnChart_det {x y : K} (hxy : x ^ 2 + y ^ 2 = 1) : (turnChart x y).det = 1 := by
  simp [turnChart, Matrix.det_fin_two]; linear_combination hxy

/-- [proved] **Free fall keeps area.** -/
theorem shearChart_det (u : K) : (shearChart u).det = 1 := by
  simp [shearChart, Matrix.det_fin_two]

/-- [proved] **A move in coordinates `(θ, α, u)` is in `SL(2)`**: the turn at its exact unit
point `(x, y)`, the boost at its multiplier `s`, then the shear `u`. Every determinant-one move has
such coordinates, unique with `s > 0` (`iwasawa`, `iwasawa_unique`). -/
theorem move_det {x y s u : K} (hxy : x ^ 2 + y ^ 2 = 1) (hs : s ≠ 0) :
    (turnChart x y * boostChart s * shearChart u).det = 1 := by
  rw [Matrix.det_mul, Matrix.det_mul, turnChart_det hxy, boostChart_det hs, shearChart_det]
  ring

end Coordinates

section Parity

open Holonics.Foundation.Chronology

variable {Key Region Move Tail G : Type*} [AddCommGroup G]

/-- [definition] **A song's word of half-turn anchors** in `transportWord`'s convention (the
rightmost letter acts first): a passage in clock order `a` then `b` is the word `b ++ a`, and a
frame is its coda, its body, then its opening. -/
def Song.word (anchors : Move → List G) (opening : Key → Region → List G) (coda : Tail → List G) :
    Song Key Region Move Tail → List G
  | .swing m => anchors m
  | .seq a b => b.word anchors opening coda ++ a.word anchors opening coda
  | .frame k r body t => coda t ++ (body.word anchors opening coda ++ opening k r)

/-- [definition] **A song's hand**: the parity of its half-turn word. -/
def Song.hand (anchors : Move → List G) (opening : Key → Region → List G) (coda : Tail → List G)
    (s : Song Key Region Move Tail) : ℤ :=
  (-1) ^ (s.word anchors opening coda).length

/-- [proved] **A song's linear part is its hand**: `W x − W y = hand • (x − y)`. -/
theorem Song.linear_part (anchors : Move → List G) (opening : Key → Region → List G)
    (coda : Tail → List G) (s : Song Key Region Move Tail) (x y : G) :
    transportWord Holonics.Geometry.AffineSwing.swing (s.word anchors opening coda) x -
        transportWord Holonics.Geometry.AffineSwing.swing (s.word anchors opening coda) y =
      s.hand anchors opening coda • (x - y) := by
  unfold Song.hand
  exact Holonics.Geometry.Motion.swing_word_linear_part _ x y

omit [AddCommGroup G] in
/-- [proved] **Hands multiply along a passage.** -/
theorem Song.hand_seq (anchors : Move → List G) (opening : Key → Region → List G)
    (coda : Tail → List G) (a b : Song Key Region Move Tail) :
    (Song.seq a b).hand anchors opening coda =
      a.hand anchors opening coda * b.hand anchors opening coda := by
  simp only [Song.hand, Song.word, List.length_append, pow_add]
  ring

omit [AddCommGroup G] in
/-- [proved] **A frame's hand** is its opening's, its body's and its coda's, multiplied. -/
theorem Song.hand_frame (anchors : Move → List G) (opening : Key → Region → List G)
    (coda : Tail → List G) (k : Key) (r : Region) (body : Song Key Region Move Tail) (t : Tail) :
    (Song.frame k r body t).hand anchors opening coda =
      (-1) ^ (opening k r).length * body.hand anchors opening coda * (-1) ^ (coda t).length := by
  simp only [Song.hand, Song.word, List.length_append, pow_add]
  ring

/-- [proved] **No beginning is privileged.** Read from any point of its cycle, a word of half-turns
has the same linear part: the hand does not depend on where the reading starts. -/
theorem linear_part_rotate (w : List G) (k : ℕ) (x y : G) :
    transportWord Holonics.Geometry.AffineSwing.swing (w.rotate k) x -
        transportWord Holonics.Geometry.AffineSwing.swing (w.rotate k) y =
      ((-1 : ℤ) ^ w.length) • (x - y) := by
  rw [Holonics.Geometry.Motion.swing_word_linear_part, List.length_rotate]

end Parity

section Audit

#print axioms Song.face_eq_sum_parts
#print axioms Song.value_mem_hull
#print axioms join_between
#print axioms move_det
#print axioms Song.linear_part
#print axioms Song.hand_seq
#print axioms Song.hand_frame
#print axioms linear_part_rotate

end Audit

end Holonics.SongPassage
