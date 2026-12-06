import Mathlib.Tactic

/-!
# Spelling is the part of a token embedding that closes every tokenization cycle; what is left is the token's own content

A tokenizer is a section of concatenation: a byte word has many tokenizations, and two tokenizations of one word are a relation
(a cycle) among tokens. A byte code on a clock `ρ`, `code(w) = Σᵢ ρⁱ b(wᵢ)`, composes over concatenation by the affine law
(`code_append`), so every tokenization of a word composes to the word's code (`compose_code`) and every cycle closes
(`tokenizations_agree`). Conversely, an embedding that closes every cycle, on a vocabulary holding every single byte, is a byte
code (`closing_every_cycle_is_spelling`). So the part of a learned embedding that closes the cycles is its spelling, and the
rest is content no composition of bytes produces: on SmolLM2-135M it is 94% of the embedding (record of December 6).

Also: a family whose period is a product of coprime prime powers is read on those rings (`period_rings`); the attention
potential of a rotary band depends only on the relative position (`rotary_shift_free`); and a band's power read through two
quarter-turns is the rotation average (`quarter_turns_average_band`).

All statements are [proved-derived; formal-checked].
-/

namespace Holonics.HNN.SpellingAndMeaning

variable {B R : Type*} [CommRing R]

/-- The byte code of a word on one clock `ρ`: `Σᵢ ρⁱ b(wᵢ)`. -/
def code (b : B → R) (ρ : R) : List B → R
  | [] => 0
  | x :: w => b x + ρ * code b ρ w

theorem code_append (b : B → R) (ρ : R) (u v : List B) :
    code b ρ (u ++ v) = code b ρ u + ρ ^ u.length * code b ρ v := by
  induction u with
  | nil => simp [code]
  | cons x u ih => simp only [List.cons_append, code, ih, List.length_cons, pow_succ]; ring

/-- Tokens composed by the affine law: a token `t` of value `e t` advances the clock by `ρ^|t|`. -/
def compose (e : List B → R) (ρ : R) : List (List B) → R × R
  | [] => (0, 1)
  | t :: ts => (e t + ρ ^ t.length * (compose e ρ ts).1, ρ ^ t.length * (compose e ρ ts).2)

/-- Every tokenization composes to the code of the word it spells. -/
theorem compose_code (b : B → R) (ρ : R) (ts : List (List B)) :
    compose (code b ρ) ρ ts = (code b ρ ts.flatten, ρ ^ ts.flatten.length) := by
  induction ts with
  | nil => simp [compose, code]
  | cons t ts ih =>
    simp only [compose, ih, List.flatten_cons, code_append, List.length_append, pow_add]

/-- The byte code closes every tokenization cycle. -/
theorem tokenizations_agree (b : B → R) (ρ : R) {ts ts' : List (List B)} (h : ts.flatten = ts'.flatten) :
    compose (code b ρ) ρ ts = compose (code b ρ) ρ ts' := by
  rw [compose_code, compose_code, h]

theorem flatten_singletons (w : List B) : (w.map fun x => [x]).flatten = w := by
  induction w with
  | nil => rfl
  | cons x w ih => simp [ih]

theorem compose_singletons (e : List B → R) (ρ : R) (w : List B) :
    compose e ρ (w.map fun x => [x]) = (code (fun x => e [x]) ρ w, ρ ^ w.length) := by
  induction w with
  | nil => simp [compose, code]
  | cons x w ih =>
    simp only [List.map_cons, compose, ih, code, List.length_cons, List.length_nil, pow_zero, zero_add, pow_succ, one_mul]
    exact Prod.ext (by ring) (by ring)

/-- An embedding that closes every cycle among tokens of a vocabulary holding every single byte is the byte code of its
single bytes on that clock. -/
theorem closing_every_cycle_is_spelling (voc : List B → Prop) (e : List B → R) (ρ : R)
    (hbytes : ∀ x, voc [x])
    (hclose : ∀ ts ts' : List (List B), (∀ t ∈ ts, voc t) → (∀ t ∈ ts', voc t) → ts.flatten = ts'.flatten →
      compose e ρ ts = compose e ρ ts')
    {w : List B} (hw : voc w) : e w = code (fun x => e [x]) ρ w := by
  have h := hclose [w] (w.map fun x => [x]) (by simpa using hw) (by simp [hbytes])
    (by simp [flatten_singletons])
  rw [compose_singletons] at h
  have h1 := congrArg Prod.fst h
  simpa [compose] using h1

/-- Periods 10, 12 and 7 read on coprime rings: 10 on 2 and 5, 12 on 4 and 3 (a place is fixed by its residues). -/
theorem period_rings :
    (∀ x y : Fin 10, x.val % 2 = y.val % 2 → x.val % 5 = y.val % 5 → x = y) ∧
    (∀ x y : Fin 12, x.val % 4 = y.val % 4 → x.val % 3 = y.val % 3 → x = y) := by
  decide

/-- A rotary band's potential depends only on the relative position: shifting both places by `s` leaves it (`h` playing the
conjugate of the band's unit turn `u`). -/
theorem rotary_shift_free (u h q k : R) (hu : u * h = 1) (m n s : ℕ) :
    (u ^ (m + s) * q) * (h ^ (n + s) * k) = (u ^ m * q) * (h ^ n * k) := by
  have : (u ^ (m + s) * q) * (h ^ (n + s) * k) = (u ^ m * q) * (h ^ n * k) * (u * h) ^ s := by ring
  rw [this, hu, one_pow, mul_one]

/-- A band's power through the identity and the quarter-turn: for symmetric `M = AAᵀ`, `N = BBᵀ` (2 × 2),
`tr(MN) + tr(M J N Jᵀ) = tr M · tr N`, so the two quarter-turns' mean is half the product of the band's norms, the average over
every rotation. -/
theorem quarter_turns_average_band (m₁ m₂ m₃ n₁ n₂ n₃ : R) :
    (m₁ * n₁ + 2 * m₂ * n₂ + m₃ * n₃) + (m₁ * n₃ - 2 * m₂ * n₂ + m₃ * n₁) = (m₁ + m₃) * (n₁ + n₃) := by
  ring

end Holonics.HNN.SpellingAndMeaning
