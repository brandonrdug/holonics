import Mathlib

/-!
# HNN.MoveSpan: a move is fixed on the span of the rows it moved

[definition] A symbol enters a place as its row and a face that is tied reads a class through that same row
(`z(a) = ⟨E(a), R r̂(x) + b_R⟩ + c_a`), so a transport that carries a row whole writes whatever symbol the row is. A move is the
linear part of that transport from the place it hears to the place it writes. A deposit compares the move on the rows of the symbols
its records are made of, and on nothing else.

[proved-derived; formal-checked] What is proved (November 30; items 5 to 7 the same day, 07:40 UTC; items 8 to 11 as stamped).

1. **Fixed on the span** (`fixed_on_span`): two moves that agree on a set of rows agree on every row inside the set's span. A
   comparison on the rows of ten symbols fixes the move on their span and says nothing of a row outside it.
2. **Carried whole inside the span** (`carries_span`): a move that carries each moved row whole carries every row of their span whole.
3. **A row splits** (`write_splits`): for a row with a part inside the span and a part outside, the move writes the inside part whole
   and does to the outside part whatever it does there. A symbol the move never moved is reached by the part of its row inside the
   span of the rows the move did move.
4. **A word on shared rows is carried** (`carries_word`): a symbol held as a word, a sum of one shared row a ring, is carried whole by
   a move that carries the rings' rows whole. A move fixed on symbols whose words span the rings' rows is fixed on every symbol.

5. **One key, one word** (`same_key_same_word`): two symbols that hold the same residue on every ring hold the same word, so no
   move and no face tells them apart by it. A key located by likeness alone gives a class one key, and the class's symbols are then
   told apart only by what stands outside the word.
6. **A comparison already met deposits nothing** (`taken_deposits_nothing`): where a move writes every shown row as its record asks,
   every term of the comparison's summed covector is zero. A move a learner already carries on private rows is not learned again on
   shared rows that are added beside them: nothing reaches the shared rows from the symbols it was shown on.
7. **Who is written at a held symbol** (`shown_vote`, `own_vote`, `twin_outvotes`): split the held row into its part `p` inside the
   span of the shown rows and its part `q` outside, and let the move carry `p`. Through a tied face a shown symbol `a` reads the
   carried part at `⟨a, p⟩ = ⟨a, p + q⟩`, its pairing with the whole held row, and the held symbol reads it at `⟨p, p⟩`, the power of
   the part that was carried. So a shown symbol is written in the held one's place exactly where its pairing with the held row passes
   that power. (Her letters: a letter's capital pairs with it at 0.57 of a row's power and 0.48 of the lowercase row lies inside the
   span copy was shown on, so the capital is written about as often as the letter.)

8. **Which row carries a symbol, read by a rotation** (`written_by_rotated_row`, `carried_by_rotated_row`; 08:40 UTC): relabel the
   rows a write is read against by a permutation `σ` (symbol `c` now holds the row `σ c` held), and what arrives as symbol `x`'s old
   row is written as `σ⁻¹ x`; relabel instead the row a symbol stands by, and a source `c` is written as `σ c`. So a store's rows
   rotated one step within a set tell, by which neighbour is written, whether a move carries a symbol by that store or writes it by
   that store, and a store whose rotation changes nothing is read by neither. (Her copies of capitals: carried by the row of
   `moment_before`, written by the row of `enc`; the same record's §10.)

9. **A free row singles a symbol out; a row on the word holds a contrast only between residues** (`free_row_singles_out`,
   `tied_contrast_rectangle`; 09:10 UTC): a readout with one row a symbol can be silent on every shown symbol and stand at any value on
   a symbol outside them. A readout on the word, `z x = Σ_r ζ_r (k_r x)`, cannot: where `x` and `y` differ only on the rings of a
   set `S`, and `u`, `v` hold `x`'s and `y`'s residues on `S` and agree with each other off it, `z x − z y = z u − z v`. So what a
   tied readout holds against a held symbol beside its neighbour on the word is what it holds between two shown symbols at the same
   residues, a contrast the comparison itself sets. (The unit bank's readout holds one row a symbol; on the five-table state it kept
   a held letter unwritten where her own face wrote it: the same record's §11.)

10. **A drive with a row of its own a unit fixes nothing off the units shown** (`free_drive_fixes_nothing`; 09:40 UTC): a store that
    is driven by one row a unit, whatever reads it, agrees with any map on the units it was shown and stands at any value on a unit
    outside them. A readout tied on the word ties one side of such a store, and the other side still lists the units. (The unit
    bank's drive rows stand at the residues of a unit's spelled word, a drawn row a unit; with its readout tied on the word as a
    sixth table the copy reached an unseen letter in 6 of 108 items: the same record's §12.)
11. **A ring on which the shown symbols hold one row is written or carried, and the comparison does not tell which**
    (`ring_at_one_row_not_told`; 09:40 UTC): where every symbol a move was shown on holds the residue `c` on a ring, the move that
    carries every ring and the move that carries the others and writes that ring at `c` agree on every shown symbol, and they
    differ on every symbol that holds another residue there. (Her reversal, shown on ten digits of which nine hold one row of
    ring 7, writes in a capital's place the digit on the capital's rows of the other two rings: the same record's §12.)
12. **Off the operands it was shown, a transport is its founding** (`deposit_off_span_is_founding`, `founded_at_zero_brings_nothing`,
    `founded_at_identity_brings_itself`; 10:29 UTC): a deposit is a sum of covectors paired with the operands shown,
    `x ↦ Σ_k φ_k(x) • c_k`, so a row every shown operand pairs to zero with arrives as the founding sends it: as nothing where the
    transport was founded at zero, as itself where it was founded at the identity. No deposit from the shown symbols changes
    which. (With the unit bank out, her copy writes a held letter's capital in 38 of 108 items and the letter in 20; the term
    that carries a heard site's own row to the lift is the identity on every row: the same record's §13.)
13. **The heard rows in the lift** (`heard_by_symbol`, `heard_whole_is_the_row`, `heard_score`, `own_row_highest`, `heard_returns`,
    `heard_shares_returns`, `heard_at_zero_gate`; 11:17 UTC): at an open place the lift takes `g • Σ_u π_u • E_u`, the rows of the
    symbols a head's row of shares stands on, by a gate the place reads from its own state.
    - The sum a source is the sum a symbol of the shares that stand on it, so a realization carries one figure a symbol.
    - A share of one on one source hears that source's row itself, whatever the symbol and whether or not any record showed it.
    - A tied face reads the term at `g * Σ_u π_u ⟨E_a, E_u⟩`, and a row pairs with itself at least as much as any row no longer
      than it does, so the term at a whole share writes the heard symbol against every symbol whose row is no longer.
    - The term is a product, and its returns are its two partial pairings with their remainder: the gate's is the covector's
      pairing with the heard row, the heard row's is the covector by the gate, a share's is the covector's pairing with its
      symbol's row, and a row's is the covector by its share.
    - Founded at a gate of zero the term adds nothing, a step of the shares or of the rows alone moves nothing, and the gate's
      step moves the pairing by the covector's pairing with the heard row. The term opens through its gate.
    (Set by hand at the control's state on the head and tick that hold the source, the term takes an unseen letter from 0.36 of
    her face to 0.74 at 16 bits on its own row; the same head's value through its own chart reaches 0.45: the same record's §14.)

14. **Two faces under one budget of mass** (`budget_cost_bounded`, `budget_gate_step`, `budget_own_step`,
    `budget_gate_shuts_where_hers_holds`, `record_weight_bounded`; 13:08 UTC). The heard head's shares, summed by symbol, read as a
    face of their own beside hers, the place's unit of mass split by a gate: `q(a) = (1 − g) p(a) + g π(a)`.
    - The written symbol's code is at most her face's code and the code of the part the gate left her, `−ln(1 − g)`.
    - The gate's step moves the written symbol's mass by the step times `π − p` there, and a step of her own face moves it by her
      part of the budget times the step, whatever the heard face holds: her face is never handed the other face's remainder.
    - Where her face gives the written symbol at least what the heard face gives it, a wider gate gives the symbol no more mass.
      Once her lift has taken a shown move, that is every place of the move, so the move as shown gives the gate no covector that
      opens it, and an unseen symbol sends none: the gate's opening there is its founding or a weight that reads no symbol.
    - A weight by record that leaks at a rate `A` no greater than a half stays between `A` and `1 − A`.
    (By hand on saved states: at a gate of one an unseen letter stands at the lock's own share, 0.77 to 0.80; weighed by the two
    faces' record at a rate of 1/16 it goes from 0.40 to 0.60 inside one record, and the passage pays 0.005 to 0.09 nats a place:
    the same record's §15.8.)
15. **The lock pays a key's stray part in full** (`lock_is_power_less_slip`, `lock_silent_key`, `lock_key_stray`,
    `lock_probe_stray`, `lock_shared_stray`; 13:44 UTC). A probe's lock against a key is twice their pairing less the key's
    power, which is the probe's power less their slip; a silent key scores nothing against every probe.
    - A part of a key that neither its probe nor the rest of the key holds lowers that key's lock by the part's power.
    - A part of a probe that a key does not hold moves that key's lock by nothing.
    - The same part held by the probe and by the key raises the lock by its power.
    (By hand on saved states, the same record's §16: a still head's address of a copy and of a reversal holds on a line of one
    repeated symbol, so it reads place; a never-shown symbol standing just before a source lowers that source's lock, least where
    the answering place holds the same symbol before it and most where it does not, and the share goes to the record's first
    place.)
16. **A tied pairing is blind where rows share rows** (`pairing_gap`, `pairing_own_top`, `pairing_shared_rows`,
    `pairing_other_above`, `budget_floor`; 14:46 UTC). A heard row read through the tied face gives a class its row's pairing with
    the heard symbol's row, and that pairing less the heard row's own power is the pairing of the two rows' difference with
    the heard row.
    - A row no louder than the heard row never pairs with it above the heard row's own power.
    - Two rows that share a part and differ in one row pair above the heard row's own power as soon as the difference of the
      rows they do not share pairs positively with the heard row; no bound on the shared part prevents it.
    - A second face under one budget of mass gives the written symbol at least the gate's share of what the second face gives
      it, whatever the rows are.
    (By hand on saved states, the same record's §17: under a word on shared rings the rows' own powers stand by set at 17.3,
    12.4 and 8.4 bits and a row's largest cosine with another symbol's at 0.81 to 0.86, so where a head holds a never-shown
    letter at 0.98 the pairing gives the letter 12.1 bits and another symbol 13.3; the head's shares read by symbol give the
    letter what the head holds.)
17. **The second face under one budget** (`second_face_sums`, `second_face_gate_step`, `second_face_gate_opens`,
    `second_face_share_written`, `second_face_share_other`, `second_face_keeps_a_grain`, `second_face_her_share`,
    `second_face_her_share_at_zero`; 15:47 UTC; and, 16:31 UTC, `second_face_share_covector_at_a_miss`, `second_face_logit_bounded`,
    `second_face_logit_prior_less_posterior`; and, 17:05 UTC, `second_face_logit_silent_at_a_tie`,
    `second_face_logit_at_a_silent_head`, `second_face_logit_opens_iff`; and, 17:33 UTC, `second_face_her_share_falls`). With `p` her face, `s` the head's shares by symbol, `σ` their sum and `g` the
    gate, the joined share of a symbol is `(1 − g σ) p + g s`: the mass the head holds on symbols moves under the gate and what
    it holds elsewhere stays hers.
    - The joined shares sum to one whatever `σ` is.
    - A step of the gate moves the written symbol's share by the step times `s − σ p`, so a wider gate gives the symbol more
      exactly where the head holds more of it than `σ` times her face gives.
    - A step of the share on the written symbol's own source moves its joined share by `g (1 − p)` a unit; a step of the share
      on another symbol's source moves it by `−g p` a unit: every source that does not hold the written symbol is charged what
      its share takes from her face.
    - Where her face keeps a part `ε` of the budget, the written symbol keeps `ε` of her face's share, so its code stands
      within `−log ε` of hers.
    - Her face's part of the joined share stands between nothing and one and is one at a gate of zero: her logits take her
      own covector scaled by it, and at a gate of zero they take it whole.
    - Held as a share, the gate's own covector has no bound: at a miss of the head under an open gate it is `1 / (1 − g)`.
      Held as the logit of a two-receiver face it stands within the joined share at every gate, and where the head holds all
      on symbols it is the heard face's prior share of the budget less its share of the written symbol's joined mass.
    - So a place where the two faces give the written symbol alike says nothing of the split; a place where the head holds
      nothing of the written symbol shuts it by the heard face's whole share, however little her own face gives that symbol;
      and a place opens it exactly where the head holds more of the written symbol than her face does. What she is shown and
      has fitted therefore deposits the split shut: its answers tie, and every other place of a line is one the head is silent
      at.
    - Her face's part of the joined share at the written symbol falls as the split opens wherever the head holds anything of
      that symbol. Her own deposit under the join is scaled by that part, so an open split slows her fit at the places that
      opened it, and those places keep opening it: on the card, at 400 sections of lines that mix symbol sets, her face stood
      at 0.88 on a mixed reversal's answers under the second face and at 0.97 to 0.99 without it (the record's §21).
    (The engine's `field/heard.rs`, second law, `Constitution::heard_joined` and `Constitution::heard_second`; the same
    record's §18 to §21.)

The count beside item 4, not proved here: rings of periods `p₁ … p_k`, one row a residue, hold `∏ pᵢ` symbols on `Σ pᵢ` rows whose
words span `Σ pᵢ − (k − 1)` dimensions (each word takes one row of every ring, so the rings' sums agree).

Read on the machine the same day (`tools/row_span.py` on the line's state): a letter's row lies 0.11 inside the span of the ten
digits' rows, and her copies of letters hold 3 of 79 items where her copies of digits are written whole. Record:
`research/records/2026-11-30_A_MOVE_IS_FIXED_ON_THE_SPAN_OF_THE_ROWS_IT_MOVED_A_KIND_IS_CALLED_BY_THE_SYMBOLS_ITS_RECORDS_ARE_MADE_OF_AND_A_DRAWN_COUNT_OF_RECORDS_CARRIES_A_RECORDS_ADDRESS_TO_EVERY_DEPTH.md`.
-/

namespace Holonics.HNN.MoveSpan

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]

/-- Two moves that agree on a set of rows agree on every row inside its span. -/
theorem fixed_on_span {f g : M →ₗ[R] N} {s : Set M} (h : Set.EqOn f g s) {x : M} (hx : x ∈ Submodule.span R s) :
    f x = g x :=
  LinearMap.eqOn_span h hx

/-- A move that carries each moved row whole carries every row of their span whole. -/
theorem carries_span {f : M →ₗ[R] M} {s : Set M} (h : ∀ x ∈ s, f x = x) {x : M} (hx : x ∈ Submodule.span R s) :
    f x = x := by
  have key : Set.EqOn f (LinearMap.id : M →ₗ[R] M) s := fun y hy => by simpa using h y hy
  simpa using fixed_on_span key hx

/-- A row with a part inside the span and a part outside: the inside part is written whole, the outside part as the move does there. -/
theorem write_splits {f : M →ₗ[R] M} {s : Set M} (h : ∀ x ∈ s, f x = x) {p : M} (hp : p ∈ Submodule.span R s) (q : M) :
    f (p + q) = p + f q := by
  rw [map_add, carries_span h hp]

/-- A deposit is a sum of covectors paired with the operands shown, `x ↦ Σ_k φ_k(x) • c_k`. A row that every shown operand pairs to
zero with arrives as the founding sends it: off the operands it was shown, a transport is its founding. -/
theorem deposit_off_span_is_founding {ι : Type*} (s : Finset ι) (T₀ : M →ₗ[R] N) (φ : ι → M →ₗ[R] R) (c : ι → N) {x : M}
    (hx : ∀ k ∈ s, φ k x = 0) : (T₀ + ∑ k ∈ s, (φ k).smulRight (c k)) x = T₀ x := by
  have h0 : ∑ k ∈ s, ((φ k).smulRight (c k)) x = 0 :=
    Finset.sum_eq_zero fun k hk => by rw [LinearMap.smulRight_apply, hx k hk, zero_smul]
  rw [LinearMap.add_apply, LinearMap.sum_apply, h0, add_zero]

/-- Founded at zero, a transport brings nothing of a row its shown operands pair to zero with. -/
theorem founded_at_zero_brings_nothing {ι : Type*} (s : Finset ι) (φ : ι → M →ₗ[R] R) (c : ι → N) {x : M}
    (hx : ∀ k ∈ s, φ k x = 0) : ((0 : M →ₗ[R] N) + ∑ k ∈ s, (φ k).smulRight (c k)) x = 0 := by
  rw [deposit_off_span_is_founding s 0 φ c hx, LinearMap.zero_apply]

/-- Founded at the identity, a transport brings such a row as itself, whatever was deposited. -/
theorem founded_at_identity_brings_itself {ι : Type*} (s : Finset ι) (φ : ι → M →ₗ[R] R) (c : ι → M) {x : M}
    (hx : ∀ k ∈ s, φ k x = 0) : ((LinearMap.id : M →ₗ[R] M) + ∑ k ∈ s, (φ k).smulRight (c k)) x = x := by
  rw [deposit_off_span_is_founding s LinearMap.id φ c hx, LinearMap.id_apply]

/-- A symbol held as a word, a sum of shared rows, is carried whole by a move that carries the shared rows whole. -/
theorem carries_word {ι : Type*} {f : M →ₗ[R] M} {rows : Set M} (h : ∀ x ∈ rows, f x = x) (t : Finset ι) (w : ι → M)
    (hw : ∀ i ∈ t, w i ∈ rows) : f (∑ i ∈ t, w i) = ∑ i ∈ t, w i :=
  carries_span h (Submodule.sum_mem _ fun i hi => Submodule.subset_span (hw i hi))

/-- Two symbols that hold the same residue on every ring hold the same word. -/
theorem same_key_same_word {ι κ : Type*} (t : Finset ι) (row : ι → κ → M) {u v : ι → κ} (h : ∀ i ∈ t, u i = v i) :
    ∑ i ∈ t, row i (u i) = ∑ i ∈ t, row i (v i) :=
  Finset.sum_congr rfl fun i hi => by rw [h i hi]

/-- A comparison a move already meets deposits nothing: every term of its summed covector is zero. -/
theorem taken_deposits_nothing {ι P N' : Type*} [AddCommGroup N'] [Module R N'] [AddCommMonoid P] (t : Finset ι)
    (f : M →ₗ[R] N') (x : ι → M) (y : ι → N') (h : ∀ i ∈ t, f (x i) = y i) (outer : N' → M → P)
    (h0 : ∀ m, outer 0 m = 0) : ∑ i ∈ t, outer (f (x i) - y i) (x i) = 0 :=
  Finset.sum_eq_zero fun i hi => by rw [h i hi, sub_self, h0]

section Vote

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A shown symbol reads the carried part of a held row at its pairing with the whole held row. -/
theorem shown_vote (a p q : E) (hq : ⟪a, q⟫_ℝ = 0) : ⟪a, p + q⟫_ℝ = ⟪a, p⟫_ℝ := by
  rw [inner_add_right, hq, add_zero]

/-- The held symbol reads the carried part of its own row at that part's power. -/
theorem own_vote (p q : E) (hpq : ⟪q, p⟫_ℝ = 0) : ⟪p + q, p⟫_ℝ = ⟪p, p⟫_ℝ := by
  rw [inner_add_left, hpq, add_zero]

/-- A shown symbol is written in a held one's place exactly where its pairing with the held row passes the carried part's power. -/
theorem twin_outvotes (a p q : E) (hq : ⟪a, q⟫_ℝ = 0) (hpq : ⟪q, p⟫_ℝ = 0) :
    ⟪p + q, p⟫_ℝ < ⟪a, p⟫_ℝ ↔ ⟪p, p⟫_ℝ < ⟪a, p + q⟫_ℝ := by
  rw [own_vote p q hpq, shown_vote a p q hq]

end Vote

section Rotation

/-- Where the rows a write is read against are relabelled by `σ` (symbol `c` holds the row `σ c` held), what arrives as symbol `x`'s
old row is written as `σ⁻¹ x`. -/
theorem written_by_rotated_row {L V : Type*} (row : L → V) (read' : V → L) (σ : Equiv.Perm L)
    (h : ∀ c, read' (row (σ c)) = c) (x : L) : read' (row x) = σ.symm x := by
  simpa using h (σ.symm x)

/-- Where the row a symbol stands by is relabelled by `σ` and the rows a write is read against are not, a source `c` is written as
`σ c`. -/
theorem carried_by_rotated_row {L V : Type*} (row : L → V) (read : V → L) (σ : Equiv.Perm L)
    (h : ∀ c, read (row c) = c) (c : L) : read (row (σ c)) = σ c :=
  h (σ c)

end Rotation

section Readout

/-- A readout with one row a symbol: silent on every shown symbol, at any chosen value on a symbol outside them. -/
theorem free_row_singles_out {L : Type*} [DecidableEq L] (shown : Set L) (x : L) (hx : x ∉ shown) (v : ℤ) :
    ∃ z : L → ℤ, (∀ y ∈ shown, z y = 0) ∧ z x = v := by
  refine ⟨fun s => if s = x then v else 0, fun y hy => ?_, by simp⟩
  have hne : y ≠ x := fun h => hx (h ▸ hy)
  simp [hne]

/-- A readout on the word, a sum of one term a ring at the symbol's residue: where `x` and `y` differ only on the rings of `S`, and
`u`, `v` hold their residues on `S` and agree with each other off it, the readout's contrast between `x` and `y` is its contrast
between `u` and `v`. -/
theorem tied_contrast_rectangle {ι L A : Type*} [Fintype ι] (k : ι → L → A) (ζ : ι → A → ℤ) (S : Set ι) (x y u v : L)
    (hxu : ∀ r ∈ S, k r x = k r u) (hyv : ∀ r ∈ S, k r y = k r v)
    (hxy : ∀ r ∉ S, k r x = k r y) (huv : ∀ r ∉ S, k r u = k r v) :
    (∑ r, ζ r (k r x)) - (∑ r, ζ r (k r y)) = (∑ r, ζ r (k r u)) - (∑ r, ζ r (k r v)) := by
  classical
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : r ∈ S
  · rw [hxu r h, hyv r h]
  · rw [hxy r h, huv r h, sub_self, sub_self]

/-- A store driven by one row a unit: it agrees with any map on the units shown and stands at any value on a unit outside them. -/
theorem free_drive_fixes_nothing {U V : Type*} [DecidableEq U] (g : U → V) (shown : Set U) (x : U) (hx : x ∉ shown) (v : V) :
    ∃ f : U → V, Set.EqOn f g shown ∧ f x = v := by
  refine ⟨Function.update g x v, fun y hy => ?_, by simp⟩
  have hne : y ≠ x := fun h => hx (h ▸ hy)
  simp [hne]

/-- Where every shown symbol holds the residue `c` on the ring `r`, the move that writes that ring at `c` and carries the others
agrees with the move that carries every ring on the shown symbols, and differs from it wherever a symbol holds another residue. -/
theorem ring_at_one_row_not_told {ι : Type*} [DecidableEq ι] {A : ι → Type*} (shown : Set (∀ i, A i)) (r : ι) (c : A r)
    (h : ∀ s ∈ shown, s r = c) :
    Set.EqOn (fun x : ∀ i, A i => Function.update x r c) id shown ∧
      ∀ x : ∀ i, A i, x r ≠ c → Function.update x r c ≠ x := by
  refine ⟨fun s hs => ?_, fun x hx heq => hx ?_⟩
  · show Function.update s r c = s
    rw [← h s hs, Function.update_eq_self]
  · have h2 := congrFun heq r
    simpa using h2.symm

end Readout

section Heard

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The rows a head hears, weighed a source, are the same rows weighed a symbol by the shares that stand on it. -/
theorem heard_by_symbol {J U : Type*} [Fintype J] [Fintype U] [DecidableEq U] (c : J → U) (p : J → ℝ) (row : U → E) :
    ∑ j, p j • row (c j) = ∑ u, (∑ j ∈ Finset.univ.filter (fun j => c j = u), p j) • row u := by
  simp_rw [Finset.sum_smul]
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := c) (f := fun j => p j • row (c j))]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j hj => ?_
  rw [(Finset.mem_filter.mp hj).2]

/-- A share of one on one symbol hears that symbol's row itself. -/
theorem heard_whole_is_the_row {U : Type*} [Fintype U] [DecidableEq U] (row : U → E) (s : U) :
    ∑ u, (if u = s then (1 : ℝ) else 0) • row u = row s := by
  simp [ite_smul]

/-- A tied face reads the heard rows' term at the gate times the shares' sum of the rows' pairings. -/
theorem heard_score {U : Type*} [Fintype U] (row : U → E) (π : U → ℝ) (g : ℝ) (a : E) :
    ⟪a, g • ∑ u, π u • row u⟫_ℝ = g * ∑ u, π u * ⟪a, row u⟫_ℝ := by
  rw [inner_smul_right, inner_sum]
  simp_rw [inner_smul_right]

/-- A row pairs with itself at least as much as any row no longer than it does. -/
theorem own_row_highest (a u : E) (h : ‖a‖ ≤ ‖u‖) : ⟪a, u⟫_ℝ ≤ ⟪u, u⟫_ℝ :=
  calc ⟪a, u⟫_ℝ ≤ ‖a‖ * ‖u‖ := real_inner_le_norm a u
    _ ≤ ‖u‖ * ‖u‖ := mul_le_mul_of_nonneg_right h (norm_nonneg u)
    _ = ⟪u, u⟫_ℝ := (real_inner_self_eq_norm_mul_norm u).symm

/-- The term `g • v` under a covector `dy`: a step of the gate moves the pairing by `⟨dy, v⟩`, a step of the heard row by
`⟨g • dy, δv⟩`, and the two steps together leave the remainder `δg ⟨dy, δv⟩`. -/
theorem heard_returns (dy v δv : E) (g δg : ℝ) :
    ⟪dy, (g + δg) • (v + δv)⟫_ℝ - ⟪dy, g • v⟫_ℝ = δg * ⟪dy, v⟫_ℝ + ⟪g • dy, δv⟫_ℝ + δg * ⟪dy, δv⟫_ℝ := by
  simp only [inner_smul_right, inner_smul_left, inner_add_right, RCLike.conj_to_real]
  ring

/-- The heard row `Σ_u π_u • E_u` under a covector `dv`: a share's step moves the pairing by `⟨dv, E_u⟩`, a row's step by
`⟨π_u • dv, δE_u⟩`, and the two together leave the remainder `δπ_u ⟨dv, δE_u⟩`. -/
theorem heard_shares_returns {U : Type*} [Fintype U] (row δrow : U → E) (π δπ : U → ℝ) (dv : E) :
    ⟪dv, ∑ u, (π u + δπ u) • (row u + δrow u)⟫_ℝ - ⟪dv, ∑ u, π u • row u⟫_ℝ
      = ∑ u, δπ u * ⟪dv, row u⟫_ℝ + ∑ u, ⟪π u • dv, δrow u⟫_ℝ + ∑ u, δπ u * ⟪dv, δrow u⟫_ℝ := by
  simp only [inner_sum, inner_smul_right, inner_smul_left, inner_add_right, RCLike.conj_to_real]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  ring

/-- Founded at a gate of zero, a step of the heard row alone moves nothing and the gate's step moves the pairing by the covector's
pairing with the heard row (and by the remainder with the row's own step). -/
theorem heard_at_zero_gate (dy v δv : E) (δg : ℝ) :
    ⟪dy, ((0 : ℝ) + δg) • (v + δv)⟫_ℝ - ⟪dy, (0 : ℝ) • v⟫_ℝ = δg * ⟪dy, v⟫_ℝ + δg * ⟪dy, δv⟫_ℝ := by
  rw [heard_returns]
  simp

end Heard

section Budget

/-- Two faces of one place under one budget of mass: the written symbol's mass is at least her face's part of it, so its code is at
most her face's code and the code of the part the gate left her. -/
theorem budget_cost_bounded {g p π : ℝ} (hg : 0 ≤ g) (hg1 : g < 1) (hp : 0 < p) (hπ : 0 ≤ π) :
    Real.log (1 - g) + Real.log p ≤ Real.log ((1 - g) * p + g * π) := by
  have h1 : 0 < 1 - g := by linarith
  rw [← Real.log_mul h1.ne' hp.ne']
  exact (Real.log_le_log_iff (mul_pos h1 hp) (add_pos_of_pos_of_nonneg (mul_pos h1 hp) (mul_nonneg hg hπ))).mpr
    (le_add_of_nonneg_right (mul_nonneg hg hπ))

/-- The gate's step moves the written symbol's mass by the step times the difference of the two faces there. -/
theorem budget_gate_step (g δg p π : ℝ) :
    ((1 - (g + δg)) * p + (g + δg) * π) - ((1 - g) * p + g * π) = δg * (π - p) := by
  ring

/-- A step of her own face moves the written symbol's mass by her part of the budget times the step, whatever the heard face
holds. -/
theorem budget_own_step (g p δp π : ℝ) :
    ((1 - g) * (p + δp) + g * π) - ((1 - g) * p + g * π) = (1 - g) * δp := by
  ring

/-- Where her face gives the written symbol at least what the heard face gives it, a wider gate gives the symbol no more mass. -/
theorem budget_gate_shuts_where_hers_holds {g g' p π : ℝ} (h : π ≤ p) (hg : g ≤ g') :
    (1 - g') * p + g' * π ≤ (1 - g) * p + g * π := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr h)]

/-- A weight that leaks at a rate `A` no greater than a half stays between `A` and `1 − A` whatever the record gave it. -/
theorem record_weight_bounded {A post : ℝ} (hA2 : A ≤ 1 / 2) (h0 : 0 ≤ post) (h1 : post ≤ 1) :
    A ≤ (1 - A) * post + A * (1 - post) ∧ (1 - A) * post + A * (1 - post) ≤ 1 - A := by
  have hA : (0 : ℝ) ≤ 1 - 2 * A := by linarith
  constructor
  · nlinarith [mul_nonneg hA h0]
  · nlinarith [mul_nonneg hA (sub_nonneg.mpr h1)]

end Budget

section Lock

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A probe's lock against a key, twice their pairing less the key's power, is the probe's power less their slip. -/
theorem lock_is_power_less_slip (p k : E) : 2 * ⟪p, k⟫_ℝ - ‖k‖ ^ 2 = ‖p‖ ^ 2 - ‖p - k‖ ^ 2 := by
  rw [norm_sub_sq_real]
  ring

/-- A silent key scores nothing against every probe. -/
theorem lock_silent_key (p : E) : 2 * ⟪p, (0 : E)⟫_ℝ - ‖(0 : E)‖ ^ 2 = 0 := by
  simp

/-- A part of a key that neither its probe nor the rest of the key holds is paid in full: the lock falls by that part's power. -/
theorem lock_key_stray (p k δ : E) (hp : ⟪p, δ⟫_ℝ = 0) (hk : ⟪k, δ⟫_ℝ = 0) :
    2 * ⟪p, k + δ⟫_ℝ - ‖k + δ‖ ^ 2 = (2 * ⟪p, k⟫_ℝ - ‖k‖ ^ 2) - ‖δ‖ ^ 2 := by
  rw [inner_add_right, norm_add_sq_real, hp, hk]
  ring

/-- A part of a probe that a key does not hold moves that key's lock by nothing. -/
theorem lock_probe_stray (p k ε : E) (hk : ⟪ε, k⟫_ℝ = 0) :
    2 * ⟪p + ε, k⟫_ℝ - ‖k‖ ^ 2 = 2 * ⟪p, k⟫_ℝ - ‖k‖ ^ 2 := by
  rw [inner_add_left, hk]
  ring

/-- The same part held by the probe and by the key is a gain of its power. -/
theorem lock_shared_stray (p k δ : E) (hp : ⟪p, δ⟫_ℝ = 0) (hk : ⟪k, δ⟫_ℝ = 0) :
    2 * ⟪p + δ, k + δ⟫_ℝ - ‖k + δ‖ ^ 2 = (2 * ⟪p, k⟫_ℝ - ‖k‖ ^ 2) + ‖δ‖ ^ 2 := by
  have hδk : ⟪δ, k⟫_ℝ = 0 := by rw [real_inner_comm]; exact hk
  rw [inner_add_left, inner_add_right, inner_add_right, norm_add_sq_real, hp, hk, hδk, real_inner_self_eq_norm_sq]
  ring

end Lock

section Pairing

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A class's pairing with a heard row, less the heard row's own power, is the pairing of the two rows' difference with the
heard row. -/
theorem pairing_gap (a u : E) : ⟪a, u⟫_ℝ - ‖u‖ ^ 2 = ⟪a - u, u⟫_ℝ := by
  rw [inner_sub_left, real_inner_self_eq_norm_sq]

/-- A row no louder than the heard row pairs with it at the heard row's own power or under. -/
theorem pairing_own_top (a u : E) (h : ‖a‖ ≤ ‖u‖) : ⟪a, u⟫_ℝ ≤ ‖u‖ ^ 2 := by
  calc ⟪a, u⟫_ℝ ≤ ‖a‖ * ‖u‖ := real_inner_le_norm a u
    _ ≤ ‖u‖ * ‖u‖ := mul_le_mul_of_nonneg_right h (norm_nonneg u)
    _ = ‖u‖ ^ 2 := by ring

/-- Two words that share the rows `c` and differ in one row (`r` the heard word's, `s` the other's): the other's pairing with
the heard word, less the heard word's own power, is the pairing of `s - r` with the heard word. -/
theorem pairing_shared_rows (c r s : E) : ⟪c + s, c + r⟫_ℝ - ‖c + r‖ ^ 2 = ⟪s - r, c + r⟫_ℝ := by
  have h : c + s - (c + r) = s - r := by abel
  rw [pairing_gap, h]

/-- Where the row the two words do not share pairs positively with the heard word, the other word reads above the heard one. -/
theorem pairing_other_above (c r s : E) (h : 0 < ⟪s - r, c + r⟫_ℝ) : ‖c + r‖ ^ 2 < ⟪c + s, c + r⟫_ℝ := by
  have := pairing_shared_rows c r s
  linarith

/-- A second face under one budget of mass: the written symbol's share stands at the gate's share of the second face's or
above, whatever her own face gives it. -/
theorem budget_floor {g p π : ℝ} (hg1 : g ≤ 1) (hp : 0 ≤ p) : g * π ≤ (1 - g) * p + g * π := by
  have : 0 ≤ (1 - g) * p := mul_nonneg (by linarith) hp
  linarith

end Pairing

section SecondFace

/-- The joined shares of the second face under one budget sum to one, whatever the head holds on symbols. -/
theorem second_face_sums {A : Type*} [Fintype A] (p s : A → ℝ) (g : ℝ) (hp : ∑ a, p a = 1) :
    ∑ a, ((1 - g * ∑ b, s b) * p a + g * s a) = 1 := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp]
  ring

/-- A step of the gate moves the written symbol's joined share by the step times what the head holds on it less `σ` times her
face's share. -/
theorem second_face_gate_step (g δg σ p s : ℝ) :
    (1 - (g + δg) * σ) * p + (g + δg) * s - ((1 - g * σ) * p + g * s) = δg * (s - σ * p) := by
  ring

/-- A wider gate gives the written symbol more mass where the head holds more of it than `σ` times her face gives. -/
theorem second_face_gate_opens {g g' σ p s : ℝ} (h : σ * p < s) (hg : g < g') :
    (1 - g * σ) * p + g * s < (1 - g' * σ) * p + g' * s := by
  nlinarith [mul_pos (sub_pos.mpr hg) (sub_pos.mpr h)]

/-- A step of the share on the written symbol's own source moves its joined share by the gate times the step times `1 − p`. -/
theorem second_face_share_written (g σ p s δ : ℝ) :
    (1 - g * (σ + δ)) * p + g * (s + δ) - ((1 - g * σ) * p + g * s) = g * δ * (1 - p) := by
  ring

/-- A step of the share on another symbol's source moves the written symbol's joined share by minus the gate times the step
times `p`. -/
theorem second_face_share_other (g σ p s δ : ℝ) :
    (1 - g * (σ + δ)) * p + g * s - ((1 - g * σ) * p + g * s) = -(g * δ * p) := by
  ring

/-- Where her face keeps a part `ε` of the budget, the written symbol keeps `ε` of her face's share. -/
theorem second_face_keeps_a_grain {g σ p s ε : ℝ} (hgs : 0 ≤ g * s) (hp : 0 ≤ p) (hε : ε ≤ 1 - g * σ) :
    ε * p ≤ (1 - g * σ) * p + g * s := by
  have : ε * p ≤ (1 - g * σ) * p := mul_le_mul_of_nonneg_right hε hp
  linarith

/-- Her face's part of the joined share stands between nothing and one. -/
theorem second_face_her_share {g σ p s : ℝ} (hw : 0 ≤ 1 - g * σ) (hp : 0 ≤ p) (hgs : 0 ≤ g * s)
    (hq : 0 < (1 - g * σ) * p + g * s) :
    0 ≤ (1 - g * σ) * p / ((1 - g * σ) * p + g * s) ∧ (1 - g * σ) * p / ((1 - g * σ) * p + g * s) ≤ 1 := by
  refine ⟨div_nonneg (mul_nonneg hw hp) hq.le, ?_⟩
  rw [div_le_one hq]
  linarith

/-- At a gate of zero her face's part of the joined share is one. -/
theorem second_face_her_share_at_zero {p : ℝ} (hp : p ≠ 0) (σ s : ℝ) :
    (1 - 0 * σ) * p / ((1 - 0 * σ) * p + 0 * s) = 1 := by
  simp [hp]

/-- Held as a share, the gate's covector has no bound: where the head holds all on symbols and nothing on the written one, the
joined share's rate by the gate over the joined share is `1 / (1 − g)`, whatever her face gives the symbol. -/
theorem second_face_share_covector_at_a_miss {g p : ℝ} (hg : 1 - g ≠ 0) (hp : p ≠ 0) :
    (1 * p - 0) / ((1 - g * 1) * p + g * 0) = 1 / (1 - g) := by
  have h : (1 - g * 1) * p + g * 0 = (1 - g) * p := by ring
  rw [h, sub_zero, one_mul, div_eq_div_iff (mul_ne_zero hg hp) hg]
  ring

/-- Held as the logit of a two-receiver face, the budget's covector stands within the joined share: with `g (1 − g)` the rate of
a two-way share by its logit, `|g (1 − g) (σ p − s)| ≤ (1 − g σ) p + g s`, so the code's covector on the logit is within one at
every gate, whatever either face gives the written symbol. -/
theorem second_face_logit_bounded {g σ p s : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hσ1 : σ ≤ 1) (hp : 0 ≤ p)
    (hs : 0 ≤ s) : |g * (1 - g) * (σ * p - s)| ≤ (1 - g * σ) * p + g * s := by
  have h1g : 0 ≤ 1 - g := sub_nonneg.mpr hg1
  have h1σ : 0 ≤ 1 - σ := sub_nonneg.mpr hσ1
  have hgg : 0 ≤ g * (1 - g) := mul_nonneg hg0 h1g
  have hA : 0 ≤ p * ((1 - g) * (1 - g)) := mul_nonneg hp (mul_nonneg h1g h1g)
  have hB : 0 ≤ p * ((1 - σ) * (g * (2 - g))) := mul_nonneg hp (mul_nonneg h1σ (mul_nonneg hg0 (by linarith)))
  have hC : 0 ≤ g * s := mul_nonneg hg0 hs
  have hD : 0 ≤ g * (1 - g) * s := mul_nonneg hgg hs
  have hE : 0 ≤ p * (g * g * (1 - σ)) := mul_nonneg hp (mul_nonneg (mul_nonneg hg0 hg0) h1σ)
  have hF : 0 ≤ p * ((1 - g) * (1 + g)) := mul_nonneg hp (mul_nonneg h1g (by linarith))
  have hG : 0 ≤ g * g * s := mul_nonneg (mul_nonneg hg0 hg0) hs
  rw [abs_le]
  constructor <;> nlinarith [hA, hB, hC, hD, hE, hF, hG]

/-- Where the head holds all on symbols, the budget's covector is the heard face's prior share of the budget less its share of
the written symbol's joined mass. -/
theorem second_face_logit_prior_less_posterior {g p s : ℝ} (hq : (1 - g) * p + g * s ≠ 0) :
    g * (1 - g) * (p - s) / ((1 - g) * p + g * s) = g - g * s / ((1 - g) * p + g * s) := by
  field_simp
  ring

/-- Where the two faces give the written symbol alike (the head holds all on symbols and `s = p`), the budget's covector is
nothing at every gate: a place both faces carry says nothing of the split. -/
theorem second_face_logit_silent_at_a_tie (g p : ℝ) : g * (1 - g) * (1 * p - p) = 0 := by
  ring

/-- Where the head holds all on symbols and nothing on the written one, the budget's covector over the joined share is the heard
face's whole share `g`, whatever her face gives the symbol: such a place shuts the split by its share however unsure she is. -/
theorem second_face_logit_at_a_silent_head {g p : ℝ} (hg : 1 - g ≠ 0) (hp : p ≠ 0) :
    g * (1 - g) * (1 * p - 0) / ((1 - g * 1) * p + g * 0) = g := by
  have h : (1 - g * 1) * p + g * 0 = (1 - g) * p := by ring
  rw [h, sub_zero, one_mul, div_eq_iff (mul_ne_zero hg hp)]
  ring

/-- Strictly inside the budget, a place opens the split (its covector is under zero) exactly where the head holds more of the
written symbol than `σ` times her face gives. -/
theorem second_face_logit_opens_iff {g σ p s : ℝ} (hg0 : 0 < g) (hg1 : g < 1) :
    g * (1 - g) * (σ * p - s) < 0 ↔ σ * p < s := by
  have hgg : 0 < g * (1 - g) := mul_pos hg0 (sub_pos.mpr hg1)
  constructor
  · intro h
    by_contra hn
    have : 0 ≤ g * (1 - g) * (σ * p - s) := mul_nonneg hgg.le (sub_nonneg.mpr (not_lt.mp hn))
    linarith
  · intro h
    exact mul_neg_of_pos_of_neg hgg (sub_neg.mpr h)

/-- Her face's part of the joined share at the written symbol falls as the split opens, wherever the head holds anything of that
symbol (the head's shares all on symbols): the scale her own deposit takes under the join. -/
theorem second_face_her_share_falls {g g' p s : ℝ} (hg0 : 0 ≤ g) (hgg : g < g') (hg1 : g' ≤ 1) (hp : 0 < p) (hs : 0 < s) :
    (1 - g') * p / ((1 - g') * p + g' * s) < (1 - g) * p / ((1 - g) * p + g * s) := by
  have hq : 0 < (1 - g) * p + g * s := by
    have h1 : 0 ≤ g * s := mul_nonneg hg0 hs.le
    have h2 : 0 < (1 - g) * p := mul_pos (by linarith) hp
    linarith
  have hq' : 0 < (1 - g') * p + g' * s := by
    have h1 : 0 ≤ (1 - g') * p := mul_nonneg (by linarith) hp.le
    have h2 : 0 < g' * s := mul_pos (by linarith) hs
    linarith
  rw [div_lt_div_iff₀ hq' hq]
  have key : (1 - g) * p * ((1 - g') * p + g' * s) - (1 - g') * p * ((1 - g) * p + g * s) = (g' - g) * (p * s) := by ring
  have hpos : 0 < (g' - g) * (p * s) := mul_pos (by linarith) (mul_pos hp hs)
  linarith

end SecondFace

end Holonics.HNN.MoveSpan
