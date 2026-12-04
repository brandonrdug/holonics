# The line is saturated, a reader of her size codes her text lower in minutes, what holds her is how she reads, and long arithmetic took her plain answers

Refs #404. Status: [measured, December 4, the lead (PC thread); her writes and reads on the card from the control line's states; the
reference readers are rulers, trained and read on the card, never a part of the machine; four arms scored against guesses fixed before
their first step]. Owners it reads or writes: `crates/engine/src/passage.rs` (`Cut::next`, `Cut::take`: the hop),
`crates/engine/src/learner.rs` (`StorePass::hop`), `crates/athena/src/store.rs` (`set-hop`), `crates/athena/src/ruler/tension.rs`
(`read-strand-tension`), `crates/engine/src/carry.rs` (the triads). Receipts:
[`receipts/2026-12-04_reference_readers/`](receipts/2026-12-04_reference_readers/).

## 1. Her writes, first

At the control's step 54, on its fixed panels (every row in the receipts):

- Prose, after "The old bridge over the river had stood for a hundred years, and every morning": `and taking a home same. The old bridge
  opens and saying air, not in which it'll taking those all the bridges.`
- The plain panel's bare products: `7 * 3 =` → 25, 27, 23, 25, 25; `8 * 7 =` → 54, 56, 54. Inside a worked chain the same facts stand
  right (`3 * 7 = 21`, `7 * 7 = 49`).
- Worked chains 12 of 56 whole; they break at a carry's sum (`24 + 1 = 24`, `14 + 1 = 14`) or a fact (`4 * 4 = 14`).
- Sums: `353 + 92 = 455`, `419 + 532 = 841`, `2 + 8 = 9`.

## 2. Her arithmetic since long arithmetic

The plain panel (`probe/X/panel_x_w.tsv`, 32 rows a kind, 64 for sums and differences), whole writes:

| state | sums | differences | × 1 place | × 2 | × 3 | × 4 | × 5 |
|---|---|---|---|---|---|---|---|
| December 2 (Z6; terrain `drawn cross shown mixed code`) | 54 | 56 | 22 | 27 | 20 | 6 | 5 |
| this line, step 1 (terrain with `worked rules binary`) | 49 | 49 | 5 | 1 | 0 | 0 | 0 |
| step 54 | 40 | 56 | 2 | 0 | 0 | 0 | 0 |
| steps 45 to 54, total of ten | 439 | 495 | 77 | 7 | 0 | 0 | 0 |

With the word `worked` a product's record is its worked chain, so a product of two or more places has had no plain answer in her diet
since; she now writes every one long-hand (`65 * 8 =` → `65 * 8 + 0 | 5 * 8 = 40 | …`), and her bare one-place facts and her sums fell
with the plain worlds' share. Brandon read it before the lead did (18:45 UTC).

## 3. The line is saturated

Her code on the store's held rows (`store600`: 604 rows cut from the held documents of seven slices, 108,105 places, each row read whole by
two streams as her writer reads it) at the control's step means: 1.3525 (step 5), 1.3470 (10), 1.3405 (20), 1.3418 (30), 1.3369 (36),
1.3364 (44), nats a place; the six streams flat at 0.77 to 0.78. From step 45 the held rows rose to 1.3554 at step 51 as her pass moved on
through its documents.

## 4. A reader of her size

The ruler (`ruler_lm.py`): a byte reader with 4 layers at width 192 (1.88 M entries; hers 2.54 M), causal attention over 256 bytes, an MLP
at each place, trained on the store's training slices at her sections' region shares and read on the same held rows, each row's places
after its first with the row's own prefix as context. 262 M bytes take two minutes on the card; her pass reads about 16,000 compared places
a second, the reader about 2 million bytes.

| reader (262 M bytes unless named) | entries | store600 |
|---|---|---|
| hers, control step 44 (weeks of laps) | 2.54 M | 1.3364 |
| 4 layers, width 192 | 1.88 M | 1.2598 |
| the same over 1.05 G bytes | 1.88 M | 1.2059 |
| one block iterated four times, width 384 | 1.97 M | 1.2738 |
| no per-place product, width 336 | 1.99 M | 1.4554 |
| width 384 / 8 layers at width 384 | 7.30 M / 14.4 M | 1.1469 / 1.0992 |

The per-place product's form at the first reader's entries: a junction of three legs with no key 1.2470, keyed 1.2558, a lock
`a ⊙ relu(g)` 1.2593, a pair 1.2672, the MLP 1.2598.

Along a row (`by_place.py`) her code against the reader's, by the octave of a place's context: 1 place 3.107 / 3.108; 2–3 places 2.518 /
2.288; 4–7 1.903 / 1.751; 8–15 1.688 / 1.576; 16–31 1.547 / 1.457; 32–63 1.375 / 1.295; 64–127 1.249 / 1.174; 128 and more 1.178 /
1.117. Taking the product out of a reader costs it about 0.19 at every length (2.481 at 2–3 places, 1.293 at 128 and more), so her gap,
largest where a row is young, does not have that shape; past eight places she stands under the reader with no product.

## 5. Arms X and Y: a junction at every place

224 crossing triads with no key (`c^T = α β γ` at every place, legs drawn, return at zero, every face the state's) grown on the control's
step-44 end state: 402,752 entries; a section 1.38 s against 0.99.

- **Arm X** (rate `2^(−12)`), guess ≥ 0.008 under on store600 at steps 52 to 54: **a miss**, +0.0007. Over steps 45 to 54 the streams
  stood 0.011 under and the one-digit facts' every-digit top 0.025 higher, unguessed. With the return zeroed at step 54 the held text moved
  0.0006: the junctions' own output stayed near nothing.
- **Arm Y** (the junctions' entries at their own rate `2^(−9)`, the per-entry `rates` line), guess ≥ 0.005 under: stopped at step 50,
  **a miss**, +0.0009 over steps 45 to 50. Its junctions then carried the one-digit products' code (0.034 nats there with them against
  without) and cost the text 0.001.

The junction at each place serves products, not her text: her field already holds products at a place by other routes (`agent-inferred`:
the circles' gated drives, the pair across strand mates), and what the reader without one lacks is not what she lacks.

## 6. How she reads

The same reader on the same bytes, each change alone, at a constant rate as hers is:

| how the reader reads | constant rate | a rate that cools |
|---|---|---|
| each window drawn anywhere | 1.3415 | 1.2598 |
| each slice from eight current documents in turn | 1.4391 | |
| each slice from one current document read to its end (her pass) | 1.5008 | 1.4058 |
| each slice in its file's order | 1.5363 | 1.4368 |

At one current document a slice the reader's code on what it reads stands at 1.18 to 1.35 while the held rows stand at 1.50: it tracks
the document in hand. Her pass reads each slice's pieces on a golden walk (`StorePass::slice_walk`), each piece to its end, and joins a
section's consecutive stretches of a slice whole (`joined whole`), so a section's text stands in a few documents.

**The hop** (built: `StorePass::hop`, `set-hop`, the test `a_hopping_pass_reads_each_stretch_at_a_keyed_place_of_its_walks_next_piece`):
each stretch of a slice is read at a keyed place inside the next piece of the slice's walk, `mix(seed, d ⊕ HOP_KEY)` over the places
where the least context and one place more still fit, and closes the piece's visit, so none joins the next. Without the word the cut is
as before: build e5x7 reproduces the control's step 45, 30 of 30 sections equal.

**Arm Z** (the control's step-44 end state with `hop`), guess ≥ 0.010 under on store600 at steps 52 to 54: **held**. The held rows, Z
against the control: 1.3289 / 1.3407 (step 45), 1.3236 / 1.3446, 1.3215 / 1.3488, 1.3212 / 1.3492, 1.3191 / 1.3535, 1.3195 / 1.3542,
1.3181 / 1.3554, 1.3171 / 1.3462, 1.3162 / 1.3463, 1.3155 / 1.3449: 0.030 under at steps 52 to 54, under at every slice and every step,
and 0.021 under the least the control reached. Her writes did not yet move: on the long panel (160 writes of 96 places) 71% of the words
stand in their slice's lexicon in both, and 18 writes loop against the control's 22; worked chains whole 108 against 83 over the ten
steps; the plain panel's one-place products 120 against 77 of 320, its sums 433 against 439.

## 7. Arm W: December 2's terrain

The control's step-44 end state with its terrain's words `worked rules binary` removed, so the terrain is December 2's
(`drawn cross shown mixed code`): a product's record is its plain answer again. Guess (fixed before its first step), the sums of steps 52
to 54 against the control's: one-place products at least 15 more, two-place at least 30 more, sums at least 15 more. **Held**: 67 against
24, 66 against 2, 164 against 127. The plain panel by step:

| step | sums | differences | × 1 | × 2 | × 3 | × 4 | × 5 |
|---|---|---|---|---|---|---|---|
| 45 | 44 | 50 | 7 | 8 | 5 | 7 | 2 |
| 48 | 55 | 51 | 19 | 19 | 9 | 7 | 5 |
| 51 | 53 | 52 | 21 | 21 | 13 | 7 | 4 |
| 54 | 56 | 57 | 20 | 21 | 16 | 5 | 4 |

Her writes at step 54: `522 * 4 =` → `2088`, `49 * 5 =` → `245`, `8 * 7 =` → `56`, `65 * 8 =` → `540`, `899 * 6 =` → `5974`, and
`7 * 3 =` still `29`. What it costs: worked chains whole 2 to 7 of 56 a step (the control 3 to 12); her held text, prose and moves as the
control's.

## 8. What it decides

- Her level on text is set by how she reads before any part: a reader of her size, reading as she reads, stands 0.16 nats a byte
  over the same reader drawing each window anywhere, and her own held text fell 0.030 in ten steps when her pass hopped. The hop is a law
  of her pass (the theory's "a lap rereads, and the machine's own navigation chooses what it reads next", THE_ENGINE §11), its first
  form a keyed draw; the navigation that chooses by her own tension is the next form.
- Long arithmetic, written as the worked world wrote it, took her plain answers: the plain world's products are its terrain's, and with
  them back her plain panel stands at December 2's within ten steps. The worked chains' gain on long products (their reason, the unfolding
  record) did not pay for what they displaced.
- A junction at every place serves products and not her text, at her rate or its own.
- The line takes both changes: December 2's terrain and the hop, from arm W's step 54 (`lineL/L54`), read every step on the plain panel,
  the chains, the held text and the streams, and every fifth on prose and the long panel.
- Not yet read: whether the held text's fall reaches her words over more steps; a reader's rate that cools against hers (0.08 on the
  reader), which is gap 3.

## 9. What this could repeat

- **A ruler standing in for the machine.** What differs: the readers measure where her size and her text place a level and which way of
  reading carries it; no reader's routine enters her, and the change taken is a law of her own pass.
- **Judging by nats.** What differs, from Brandon's correction of 18:42 UTC: every arm's report opens with her writes on the fixed panels,
  and the code is read beside them.
