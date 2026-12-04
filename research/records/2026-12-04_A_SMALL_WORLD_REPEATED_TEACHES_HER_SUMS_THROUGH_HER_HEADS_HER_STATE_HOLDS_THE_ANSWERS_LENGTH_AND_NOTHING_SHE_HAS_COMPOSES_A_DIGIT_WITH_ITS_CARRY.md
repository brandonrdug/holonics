# A small world repeated teaches her sums through her heads, her state holds the answer's length, and nothing she has composes a digit with its carry

Refs #404. Status: [measured, December 4 evening, the lead (PC thread); reads of her network at the places where she writes, on saved
states; two dwells on the card; no arm of the line]. Owners it reads: `crates/engine/src/contact.rs` (`strand_gates`, `strand_pumps`,
`strand_open_rows`), `crates/engine/src/carry.rs` (`carry_gate_pumped`), `crates/athena/src/ruler/tension.rs` (`read-strand-states`,
`try-passes`); the formal library's `Objects/RelativeCompleteness`. Receipts: [`receipts/2026-12-04_structure/`](receipts/2026-12-04_structure/),
with the ledger of parts from November 1 ([`ledger.md`](receipts/2026-12-04_structure/ledger.md)).

## 0. Correction (December 4, 22:05 UTC): the dwell measured another regime

The held sums of §2 to §6 were scored with `write-forms`, which reads her as `try-passes` trains her, each record with half its places
masked. Written by `write-next`, the writer every panel of the line uses, the same 96 held sums stand at **93 of 96 whole on line L's
step-74 state before any dwell** (the last digit right in 96, three-place answers included: `42 + 60 = 102`, `92 + 61 = 153`,
`97 + 9 = 106`), and at **0 of 96 after the dwell's pass 125** (`receipts/2026-12-04_structure/held96_write_next.out`). The dwell moved her
into the regime its scoring writer reads and wrecked the writing she had. So §2's "0 → 63", §3's heads, §5's length and §6's junctions
describe that regime, not her line's failures, and are withdrawn as statements about her line; the near-field dwell and the stop read
that followed in the thread read the same regime. The November 17 dwell (2 → 86 of 96) was scored with `write-forms` too. What stands:
the ledger (§1), the circles' structure (§4, a property of the state), and line L's own writes.

## 1. The ledger

Every part built from November 1 to today, with the role it was built for, the partial it showed and why its instance fell short as its
record states ([`ledger.md`](receipts/2026-12-04_structure/ledger.md)). One role returns under new names: hold a value across places
nobody writes and compose it where it is needed (the carried contact, the carry as a turn, the circle bank, the pumped carry, crossing
triads, the closed face, the keyed pair product, the unit bank, the ring, the write-back, founded triads, junctions at every place). Each
was founded at zero beside a trained field, trained only through her face at the field's rate, judged by whole-row counts inside a
scatter of 0 to 8 of 56, and given a local cause when it missed. Partials that were dropped and never carried forward: the closed face
(units digit 2.674 → 0.860 nats, a CPU trial the card refuses), the keyed pair product (2.33 → 1.60), the pumped carry's held order on a
planted read (0.9964 against 0.3568), the ring's place pivots (0.99), the write-back's closure at its site (0.473 against 0.345). The one
reading of learning from a small world by repetition is the dwell of November 17 (2 → 86 of 96 held sums), and the line has read each
piece of its store once since.

## 2. The dwell, repeated

Line L's step-74 end state, `try-passes` over the same 3,923 short sums, 100 records a section, 150 passes (6,000 sections, 12 minutes
of the card). Her density at the written last digit of 486 strictly held sums: 0.064, 0.319, 0.900, 0.893, 0.940, 0.922, 0.930 at passes
0, 25, 50, …, 150. Her writes on the 96 held sums (`held96_dwell_*.out`): 0 whole before (`58 + 7 =` → `32 + 1`), 53 at pass 75, 63 at
pass 125, the last digit the reference's in 87. What remains is the answer's length: `62 + 51 = 13` (113), `38 + 67 = 95` (105),
`31 + 81 = 12` (112), `8 + 98 = 19` (106), `1 + 7 = 88` (8). Passes 25, 50 and 150 of the saves were lost to a shell quoting error of
the lead's; passes 75 to 125 stand.

## 3. What changed in her: her heads

Each answer digit's contact rows by tick and head (`paths.py` on `read-strand-states … rows`), the share each row gives the operand digits.
At the last tick, before the dwell: head 0 0.84, head 1 0.28, head 2 0.26, head 3 0.49, the rest on `=`, the spaces and the answer
already written. After: 0.98, 0.80, 0.46, 0.66. The dwell recruited her heads from the signs onto the operands (`paths_p0.out`,
`paths_p125.out`).

## 4. What did not change: her circles

Her 544 carry circles are pumped (the head line's pump word is 1), so a site's move is `Q → γQ + η conj(Q)` and its hold along the locked
axis is `|γ| + |η|` (`read-strand-states` now writes `pumps_{tick}.i64` beside the gates; `hold.py`). On the held sums and on the worked
chains, at the line's state and after the dwell alike: 14 circles are clocks (`|γ|` 0.99 and more, the same at every site, `η` zero); the
other 530 hold a median 0.70 a place along their axis, and the strongest hold at every site is 0.988, the same circle's at every site. No
circle's hold is opened by what stands at the site, before or after the dwell. In the formal library's terms (`Objects/RelativeCompleteness`,
`ricci_fails`) the content-bearing fibre is a decaying interior; what persists is content-blind. A read of `γ` alone (`survival_gamma_only.out`)
had put the median at 0.34; it left out the pump.

## 5. Her state holds the answer's length; the digit with its carry is not formed

A ridge readout of her read after each tick, fitted on half of the 3,923 fitted sums and read on the other half (`length_presence.py`):
- at the answer's first place, its length (one, two or three places) reads 0.97 to 0.98 (the majority 0.69, shuffled labels 0.70);
- at its second place, whether that place is the tens or the units reads 1.000;
- the digit that stands there reads 0.40 to 0.48, and the tens digit of a three-place answer, `(a₁ + b₁ + c₀) mod 10`, 0.49 before the
  dwell and 0.54 after.
She knows where she is in the answer and what length it has; what she does not form is two operand digits and a carry composed at one place.

## 6. A junction at every place under the dwell

The same dwell from the same state with 224 crossing triads grown on it (no key, legs drawn, return at zero). Last-digit density 0.937 at
pass 150 against 0.930; held sums whole 65 (pass 125) and 60 (pass 150) against 63; the tens digit of three-place answers 0.542 against
0.542; with the junctions' return zeroed at pass 150, 59 whole against 60. Her writes with them: `42 + 60 = 92` (102), `62 + 51 = 93` (113),
`97 + 9 = 96` (106). The junctions, with legs drawn at random from her read, do not learn the composition.

## 7. What it decides

- Repetition of a small world teaches her, and it does so through her heads (contacts), in minutes of the card.
- The composition of digits with a carry at a place is what none of her parts forms: not her heads (they gather), not her circles (no
  content opens a hold), not junctions whose legs are drawn.
- The record of December 3 read her digits as an open arc in her encodings and a ten-sided ring in her states where a sum uses them as
  residues. A junction composes digits exactly where its legs read them as ring characters, `α β γ = e^{2πi(a + b + c)/10}`
  (`agent-inferred`); hers are drawn, and nothing locates them on the ring her states form. That is the candidate, held until it is weighed.

## 8. What this could repeat

- **A part by command.** What differs: nothing was founded into the line; two dwells and reads on saved states, each with its question
  named before it ran.
- **A claim from one factor.** The circles' hold was first read from `γ` alone and stated at 0.34; the pump term was read before this record.
