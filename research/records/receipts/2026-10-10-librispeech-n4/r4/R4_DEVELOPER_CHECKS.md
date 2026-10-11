# R4 developer checks: the endpoint news face (the LibriSpeech record §17, R4, revised on review)

These are developer checks in the worktree's own target (`.local/target`), each run once on the reviewed source candidate
(patch sha256 `df5d21ed71dda9513727f147bd3ad32adc126905c7889c8d2e75884c08cf9adc` on `54ff6009b`). They were enclosed
under S6: the slice `holonics-dev-opus.slice` at `2³³` with swap 0, read back before launch, the job admitted before
native work, four Cargo jobs and four test threads. Launched after the independent S7 validation's release (Codex
d171b59a), and announced before each run.

| Stage | Deadline | Exit | Wall (ns) | Job peak (bytes) | Cap (bytes) | Slice memory.events | Note |
|---|---|---|---|---|---|---|---|
| gate | 240 s | 0 | 55167760184 | 3598999552 | 4294967296 | all zero | check ok (14466 ms), guard lints ok (18822 ms), guard doctests ok (21832 ms) |
| targeted tests | 180 s | 0 | 68359651205 | 4443643904 | 7516192768 | all zero | 77 passed, 0 failed (filters `hnn::tests::{news_face, moment, encoding, receiving, keys}`) |

Both runs were quiescent after stop. The logs and enclosure readbacks are beside this file. No unchanged retry ran, and
no deadline was raised.

What the new test (`a_driven_transcript_endpoint_reads_its_news_against_the_executed_free_read`) establishes, on the
transcript fixture:
- **Untouched.** The free read leaves the participant's (field, current, handles) and its constitution equal, and
  `R_T y°` equals its returned logits.
- **Bound with its stage.** The stage binds the executed free read of its own producer (`stage_endpoint_news`).
- **Refused:**
  - a refine between stage and arrival (not the first handle, another opening);
  - an arrival on another source moment (the case opens a new moment, so the first-handle guard can refuse it before the
    moment guard; this is not isolated coverage of the moment guard);
  - a free read under `Reception::Rest` against an arrival under the carry.
- **Read.** The receipt's news is `y − y°`, `r = W f − v`, the predicted logits are `R_T(y° + W f)`, and
  `reached_free = +G r`.
- **Deposit.** A training pair deposits `(f, v)` once under the contact's law, and a held pair leaves the contact equal.
- **The aeon close.** At least one arrival crossed an aeon close and was admitted on the opening released by the
  retained collapse. The lift advanced.
- **Frozen.** The transcript's producer stayed frozen throughout.

The existing R3 endpoint tests (`a_driven_transcript_pairs_at_the_endpoint_with_its_producer_frozen`,
`an_endpoint_contact_binds_stages_decodes_and_deposits_once`) and the recorded-news tests still pass with the slot's new
reception and moment fields.

Not established here:
- the case of `Rest` against `Carry` with an absent carried change, where only the recorded policy separates them; it is
  not reachable in this bench;
- the full test suite, the GPU suite and Lean;
- any corpus, capability or benefit claim.

S8 is not run.
