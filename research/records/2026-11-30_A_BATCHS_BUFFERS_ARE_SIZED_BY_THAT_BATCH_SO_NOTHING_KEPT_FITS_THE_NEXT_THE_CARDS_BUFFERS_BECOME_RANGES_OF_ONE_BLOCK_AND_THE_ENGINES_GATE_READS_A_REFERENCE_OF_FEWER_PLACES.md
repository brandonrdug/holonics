# A batch's buffers are sized by that batch, so nothing kept fits the next: the card's buffers become ranges of one block, and the engine's gate reads a reference of fewer places

November 30. Refs #404, #407. It continues [the record of the lap's time](2026-11-29_A_LAP_TOOK_38_MINUTES_ON_NOVEMBER_24_AND_93_ON_NOVEMBER_29_A_THIRD_OF_A_SECTION_WAS_THE_LEVELS_FACE_ON_THE_HOST_WITH_THE_CARD_IDLE_AND_THE_FACE_IS_NOW_READ_ONCE_AN_EPOCH_WITH_ITS_SUMS_IN_64_BITS.md),
which left the pool's takes at 170 ms of a section of 1,340 ms. Receipts:
[`receipts/2026-11-30_card_block/`](receipts/2026-11-30_card_block/). Counts and times only.

Computational object: the helical pair interaction. Both changes are schedules of a realization: where the card's octets stand
and how many places a gate reads. Neither touches a law of the six objects, and every bit a section computes is kept.

## 1. What the profile reads

The lead's profiled run of 20 sections of the store line (November 29, from the arm W142b's state at 2,000 sections; the ruler
`pool_profile.py`, its output in `tables.txt`):

| A section | Count |
|---|---|
| batches | 6.35 (127 over the 20) |
| takes of a buffer | 5,450 |
| served by a kept buffer of the class | 5,151 |
| served by a longer kept buffer | 105 |
| allocated | 193.8, of them 86.1 at a take that passed the budget and 107.8 at one that did not |
| kept buffers freed | 150.7 |
| octets allocated, freed | 12.89 GiB, 12.26 GiB |
| the driver's time for them, under the profile | 211 ms |

By size, a buffer of 256 MiB or more was allocated at 284 of its 637 takes, and one of 64 to 256 MiB at 848 of 2,708; under 1 MiB
at 1,454 of 67,694. The live set's largest value was 14.80 GB (at the face's launch) over a batch budget of 13.63 GB.

## 2. Why nothing kept fits

Four terms compose it, each read in `resident.rs`:

- **A batch fills the budget.** The run cuts a section into batches whose counted stores take the budget whole, 6.35 of them.
- **A buffer's length is its batch's.** The stores are heads by pairs, sites by the carry's planes, a region's rows: each batch
  asks other lengths than the last.
- **A kept buffer serves only a request of its class.** A class is a multiple of an eighth of the power of two above a length;
  a kept buffer serves a request whose class is its own or down to half of it. A store that grew past its last length finds none.
- **The live set passes the budget.** The classes add about a twelfth to every length (a class's excess is even over one step),
  and 13.67 GB of asked lengths stand as 14.80 GB (the 13.67 is the classes' mean excess taken off, not a read). At the peak
  the kept buffers are freed to make room, the largest first and at times down to the smallest (the profile counts frees of
  buffers of 4, 8 and 12 octets, and 50 frees a section of buffers under 1 MiB, which come only after every larger kept buffer
  is gone), and what the next phase or the next batch asks is allocated again. The 107.8 allocations a section at a take under
  no pressure are read as that (`agent-inferred`: a buffer freed at a peak and asked for after it), beside lengths that grew
  past their kept class; the profile does not part the two.

Each free also drains the stream: a card buffer's drop synchronizes before the driver releases its address, so that no launch in
flight reads a released buffer. The host waits there 150.7 times a section. That wait was not read alone.

The history of the pool: buffers were first kept and reused on November 1 (a batch's 60 allocations and frees took 42% of the
card's time); on November 5 a kept buffer up to twice the class served, and the budget freed the largest kept buffers one at a
time; on November 13 (P58) a longer kept buffer served a plain take under pressure. Each answered a miss of the match. The store
line's batches each fill the budget (6.2 a section from November 26, where there were 4), and there no match can help: at the
peak there is nothing kept to match.

## 3. The block

`crates/engine-cuda/src/hnn/resident.rs`: `Ranges`, `Block`, `Resident::take_with`, `Resident::open_block`, `Pooled`'s drop;
`Card::span` and `DeviceBuffer::span` give a range as a buffer of the card.

- The first request that is a visible share of the budget (one part in 1,024 or more) opens the block: every kept buffer is
  released, and one allocation is made of the budget and half the margin, less what the driver's live buffers hold.
- A take is the lowest free range that holds the length asked, from its low end; a request under one part in 1,024 of the block
  takes the highest, from its high end. A returned range joins the free ranges it touches. The driver is called at neither.
- A range has the length asked in whole memset words (four elements), and no class. A buffer's length was read in one place of
  the workspace, the zeroing of a zeroed take, which now zeroes the length asked; the reads of a whole buffer off the card (the
  carry's gates, a tick's spread, a batch's status) index inside the length asked.
- What the block cannot hold goes to the kept buffers and the driver as before, with what the block left of the budget as their
  budget (none, so a spilled buffer is freed at the next spill that does not match it).
- The contents of a taken buffer stay undefined and the stream's order still keeps a queued launch's operand from being
  overwritten before it is read: a range is reused sooner than a kept buffer was, under the same order.

Why half the margin joins the block (`agent-inferred`): the margin of 1 GiB stood beside a batch's counted stores for what the
count leaves out and for the classes' excess, and the live set already stood 1.17 GB over the budget inside it. A range has no
class, so the excess's share of the margin is the block's and the rest stays the driver's. The profile's new line
(`FIELD_PROFILE_BLOCK octets served peak refused refused_octets free_at_refusal longest_at_refusal`) reads whether that is so.

Why two ends: a range is placed by address, and one long-lived small buffer among a batch's stores would split the room the next
batch's largest store needs (2.09 GB for one buffer here). The lifetimes nest, a run's lists under a batch's stores under a tick's
scratch, so the low end is laid and returned in order; the small buffers, the only ones a slot table or an upload holds across
batches, stand at the other end. One part in 1,024 is a choice, not a law.

What it could repeat: "a refusal answered with a larger limit" (the lessons, item 9). The block is not a larger budget: the
run's batches are cut by the same budget, and the block's size is the budget and the part of the margin the classes used.

## 4. The engine's gate

The gate of the build gated on November 30 took 28.7 minutes: parity 505.5 s, reproduction 22.1 s, and the held read 1,197.2 s,
11 slices of 20,000 places at about 115 s. Three builds were gated that evening. The gate asks whether a build's read gives the
bits the line's read gave, never what the line's level is, so `tools/gate_engine.sh` now lets a gate that ends EQUAL write its
build's read of fewer places from the same mean (`REF_PLACES`, `REF_OUT`), and later gates read that many against it. A slice is
cut from its first stretch until its count, and every kind of read runs on every slice, so 2,000 places are the first tenth of
each slice through the same code: about 12 s a slice by the count, 2.5 minutes for the read and 11 to 12 for the gate. The
script's header states the chain of equality and what the short read cannot see; `tools/test_gate_engine.py` holds the rule on a
stand-in for the build (5 controls, in gate 1).

## 5. The guess

`GUESS_block.txt`, fixed at 01:20 UTC before any run with the block: its peak 13.67 GB (0.65 on 13.3 to 14.0); under 10 refusals a
section (0.6) where 193.8 are allocated now; the section 0.15 to 0.25 s shorter in one hold (0.6), a miss under 0.08 s. The block
stays where gate 3 reads EQUAL and the section is 0.08 s shorter or more.

## 6. Not checked

- The take and the return through the block have run on no card. Here the ranges' two host tests pass, and gate 1 passes against a
  stand-in for the driver.
- The gate's read against a reference has run only on the stand-in; its time is a count, not a read.
- A kernel that wrote past the length it asked, inside its class, would have gone unseen until now and would write into the next
  range. None is known. Gate 3's parity (every read compared whole, card against host) is where one would show.
- Whether a batch's large buffers always find one free range. The batch is sized so that its lengths sum under the budget, and
  nothing sizes it by where they lie. A buffer the block refuses is asked of the driver beside the block, and the block with what
  the card held at the open stands half the margin (512 MiB) under the board's ceiling: a refused buffer longer than the card has
  left stops the run with the driver's refusal, where the kept buffers would have been freed for it. Two takes at the profile's
  peak are that long (6.66 and 2.09 GB). The stop is loud and the profile's line names its cause (the free octets and the longest
  free range at the refusal); the guess's part (b) is this read.
- A process that opens the block holds its budget whole until it ends. One that cuts its batches to the budget (a lap, a held
  read) already filled it; a run that asked the card for little now holds what it was given at its open, and a second run opened
  beside it is given what that leaves.
- What each free's drain cost the host.
- The reads' batches (read-cavity ran 0.37 s a batch where the trainer runs 0.21): whether their allocations are the difference.

## 7. Owners

`holonics_engine_cuda::hnn::resident::{Ranges, Block, Resident::take_with, Resident::open_block}`,
`holonics_engine_cuda::hnn::card::Card::span`, `holonics_engine_cuda::cuda::DeviceBuffer::span`; the profile's `block`
(`hnn::profile::FieldProfile`) and its line in `crates/athena/src/main.rs`; `tools/gate_engine.sh`, `tools/test_gate_engine.py`.

## 8. The card's reads and the score

The lead's three reads on the PC's card, 01:42 to 01:58 UTC (`tables.txt`, the last table), after which sections 5 and 6 read as
the record of what stood before them.

- The engine's gate read EQUAL in 11.3 minutes: parity on 3 sections of a state with every block of the unit bank and the asker's
  weight live, 24 of 24 sections reproduced, the read of 2,000 places against the reference. A first attempt stopped in its parity
  after 0.6 s with no call made; its log was replaced and its cause was not read.
- A profile of 20 sections: the block 13.87 GB, 109,709 takes served from it and 8 from the driver, none refused, its peak 9.42 GB;
  the allocations 433 ms where the profile before read 4,230.
- One timing hold, 20 sections a run, median a section: the build before 1,255 to 1,269 ms after its first run, the block 1,029 to
  1,044. A section is 0.23 s shorter, 1.26 to 1.03 s.

The score of `GUESS_block.txt`. The peak missed, 9.42 GB against 13.67: the old live set's 14.80 GB had been read as the lengths
asked plus the classes' rounding, where about 5 GB of it was three takes served, under the budget's pressure, by kept buffers far
longer than they asked (one asked 0.24 GB and held 2.09, one 4.20 and 6.66, one 0.10 and 0.70). The premise table printed their
count and the guess priced none of their octets. The refusals held (none) and the time held (0.23 s where 0.15 to 0.25 was
guessed). By its rule the block stays; it merged as #1252.

What the peak leaves: 4.4 GB of the block is never carved. The batch is cut at 0.8 of the budget and its peak stood at 0.88 of
that cut, so the cut's share is a width with a read behind it now, and raising it is an arm of its own.
