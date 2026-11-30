# A lap took 38 minutes on November 24 and 93 on November 29: a third of a section was the level's face on the host with the card idle, and the face is now read once an epoch with its sums in 64 bits

November 29. Refs #404, #407. Brandon's direction of that day: the runs take too long, their times were not told, and a run is not
to be set apart from a probe of it: the machine is mechanical, so where a section's time goes is derived from the code and then
confirmed by a read, never guessed. Receipts: [`receipts/2026-11-29_section_time/`](receipts/2026-11-29_section_time/). Counts and
times only.

Computational object: the helical pair interaction. The reads touch faces and placement (the level's face over its held units, a
lane on each of two coprime rings) and the tower thread (the level beside the fine field); the helix, the pair contacts, cell
holonomy and the tube stay as the line has them.

## 1. The times, as the logs give them

Read from the store line's own logs on the PC (the RTX 4080 SUPER under the card's lock, binary e5se, line W142b).

| Step | Time | Parts |
|---|---|---|
| A lap, 3,000 sections | 77 to 98 min | 4,647 s (W141b), 4,809 s (W141c), 5,393 s (W142x); the card's run is 0.95 of it |
| The reads after a lap, an arm | about 30 min | held cavity and loudness 876 s on the card; the long rows' face 544 s and the reach 223 s on the host; panels 32 s |
| An arm beside its control, to a verdict | about 4.2 h | two laps, two sets of reads, gate 3 |
| Gate 3 | about 33 min | parity 712 s (the host reference 700 s for 3 sections on 10 threads, the card 5 s), reproduction 22 s, the lap's read 1,239 s |
| Gate 1 | 4.5 min | the engine's host tests 117 s |

**The lap's time by date** (each lap's own `STORE_PASS` line):

| Laps | A lap | A section | What changed |
|---|---|---|---|
| November 24 to 26 | 2,250 to 2,330 s (38 min) | 0.76 s | 4 batches a section, 46 million pairs |
| From November 26 | 3,400 to 3,700 s (60 min) | 1.2 s | joined stretches: 6.2 batches a section, 132 million pairs |
| From November 28 19:56 UTC | 4,650 to 5,900 s (77 to 98 min) | 1.55 to 1.87 s | the level's face over its held units, on the host inside each batch |

The lap's time rose 2.4 times in five days. Each lap's receipt held its seconds, and no report set a lap beside the laps before it,
so the rise was told to nobody. The waiting standard's clause (receipts carry time) was kept and its purpose was not: a time is
read against the last one.

## 2. The derivation before the read, and its score

From the code, fixed at 21:46 UTC before the control's trace was read: the step of November 28 is `Resident::unit_face_host`. At
each batch read's split tick it fetches the level's read (a wait for the stream), and on the host's threads reads every compared
epoch's face: a lane a held residue on each ring (about 3,500 sums of 64 products, carried in 128 bits), a mass a held unit
(2,278, each the exponential's product over sixteen digits), a share a held unit (a 128-bit division), and then reads the same
face a second time inside `face_back`. The card waits through it.

- Guess: 0.30 to 0.45 s of each section, standing in the phase `tick_launch_pre`.
- Read (the profile of 20 sections, every launch waited for): `tick_launch_pre` 0.73 s a section, of which the host 0.66 s and the
  card 0.08 s. **The place was right and the size was low by 1.5 to 2 times: a miss.** The count had the epochs a section or the
  cost of an epoch low; the log prints neither, so which is not settled here.

## 3. Where a section's 1.87 s goes

The control probe (p160: 200 sections from W142b's state at 2,000 sections, `FIELD_PHASES`, the card's counters each second):
374.3 s, a median section of 1,828 ms, the card running kernels 0.56 of the time. A section holds 2 runs, 6.2 batches, 7.2 batch
reads of 6 ticks, 130 million pairs.

| Phase (host wall time between marks) | ms a section | What it holds |
|---|---|---|
| `tick_launch_pre` | 674 | the level's face on the host at the split tick (0.66 s by the profile), the card idle |
| `reverse_launch` | 615 | the card's work: the ticks after the split, the faces and the whole return, waited for inside it |
| `tick_exposure_wait` | 176 | the card's work before each tick's exposure, waited for at its spread's fetch |
| `batch_takes` | 169 | the pool: 194 misses and 151 frees a section, 13 GB freed and taken again |
| `outside_the_card` | 120 | the deposit pass 33, the step 19, the cut 12, the code 7, the mean 5, and the probe's saves 29 |
| `stage_lists` | 40 | a batch's lists formed on the host |
| `run_end`, `opening_back`, the rest | 63 | |

The profile of 20 sections (p162, every launch waited for and timed): the kernels 0.92 s a section over 6,124 launches, none
above a tenth of the sum (`field_outer_x32` 82 ms, `field_pace_skin_back` 73, `field_transposed_tcs` 73, `field_contact_rows` 67,
`field_contact_columns` 54, `field_affine_tiled_tc_x32` 53, the pairs' six scans 135 together); the takes 0.21 s (4,973 takes,
of which the zeroings 25 ms); the copies 23 ms. Against the count of the law's arithmetic (`tools/engine_count.py` on W141c:
8.5 · 10¹¹ narrow products a section, a floor of 0.27 s for one read at the card's yardsticks) the kernels stand at about three
times their floor and the section at seven.

**What follows, by size.** The host's face 0.66 s; the pool 0.17 s, which touches no value; the host's work outside the card and
between its batches 0.16 s (the deposit pass, the step, the lists, the run's end); then the kernels' 0.92 s, launch by launch.

## 4. The face read once, in the carriers its operands prove

A realization: every bit kept (`crates/engine/src/field/unit_face.rs`, `crates/engine/src/ratio.rs`,
`crates/engine-cuda/src/hnn/level.rs`).

- **One read an epoch.** `face_batch_through` returns, beside the code and the covector into the face's blocks, each job's
  covector on the level's read (`face_back`) from the face the batch already read.
- **A sum's carrier is read from its operands.** A row's word is at most `2^31` in magnitude, so a row's sum against a read `x`
  is at most `len · max|x| · 2^31`; where that stands within a 64-bit word the sum is carried in one, and in 128 bits
  otherwise, the same value (`sums_narrow`). The same bound gives the batch's rows over its held jobs (`rows_narrow`) and the
  covector on the read (its weight `|p_esc − 1[esc]| + Σ_i Σ_r |π_i − q_i|(r)` within a 32-bit word, `back_of`). No width is
  declared: each call reads its own operands, and the 128-bit sums stand for a read too wide. Integer sums whole in their
  carrier, so any partition of the host's threads gives the same bits (the precision law's clause on schedule-free sums).
- **The exponential's resident face on the host.** `Exponential` holds `2^(f / 2^16)` on `2^(−62)` for each of the `2^16`
  fractions, each word the product of the roots its digits select in `below_one`'s order (a fraction's product is its lowest
  digit's root times the product of the digits above it, so one product a fraction fills it). The card holds this face already
  (the kernel `field_exponential`); the temperatures' navigator of 24 digits multiplies its roots as before.
- **The held units listed once a run.** `TowerRun::face_units`; the store stands through a run.

Lessons read against it: a width tuned to a reading (October 31) does not apply, since no width is chosen, the carrier follows
from a bound on the call's operands and the wider carrier stands behind it; a table of answers (September 29) does not, since
the face is the navigator's own products at its declared grain, the card's twin; a located cause carried unrepaired would be to
leave the second read in `face_back`, which is what is removed.

**Receipts.**

- Tests (`cargo test -p holonics-engine --lib`): `the_batch_reads_each_face_once_and_its_narrow_sums_are_its_wide_sums` (the batch
  against the single reads and `face_back`, on reads whose sums fit 64 bits and on reads at a 32-bit word's top, whose sums do
  not; each sum's two carriers where the narrow one is admitted), `the_resident_face_is_the_roots_product_at_every_fraction`,
  and `the_face_learns_the_next_unit_from_its_own_covector` as before.
- Off the card ([`host_face.txt`](receipts/2026-11-29_section_time/host_face.txt)): 370 compared epochs of which 203 held, 2,278
  held units on rings 4093 and 4091, a level of width 64, the material at three scales. On 4 threads the batch and its covectors
  on the read took 127 to 167 ms before and 24 to 32 ms after; on one thread 567 ms and 109 ms (a shared container, so the
  ratio, about five, is the reading). The code and a weighted sum of
  every covector entry are the same integers before and after at each scale.
- Gate 1 with no card: passed (182 engine tests, the lints, the censuses).
- On the PC, the lead's runs from the same state ([`phases.txt`](receipts/2026-11-29_section_time/phases.txt), p164, binary e5sh,
  22:12 UTC): the line's 24 sections reproduced, lines and states equal. Over 30 sections the median section stood at 1,340 ms
  against the control's 1,828, and the card's multiprocessors busy 73% of the time against 56%. By phase, a section:

  | Phase | e5se | e5sh |
  |---|---|---|
  | `tick_launch_pre` | 674 ms | 133 ms |
  | `reverse_launch` | 615 | 632 |
  | `tick_exposure_wait` | 176 | 180 |
  | `batch_takes` | 169 | 168 |
  | `outside_the_card` (the probe's saves 29 and 102 of it) | 120 | 180 |
  | `stage_lists` | 40 | 41 |

  The face's phase fell by 541 ms a section, a ratio of five, the ratio read off the card. A lap of 3,000 sections projects to
  about 67 minutes against 93; the first whole lap's own `STORE_PASS` line is its measurement.
- Gate 3 on e5sj, the lead's next binary over the same face (begun 22:48 UTC): the parity in 501 s against 712 (3 calls, none
  unequal; the host reference reads the same face) and the reproduction in 21 s, each passed; the lap's read was running when this
  record was written.

## 5. What stands next

1. The pool. A batch's stores are cut to four fifths of the budget and its live set peaks at 14.8 GB against a budget of 13.6,
   so a kept buffer is freed to admit almost every miss, and the next batch, whose pair blocks fall in another class, takes it
   again: 263 GB freed in 20 sections, at the pairs' blocks (`contact.rs` `e`, `sb`), the ticks' 64-bit stores and the return's.
   One block taken at the open and cut by offset, any free range serving any take, asks the driver for nothing in a batch.
2. The host between batches: the deposit pass and the step are serial passes over 2.4 million entries.
3. The face beside the ticks: the host reads the face while the card runs the ticks after the split, joined before the level's
   return (the lead's).
4. The checks: gate 3's read of the lap (21 min) and the host reference (233 s a section before the face's change, 163 after:
   490 s for 3 sections on 10 threads, the card 3.7 s).
5. The host's memory: the parity's host reference peaked at 15.8 GiB resident on e5sj, and 13 GB stood in swap beside 10 GB
   available during it (the lead's note, 22:51 UTC). The reads that keep every tick run one at a time since November 27; the
   reference keeps three sections' states resident at once.
