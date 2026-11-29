# A section's time by phase, and the level's face on the host read once (November 29)

The record: [a lap took 38 minutes on November 24 and 93 on November 29](../../2026-11-29_A_LAP_TOOK_38_MINUTES_ON_NOVEMBER_24_AND_93_ON_NOVEMBER_29_A_THIRD_OF_A_SECTION_WAS_THE_LEVELS_FACE_ON_THE_HOST_WITH_THE_CARD_IDLE_AND_THE_FACE_IS_NOW_READ_ONCE_AN_EPOCH_WITH_ITS_SUMS_IN_64_BITS.md).

- [`phases.txt`](phases.txt): the control probe p160's `FIELD_PHASE`, `STORE_HOST`, `STORE_DEPOSIT_PARTS` and `FIELD_CARD_OPEN`
  lines (200 sections of W142b's line on e5se, the card under the lock), the profile p162's (20 sections, every launch waited
  for) with its entries by time, and p164's on e5sh, the face read once (the 24 sections reproduced, lines and states equal; 30
  sections by phase). `SECTION_MS` is read from each `STORE_SECTION` line's `ms`, and `CARD_SM_BUSY` from `nvidia-smi dmon`'s
  `sm` column, one line a second. Counts and times only; paths and commands are left out.
- [`host_face.txt`](host_face.txt), [`host_face_bench.rs`](host_face_bench.rs): the face timed off the card before and after the
  realization, with the sums that show the same integers.
- Gate 1 with no card (`tools/gate_nocard.sh`, a cloud container, rustc 1.97.0): passed at 96256a1f, 182 engine tests.
