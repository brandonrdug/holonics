# Receipts: the card's buffers as ranges of one block, and the engine gate's read against a reference

November 30. For [the record](../../2026-11-30_A_BATCHS_BUFFERS_ARE_SIZED_BY_THAT_BATCH_SO_NOTHING_KEPT_FITS_THE_NEXT_THE_CARDS_BUFFERS_BECOME_RANGES_OF_ONE_BLOCK_AND_THE_ENGINES_GATE_READS_A_REFERENCE_OF_FEWER_PLACES.md).
Counts and times only; no text of a passage and no path of the machine.

| File | What it holds |
|---|---|
| `pool_profile.py` | the ruler: a profiled run's pool lines summed by what served a take, by pressure, by size and by the take's line (`python3 -I pool_profile.py PROFILE_LOG SECTIONS`) |
| `tables.txt` | its output on the lead's profile of 20 sections of the store line (November 29 22:02 UTC), the profile's own peak lines, and the three times of the engine's gate of November 30 |
| `GUESS_block.txt` | the guess on the block, fixed before any run with it: its peak, its refusals, the section's time, and the rule |

Device line. The profile and the gate ran on the PC's RTX 4080 SUPER, the lead's runs; this thread read their logs as text and ran
nothing on the card. The block's code was checked without a card (gate 1 against a stand-in for the driver, and the ranges' two
host tests in the card crate against a stand-in that also holds the two attribute calls). No test here opens a card, so the take
and the return through the block have run nowhere yet: gate 3, a profiled read of 20 sections and one timing hold are the lead's.
