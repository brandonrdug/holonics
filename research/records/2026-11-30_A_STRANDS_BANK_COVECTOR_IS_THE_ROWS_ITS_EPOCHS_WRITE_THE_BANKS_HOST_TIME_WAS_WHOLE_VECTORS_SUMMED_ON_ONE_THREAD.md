# A strand's bank covector is the rows its epochs write: the bank's host time was whole vectors summed on one thread

November 30, 2026. The run-time thread, on the lead's read that a section with the unit bank stands 0.21 to 0.29 s over the same
section without it (1.34 against 1.55 s that day), and its order to move the bank's host products to the card. Derived from the
code before anything was timed: the products are not the term. Receipts:
[the guess and the bench](receipts/2026-11-30_bank_rows/README.md).

## 1. Where the bank's host time stood, from the form

The bank is a term placed on the host inside a card run (`unit_bank_host`, the card crate's level): the card returns her faces at a
section's open places, each strand's bank runs on a host thread, and the strands' covectors join the run's glue covector.

The line's bank is 591,884 entries with the gate's read of the held charges (590,860 on the lead's states of that day). Its drive
rows, on rings of 4,093 and 4,091 residues by 64 words, are 523,776 of them, 0.88 of the bank. A strand of twelve epochs returns to
a row on each ring an epoch: 24 rows, 1,536 entries, 0.3% of the drive. As built on November 29 each strand returned its covector as
one vector of the bank's length, 9.5 MB of 128-bit words, and one thread then summed the strands' vectors entry by entry: a
section's 400 strands are 237 million additions over 3.8 GB, of which seven eighths are zeros the strand never wrote. The strands'
own products (62 places a strand) run in parallel and are small beside it.

So the cut is the covector's form, and it keeps every bit: the sums are of integers on one grain with no release between them, the
same bits in any order and any partition.

## 2. The change

`BankCovector` holds a strand's covector as what it writes: the drive's rows by their place (a row a ring an epoch, 64 words each)
and one block for the entries after the drive (the gate's, the readout's, the askers' and the gate's read of the charges; 68,108
entries). `strand_bank_into` adds a strand's covector into a sum of that form, and `unit_bank_host` cuts a section's strands into a
share a host thread, each share one sum, joined into the run's covector at the end. The faces move to the run where they were
copied.

Host tests: the rows' sum equals the whole vectors' sum entry by entry in two orders, a strand whose covector went into a sum
keeps none of its own, and a covector that is not its bank's is refused. At the line's sizes an ignored test
(`a_sections_strands_at_the_lines_sizes_sum_as_rows_to_the_bits_of_their_whole_vectors`) holds the same equality over 400 strands
and prints both ways' times.

## 3. The bench and the guess

One host thread of a cloud container, 400 strands of 62 places, drawn faces and glue at the line's sizes (ms, three repeats):

| way | the strands' banks | the sum |
|---|---|---|
| whole vectors | 893 to 2,662 | 588 to 736 |
| rows | 548 to 857 | 3.2 to 4.0 |

`GUESS_rows.txt`, fixed 02:05 UTC before the bench was read. (a) missed high on both: the sum was guessed at 240 to 480 ms and the
strands at 600 to 1,000. The term misread is the untouched page: a vector the strand writes an eighth of is first mapped at the
sum's read of it, a fault a 4 KB page (0.82 million a section), where the guess priced a cached read (derived; no fault counter
was read). The miss is in the change's favour and does not move its form. (b) is the PC's: with the change a banked section is
0.15 to 0.25 s shorter in one timing hold (0.55); under 0.08 s the change leaves.

These times are a container's and say which term is large. The PC's host is faster a thread and its strands already ran on many,
so the sum on one thread is the part of the bench that carries over, and the allocation's share of the strands' time is the part
that does not.

## 4. Not checked

- The change on the card: the engine's gate against the line (its parity reads the bank's covector, card run against host), and
  the timing hold on a banked state. Both are the lead's.
- The bank's phase in a profile. The mark `join_host` holds it, and no profiled run of a banked state exists; the 0.29 s is a
  difference of section times.
- The fetch of her faces from the card (53,400 sites by 257 words of 64 bits a section, 110 MB), which stands inside the same
  0.29 s and which this change does not touch.

## 5. Owners

`holonics_engine::field::unit_bank::{BankCovector, strand_bank_into, strand_bank}`, `holonics_engine::adjoint` (the host
reference's join), `holonics_engine_cuda::hnn::level::unit_bank_host`.
