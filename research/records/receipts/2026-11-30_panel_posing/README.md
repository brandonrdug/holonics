# Receipts: the terrain panel sets a held record fourth in its region, and the line trains two records a region

November 30. Counts only; the panel's records are generated arithmetic.

| File | What it holds |
|---|---|
| `GUESS_posing.txt` | the guess on the panel cut to the line's own posing (`GUESS_T4`), fixed before the cut panels were written by the machine, and the guess on a drawn count of records a region beside its control (`GUESS_T5`), fixed before any state trained with one; each scored in place |
| `transfer_and_drawn_count_reads.txt` | the lead's card reads of GUESS_T7's transfer panels (`tools/terrain_panel.py transfer`, at 0 and 1 before and 1 on the row's own set) and of T5's drawn count beside its control, each panel's SCORE and ITEMS lines |
| `writes_transfer_0.tsv`, `writes_transfer_1.tsv`, `writes_transfer_1own.tsv` | her writes on the transfer panels (`forms.written`), a row a line |
| `covec_T5a600.txt`, `covec_T5c600.txt` | the world covector ruler (`tools/world_covectors.py`) on T5a's and T5c's STATE.600 |

Device line. The state was trained and its panel written on the PC's card by the lead (the transfer panels and the covector reads
too, under `.local/gpu.lock`). This thread read the panel's writes and the
states' terrain lines as text on the PC's host, seconds each, and ran nothing on the card.
