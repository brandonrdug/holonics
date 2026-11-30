# The cross world: every move over every set, a held width, set and pair (November 30)

Receipts of the lead's build of November 30 06:10 to 06:21 UTC (`athena::world::cross_record`, `PassTerrain::cross`,
`write-cross-panel`) and its first arm. Counts only; the world's records are generated.

| File | What it holds |
|---|---|
| `GUESS_X1.txt` | the arm's guess, fixed at 06:21 UTC before any state held the word `cross`, scored in place at 06:33 UTC |
| `GUESS_X2.txt` | the guess on the arm continued to 1,000 sections beside its control, fixed before any section past 400, scored in place |
| `panel_x_1.tsv` | the cross panel at one record before (168 rows: 16 sums, 16 differences, products 8 a width, moves 8 a set) |
| `cross_scores_p212.txt`, `cross_scores_p213.txt`, `cross_groups_p213.txt`, `cross_groups.py` | the panels' SCORE and ITEMS lines for p212 and p213, and the lead's group read of the cross panel (seen moves, the held pair, the held set) with its script |

Device line. The arm p212 runs on the PC's card under `.local/gpu.lock`: e5t2 reproduces T5a's 24 opening sections first, then 400
sections of the arm and 24 panel reads (projection 12 minutes, deadline 25 by the outer timeouts).
p213 continued the arm 600 sections and its control 400 on the same card, with 35 panel reads (projection 23 minutes, measured 06:33:26 to
06:56:24, 23 minutes). Gate 1 ran on the host beside p213's first minutes (its build threads); no guess of p213 reads a time.
