# Receipts: a loop's close writes its closure into the medium (December 4)

The premise read of [the record](../../2026-12-04_A_LOOPS_CLOSE_WRITES_ITS_CLOSURE_INTO_THE_MEDIUM_EVERY_PART_SINCE_NOVEMBER_JOINS_AT_THE_FACE_SO_NOTHING_SHE_COMPOSES_IS_EVER_AN_OPERAND_AND_HER_LEARNING_DOES_NOT_COMPOUND.md)
§2. [`presence.py`](presence.py) is a ruler that uses floats on four host threads. It reads her read `r̂` at a figure's first place
(the lead's `read-ring-parts` at P1 s6's mean, on the worked and shown train tables) for the closed value, modulo 7, 9, 11 and 13,
of the figure `L` figures earlier in the same record. The fit is a softmax on records of even index, and the read is on odd. The
output, [`presence.out`](presence.out), gives the spread, the read and a shuffled control in bits on each ring. The parts are private
run artifacts and stay on the PC and in the project's files.

## The heads on x⁰ (December 4, the founding of the write-back's arm A)

[`heads_x0.py`](heads_x0.py) is a ruler that uses floats on two host threads. It wraps the ring's refit of December 3
([`r1e_refit.py`](../2026-12-03_ring/r1e_refit.py)) and reads every head once per figure: the strides, the addresses and the gate.
`MODE=x0` reads x⁰ at the place before the figure's first place, from the lead's `read-ring-parts … before` dump at P1 s6's mean with
`E = 0`. `MODE=r` reads her `r̂` at the figure's opening place and is the control. Both start from rows_r1e with the stride and gate
slopes at zero, so neither inherits the other read's fit. Both run 200 steps, then 300 more from where the first stopped, on all six
kinds. The outputs are [`heads_x0.out`](heads_x0.out) and [`heads_r.out`](heads_r.out).

Held halves at step 500, in bits, her own → heads on x⁰ → heads on `r̂`:

| Kind | Her own | Heads on x⁰ | Heads on `r̂` | Answers' last digits (own → x⁰ → `r̂`) |
|---|---|---|---|---|
| worked | 1004.6 | 966.1 | 972.6 | 47.7 → 15.0 → 17.6 |
| binary | 41228 | 40489 | 40750 | 2430 → 2128 → 1974 |
| shown | 4060 | 3752 | 3565 | 853 → 526 → 316 |
| rules | 4719 | 5153 | 4854 | 423 → 552 → 496 |

Code and prose stay flat.

The place before a figure (the ground that closed the figure before it, or the unit's mark) gives the heads most of what the ticks'
read gave them on the answers' last digits: more on worked, two thirds on binary, three fifths on shown. On rules it costs 434 bits,
mostly at answers' earlier places (591 → 911), because x⁰ holds the place's own neighbourhood and never the record's radix. The heads
learn that radix only once closures stand in x⁰. The rows (`rows_wb.txt`, sha256 ba254caf…00fe) are a private run artifact and stay on
the PC and in the project's files.

## Arm A's presence (December 4, the read of guess (b))

[`presence.py`](presence.py) is read on the same halves and tables as above, from three dumps:
- [`presence_A3_read.out`](presence_A3_read.out): her read at each figure's first place on arm A's s3 mean, from a host pass that
  writes the ring's sources as the card does.
- [`presence_A3_before.out`](presence_A3_before.out): x⁰ at the place before each figure, which is the closing site of the figure
  before it, on the same mean.
- [`presence_P1s6_before.out`](presence_P1s6_before.out): the same x⁰ at E = 0 (P1 s6), the baseline.

One figure on, x⁰ at the closing site carries 0.34 to 0.36 of the closed figure's value on A's s3 mean, against 0.33 to 0.36 at
E = 0. That share is the ground's own neighbours. Her read at the next figure's first place carries 0.10 to 0.14, against 0.09 to
0.13 at P1 s6. In three steps at the deposit's rate, the closure's informative part did not arrive at its own site in a readable
amount.

## Arm B's founding read: the closure's encoding located along its consumers (December 4)

The lead's `read-ring-covectors` reads each closing site at P1 s6's mean, with the ring held and E = 0. Her face's comparison is
withheld at grounds and marks, so the covector `g` at x⁰ of a closing site comes only from other places' faces, through the ticks.
Beside `g` it writes the closure's news `n = q·P − ΣP` on rings 7, 9, 11 and 13. [`gw_fit.py`](gw_fit.py) is a ruler that uses
floats. It fits `G = Σ g nᵀ` on even rows and cuts it into rank-one parts. It keeps a part when the odd rows agree with it beyond
the largest of 20 shuffles of `n`, and `--plant` recovers a planted rank-two `G` above the noise edge.

Per kind ([`gw_worked_train.out`](gw_worked_train.out), [`gw_shown.out`](gw_shown.out), [`gw_rules.out`](gw_rules.out),
[`gw_binary.out`](gw_binary.out)), the held halves agree with the fitted `G` at a cosine of 0.41 for worked (9 parts kept), 0.38 for
shown (15), 0.70 for rules (11) and 0.99 for binary (27). Prose closures carry almost no news: 16 of 6,444 sites, because the held
ring's kernels are flat on letters. The four kinds' directions are close to orthogonal, with cross cosines of −0.06 to 0.28.
Binary's `G` is 85 times worked's, so a pooled fit ([`gw_pooled.out`](gw_pooled.out)) is binary's alone. The founding therefore
takes one scale per kind. The directions are derived from private passages and stay on the PC and in the project's files.

Through the contacts as they stand, later places' faces already ask a definite thing of the closure at its site, in every kind. The
contacts carry it; what was missing was an encoding that writes it.

## The presence of arms A3 and B (December 4)

The same ruler on the later dumps, each pair a read (her first place of the next figure) and a before (x⁰ at the closing site):
- A3 at s3, s6 and s10 ([`presence_A3s3_read.out`](presence_A3s3_read.out), [`presence_A3s6_read.out`](presence_A3s6_read.out),
  [`presence_A3s10_read.out`](presence_A3s10_read.out) and their `before` files). The closing site carries 0.453, 0.465 and 0.473
  of the closed figure's value one figure on (mean over the four rings) against 0.345 at E = 0; her read carries 0.122, 0.122 and
  0.128 against 0.113.
- B's joint founding, one scale per kind ([`presence_BJ_read.out`](presence_BJ_read.out)) and its E = 0 state A30
  ([`presence_B0_read.out`](presence_B0_read.out)): her read 0.138 against 0.113, the closing site 0.415 against 0.345.
- The balanced direction at 1/81 of a symbol row ([`presence_BB1_read.out`](presence_BB1_read.out)): 0.113 and 0.345, as at E = 0.
- Arm B at s3 ([`presence_Bs3_read.out`](presence_Bs3_read.out), [`presence_Bs3_before.out`](presence_Bs3_before.out)), read at
  lag one alone by [`presence_lag1.py`](presence_lag1.py) (the same ruler, about a minute): her read 0.122, the closing site 0.458,
  as A3's s3.

The A3 s10 and BB1 reads stopped at the shell's limit of 500 s after their lags zero to two; lag one is the one quoted.

## Where a one-digit fact is lost (December 4, after the arms stopped)

In the chains of the control and of every arm, the worked lines keep their form (state lines, carries, copied digits) and break at
one-digit products' facts (`6 * 8 = 46`). [`factread.py`](factread.py) reads, at the answer's first place of each line `a * b = c` in
the worked and shown tables (176 lines on B's E = 0 state B0), her read's share of each target's spread, fitted on even rows and read
on odd rows, by a linear readout (what a linear face can read), a rank-32 two-factor readout and a 256-unit tanh readout
([`factread_B0.out`](factread_B0.out)):

| target | linear | two-factor 32 | tanh 256 |
|---|---|---|---|
| a | 0.81 | 0.92 | 0.90 |
| b | 0.56 | 0.60 | 0.64 |
| the answer's leading digit | 0.75 (top 0.81) | 0.64 (0.84) | 0.78 (0.84) |
| the product's value | 0.26 | 0.27 | 0.54 |
| a + b (control) | 0.35 | −0.16 | 0.17 |

The operands arrive at the answer's place; the product is not formed linearly in her state, and her face reads that state linearly.
A fact lands about four times in five, and a chain of 5 to 15 facts is rarely whole. At 176 lines the two-factor readout does not
separate from the linear one, so the count cannot choose the law that forms the product; the read is owed over thousands of lines.
