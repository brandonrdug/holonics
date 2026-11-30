# Receipt: the rate arm read as one gripped move (November 30)

The reads are the lead's (its runs p173, p175 and p177 on the PC, November 29, 23:00 to 23:58 UTC); the ruler and the block table
are this record's. Record:
[the section's one move](../../2026-11-30_A_SECTION_OF_THE_DEPOSIT_IS_ONE_MOVE_ON_AN_ENTRYS_PLACE_AND_ITS_CARRIED_STEP_ITS_CROSS_RATIO_SAYS_TURN_OR_CREEP_ONE_GRIP_FITS_THE_RATE_ARMS_EIGHT_READS_AND_THE_RATE_RESTS_WHERE_THE_SWING_TURNS_WITHOUT_WORK.md).

## The eight forward reads

Both arms start from one saved state of the line (W142b at 2,000 sections, rate `2^(−12)`). The control keeps the rate and the arm
halves it (`2^(−13)`). Each read is the forward code of a saved state on the same 100 held rows (19,200 places), nats a place.

| read | the control's end | the control's mean | the arm's end | the arm's mean |
|---|---|---|---|---|
| after 200 sections; the mean of the states of sections 101 to 200 | 1.1537 | 1.1489 | 1.1465 | 1.1453 |
| after 600 sections; the mean of the states of sections 201 to 600 | 1.1448 | 1.1328 | 1.1362 | 1.1319 |

The second row's runs continued the first row's end states for 400 sections (the continuation stopped at 426 of its 800 on a
copied time budget; both arms are read at its section 400). The sections the two arms met are not the same sections (the same
count of sites in 5 of the first 200 and 1 of the next 426); their registers' mix by 50-section block is alike.

## The ruler

`gripped_walk.py` (output `gripped_walk.txt`): one mode, state `x′ = (1 − k) x + noise` about the bowl's bottom, a state's held
price its square, a mean state's the square of the mean. The control stands at its spread `V`; the arm starts from a draw of the
control's spread with grip `k/2` and spread `V/2`. It fits `k` and `V` to the four end-minus-mean gaps and then reads the four
advantages and the bottom each read implies. Best on its grid: `1/k = 90` sections, `V = 0.0186` nats (the rms of the four gaps
stays under 0.001 from 70 to 100 sections).

## The promise by block

Each section's line prints `transfer` (the step before, priced on this section) and `before` (the section's code before its
deposit), millionths of a bit a site. Means over 50-section blocks, read from the two arms' logs:

| sections | control transfer | arm transfer | ratio | control before | arm before |
|---|---|---|---|---|---|
| 0 to 50 | −2,544 | −2,021 | 0.79 | 1,379,606 | 1,380,987 |
| 50 to 100 | −3,936 | −2,843 | 0.72 | 1,390,530 | 1,391,388 |
| 100 to 150 | −9,845 | −7,555 | 0.77 | 1,548,736 | 1,552,052 |
| 150 to 200 | −8,441 | −6,204 | 0.73 | 1,501,875 | 1,502,368 |
| 200 to 250 | −3,890 | −2,736 | 0.70 | 1,557,961 | 1,557,076 |
| 250 to 300 | −4,609 | −3,054 | 0.66 | 1,565,526 | 1,560,669 |
| 300 to 350 | −7,323 | −5,210 | 0.71 | 1,505,970 | 1,506,885 |
| 350 to 400 | −4,105 | −3,496 | 0.85 | 1,406,347 | 1,395,834 |
| 400 to 450 | −2,683 | −2,002 | 0.75 | 1,459,223 | 1,462,969 |
| 450 to 500 | −3,883 | −2,589 | 0.67 | 1,445,976 | 1,439,983 |
| 500 to 550 | −2,979 | −2,259 | 0.76 | 1,412,812 | 1,411,443 |
| 550 to 600 | −3,284 | −2,330 | 0.71 | 1,413,694 | 1,411,149 |

Over the first 200 sections: transfer −6,192 (control) and −4,655 (arm), external −6,124 and −4,560, their difference (the printed
curvature) −67 and −95. The transfer's autocorrelation at lags 1, 2, 4, 8, 16, 32, 64: 0.86, 0.73, 0.48, 0.29, 0.20, 0.08, −0.16
(control) and 0.90, 0.78, 0.57, 0.36, 0.26, 0.04, −0.18 (arm); over the next 400: 0.71, 0.55, 0.32, 0.18, 0.09, 0.13, −0.06 and
0.59, 0.48, 0.34, 0.13, 0.05, 0.13, −0.04. The paired difference of `before` over the first 200 sections is +1,512 with a
standard error of 3,607.
