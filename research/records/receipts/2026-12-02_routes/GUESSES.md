# Guesses for the two-route check (the place operator against her face's symbol route)

Fixed 2026-12-02T05:48Z (read from `date -u`), before `checks.py` was written or run.

**The model.** Each first answer item takes the margin `m = a_s + b` on its reference, in nats:
- `a_s` is the face's symbol route, one entry per symbol;
- `b` is the place operator's class store, one entry that every set reaches;
- each row's covector is `r = 1 − σ(m)`.

Each section reads 8 first items:
- an entry moves by its rate times its rows' summed covector over 8, so at the line's rate `2^-12` a bias moves at most 0.44 bits in
  1,800 sections, as the lead read;
- the moved sets are 40 symbols whose route already holds 4 nats, with `b` founded at 0;
- the unseen set's margin is `b` alone.

| Arm | 1,800 sections | 40,000 sections |
|---|---|---|
| R1, the line as it stands (no leak, line rate) | `b` < 0.01 nats | `b` < 0.25 nats |
| R2, a leak of `2^-14` on every entry | `b` < 0.1 | `b` in [0.8, 1.3]; the moved sets' margin falls under 1.5 nats (from 4) |
| R3, half the rows from 30 fresh symbols the route never held, no leak | `b` in [0.05, 0.2] | `b` in [1.0, 2.0] |
| R4, as R3, with `b`'s rate its own uncertainty (a newborn store's gain, `P ← 1/(1/P + p(1 − p))`, `P₀ = 1`) | `b` > 2 nats | |

Added at 05:49Z, still before `checks.py` was run:

| R5, moved sets only, with `b`'s own gain (no fresh sets, no leak) | `b` in [2, 4] nats (derived: `u = √(1 + 2e^(−4) n)` and `b = ln u` give about 3.1 at 14,400 rows) | `b` in [3.5, 4.5] at 10,000 sections |

## Scores (read at 05:49Z from `checks.out`)

| Arm | Reading | Score |
|---|---|---|
| R1 | 0.008 at 1,800; 0.162 at 40,000 | hit |
| R2 | 0.009 at 1,800; 0.744 at 40,000 (moved sets 1.11) | **missed** on `b` at 40,000, under its range |
| R3 | 0.111 at 1,800; 1.489 at 40,000 | hit |
| R4 | 5.30 at 1,800 | hit |
| R5 | 3.146 at 1,800; 4.003 at 10,000 | hit |

**R2's misread term.** I took `b`'s climb under the leak to relax at the leak's own rate, as the linear two-route model does when the
fast mode is fast. Here the fast mode is the line's rate times the residual, which is no faster than the leak (`η/ε = 4`), so at 2.4
leak times `b` stands at 0.74 against a steady state near 1.05.

## G3 read by the lead (record 2026-12-01_HER_FACETS §6.11 to §6.13; F20 to F24), and G4

**G3.** Five one-change arms of 1,800 sections each:
- **G3a MISSED.** Lowercase reversals' items 1 to 3 stayed at 3.1 to 4.0 bits a place.
- **G3b MISSED.** No lowercase row was written whole (0 of 96 on every arm).
- **G3c HELD.** Copies stayed closed.

The misread term: G3 assumed the act-relative class store would be credited at the line's rate. It is credited only through the joined
comparison's residual, which is near zero on moved sets where her face already writes the reference. At `2^-12` it moves at most
0.44 bits in an arm (R1: 0.008 nats).

**G4**, fixed at 05:49Z, before any build of it. The act-relative class stores of the fovea (and only they) take their rate from
their own uncertainty, through one Laplace step of a single bias per row: `b += P r`, `P ← 1/(1/P + p(1 − p))`. `P₀` is read
from her face's spread of the log-odds at the first items, never handed in. Everything else stays as the line has it, one change
beside its control, 1,800 sections:
- **G4a.** The lowercase reversals' items 1 to 3, teacher-forced, fall under 1.5 bits a place (3.1 to 4.0 now).
- **G4b.** Lowercase reversals are written whole in at least a quarter of their rows (none now).
- **G4c.** The code panel stands within ±0.05 bits a row of the control's at the mean of the saves.

## The meet (the lead's follow-up, relayed 05:51Z), fixed at 05:56Z before `meet.py` was written

The lead read on FWA's state that the learned budget gate, not the fovea, holds the first items back, and that the precision-weighted
log-pool of the two faces (weights `1/H`) lifts them with no training. It asked for the meet's covector and for a law of the spread
other than entropy. Synthetic only; no state of the machine is read.

- **M1.** With the precisions held, the covector of `−log m(x)` at her face's logits is `α(m − e_x)`, and at the fovea's kinds'
  log-weights `β Σ_u (m(u) − e_x(u)) F_k(u)/f(u)`. Central differences agree to a relative `1e-6` on 20 drawn places.
- **M2.** Through the precisions, her logits take one more term, `(E_m[ℓ] − ℓ(x))·(αβ/H_p)·p_j(log p_j + H_p)` with `ℓ = log p − log f`.
  Central differences agree to `1e-6` on the same places.
- **M3.** A pointer that puts 0.99 on the reference on 80% of rows and 0.99 on another symbol on the rest, met with a face that holds
  0.2 on the reference and spreads the rest over 63 symbols. The face alone codes 2.32 bits a row. The `1/H` meet codes no less than
  the face alone (2.3 to 2.6 bits a row). The meet whose spread is each receiver's realized code (`1/(τH)`, `τ` its realized code over
  its entropy) codes under 1.5.
- **M4.** At a fixed rate `η` a single log-odds bias stands at a spread of `η/2` (rows one at a time) whatever its `p`. Read at
  `p` = 0.5, 0.9 and 0.99, each within 10% of `η/2`.

**Scores** (read at 05:57Z): M1 hit (worst relative gap 1.7e-8). M2 hit (3.7e-9). M3 hit: the face alone 2.322 bits a row, the `1/H`
meet 2.456, the `1/(τH)` meet 1.231 (`τ` 18.0 for the pointer, 0.42 for the face). M4 hit: 0.987, 1.010 and 0.980 of `η/2`.

**G5 and G6**, fixed at 05:57Z for the lead, on FWA's saved state, before any build:
- **G5** (a host read). At rows where the fovea's entropy is under 1 bit, its realized code over its entropy stands above 3 on the
  close-capitals rows and on the long copies, and under 1.5 at the lowercase reversals' items 4 to 6.
- **G6** (read with no training: `τ` by the octave of each receiver's own entropy, fitted on one half of the rows and read on the
  other). The `1/(τH)` meet holds close-capitals within 0.1 bits a row of FWA's 2.1, long copies under 15.0 bits a row, lowercase
  reversals under 6.0 bits a row, and the code panel within 0.01 bits a row of FWA's 0.276.

**G5 and G6 read by the lead** (relayed 06:07Z; host ruler `read-calibration` on FWA's mean, `τ` summed by the octave of entropy on even
rows and read on odd rows).
- **G5 HELD** at the lowercase reversals' items 4 to 6 (0.11, under 1.5).
- **G5 MISSED** on long copies: the fovea's realized code over its entropy is 0.11 to 0.30 by item band, not above 3.
- **G5 not read** on close-capitals: no place there has the fovea's entropy under 1 bit.
- **G6**, in bits a row on odd rows (joined, `1/H` meet, `1/(τH)` meet):
  - close-capitals 2.99, 3.61, 3.66: **MISSED**;
  - long copies 42.8, 19.9, 9.7: held;
  - lowercase reversals 13.1, 4.75, 4.44: held;
  - the code panel 0.196, 0.208, 0.201: held;
  - the whole cross panel 3.98, 3.45, 3.43.

**G5's misread term.** I took the `1/H` meet's remaining cost on long copies for a pointer that is sharp and wrong. The fovea is
underconfident there. Its no-source share `f_∅` is spread over the alphabet, so its entropy counts `f_∅ log A` for a share it seldom
pays. `τ` raised the fovea's weight on long copies (19.9 to 9.7), for the opposite of the reason guessed.

**G6's misread term.** I took the meet's cost on close-capitals for the fovea's calibration. A pool whose weights sum to one gives
`m ∝ p^α f^β`, so any weight on the fovea tempers her face by `α`. Where her face writes the reference and the fovea is broad, the meet
heats her face. Millman's meet averages two readings of one log face, sources in parallel. Her face and the fovea read different
evidence, and evidence adds like sources in series: `log m = log p + log(f/u) − log Z`, which leaves her face as it is where the fovea
holds nothing beyond its floor.

**G7**, fixed at 06:09Z for the lead, a read with no training on the same split as G6. The meet in series, `m ∝ p·f` (each face as it
stands, the fovea's with its no-source share):
- **G7a.** Close-capitals within 0.15 bits a row of the joined 2.99.
- **G7b.** Lowercase reversals under 4.44 bits a row.
- **G7c.** Long copies under 9.7 bits a row.
- **G7d.** The code panel within 0.02 bits a row of the joined 0.196.

**G7 read by the lead** (relayed 06:11Z; bits a row on odd rows: joined, parallel `1/H`, parallel `1/(τH)`, series `p·f`, series
`p^(1/τ_p) f^(1/τ_f)`):
- close-capitals 2.99, 3.61, 3.66, 7.99, 16.7: **G7a MISSED** (the series costs 5 bits, not 0.15);
- lowercase reversals 13.1, 4.75, 4.44, 2.82, 1.91: **G7b HELD**;
- lowercase copies 11.1, 7.20, 7.11, 3.34, 3.72;
- long copies 42.8, 19.9, 9.69, 10.7, 30.7: **G7c MISSED** by 1.0;
- the code panel 0.196, 0.208, 0.201, 0.175, 0.111: **G7d MISSED** by 0.001 past the band, on the better side;
- product-w4 12.8, 12.2, 12.1, 13.5, 19.7; sum 0.77, 0.77, 0.75, 0.80, 2.01;
- the whole cross panel 3.98, 3.45, 3.43, 3.71, 6.27.

**G7a's misread term.** I took the fovea's no-source share for its belief that no operator applies. A source in series is evidence
only where it applies, and that it applies is a hypothesis of its own. Averaged over it with a prior `ρ`, the meet is
`m = [(1 − ρ) p + ρ Z m_s] / [(1 − ρ) + ρ Z]`, with `m_s ∝ p f/u` and `Z = Σ_u p(u) f(u)/u`. This equals the series with the fovea's
face `f′ = (1 − ρ) u + ρ f`, so the series is right once the fovea's no-source share is its probability of not applying. That share
stands too small on close-capitals, where the fovea is broad and wrong. It stands too large on long copies, where `τ` read the fovea
underconfident (0.11 to 0.30).

**M5**, fixed at 06:13Z before it was written, in `meet.py`:
- The switched series equals the series with `f′` to `1e-12`.
- On a synthetic of two regions, EM's `ρ` (the mean of each row's responsibility, `r_x = ρ (f(x)/u) / ((1 − ρ) + ρ f(x)/u)`) settles
  under 0.2 where the fovea points wrong and over 0.8 where it points right.
- Then the switched series codes the wrong region within 0.2 bits a place of her face alone, and the right region within 0.1 of the
  plain series.

**G8**, fixed at 06:13Z for the lead, a ruler's read with no training on G6's split. `ρ` is fitted by EM on even rows, one per region;
this keys by a named region, so it is a ruler's ceiling and no law. The switched series is read on odd rows:
- **G8a.** Close-capitals within 0.3 bits a row of the joined 2.99.
- **G8b.** Lowercase reversals under 3.0.
- **G8c.** Lowercase copies under 3.6.
- **G8d.** Long copies no more than the series' 10.7.
- **G8e.** The code panel under 0.18.
- **G8f.** The whole cross panel under 3.43.

**M5 scored** (06:14Z): hit on all three. The identity holds to 4.4e-16. EM's `ρ` settles at 0.000 on the wrong region and at 0.942 on
the right one. The switched series codes the wrong region at 0.322 bits a place, which is her face alone (the series 2.603). It codes
the right region at 0.925, against the series' 1.016.

**G8 read by the lead** (relayed 06:18Z; read half, fit and read halves alternating within each kind; bits a row: joined, series,
switched with `ρ` by EM on the fovea's own code, switched with `ρ` per kind fitted on the joint code):
- close-capitals 2.99, 7.99, 7.99, 2.99: **G8a MISSED** with the EM I gave (`ρ` settles at 0.999); held at the joint ceiling (`ρ` = 0);
- lowercase reversals 13.1, 2.82, 2.82, 2.82: **G8b HELD**;
- lowercase copies 11.1, 3.34, 3.34, 3.34: **G8c HELD**;
- long copies 34.8, 8.70, 8.70, 8.70: **G8d HELD**;
- the code panel 0.196, 0.175, 0.175, 0.175: **G8e HELD**;
- the whole cross panel 3.98, 3.71, 3.64, 3.07: **G8f MISSED** with that EM, held at the joint ceiling.

**G8's misread term: the responsibility's null.** I wrote `r_x = ρ (f(x)/u)/q(x)`, the fovea's own code against chance. In the
switched meet the hypothesis "the fovea does not apply" predicts her face, not chance. The prior weight on the series is
`π = ρZ/((1 − ρ) + ρZ)`, so `m = (1 − π) p + π m_s` and the responsibility is `r = π m_s(x)/m(x)`. Its evidence is
`f(x)/(uZ)`: the fovea's ratio at the reference over its mean ratio under her face. On close-capitals the fovea beats chance (it knows
the symbol is a capital) and loses to her face's own expectation (she knows that too). The joint code's covector at `ρ`'s logit is
exactly `π − r`, so descent of the joint comparison is EM's step for the switch, as the lead read.

**M6**, fixed at 06:19Z before it was written, in `meet.py`:
- **M6a.** The derivative of `−log m(x)` in `ρ`'s logit equals `π − r` to `1e-6` (central differences, 50 drawn places).
- **M6b.** A region where her face holds 0.6 on the reference and 0.3 on another capital, and the fovea 0.6 on that capital and
  0.15 on the reference. There, EM on the fovea's own code settles `ρ` over 0.9 and EM on the joint code under 0.1. The joint switch
  codes within 0.05 bits a place of her face alone.
- **M6c.** Where her face writes the reference at 0.95 and the fovea points at it, `π − r < 0`: the joint comparison credits the
  switch where her face is already right. A convex mixture's covector at its gate, `(f(x) − p(x))/m(x)`, is negative there whenever
  `f(x) < p(x)`.

**M6 scored** (06:20Z): hit on all three, after one correction to the check.
- **M6a.** The derivative agrees with `π − r` to 7.2e-8.
- **M6b, the first run.** It set `ρ ← r`, which is EM's M-step only where `Z = 1`, since the series' prior weight is `π`, not `ρ`. It
  drove the joint `ρ` to 1.0. The corrected check descends `ρ`'s logit by `π − r` (M6a). Then the own-code EM settles `ρ` at 1.0 and
  the joint code at 0.0001. The joint switch codes 0.738 bits a place, against her face's 0.737 and the series' 1.584.
- **M6c.** `π − r` = −0.00127 where her face writes the reference at 0.95 and the fovea points at it: the joint comparison opens the
  switch there, though weakly. The convex mixture's `(f(x) − p(x))/m(x)` is −0.442 there, which shuts its gate.

**G9**, fixed at 06:20Z for the lead: the law's own read, with no training of the machine. The switch is a kind of its own,
`ρ = σ(⟨a, r̂⟩ + ⟨a′, q̄⟩ + b)` on her read, fitted on the fit half by descending the joint code (covector `π − r` through `r̂` and
`q̄`) and read on the read half:
- **G9a.** The whole cross panel under 3.25 (the ceiling 3.07, the calibrated parallel meet 3.43).
- **G9b.** Close-capitals within 0.3 bits a row of 2.99.
- **G9c.** Lowercase reversals, lowercase copies and long copies within 0.3, 0.3 and 0.5 bits a row of the per-kind ceiling's 2.82,
  3.34 and 8.70.
- **G9d.** The code panel within 0.01 bits a row of 0.175.

**G9 read by the lead** (relayed 06:23Z; `read-switch-parts` and `tools/switch_ruler.py`, full-batch descent on the joint code over
the fit half of all three panels, 3,222 places, read on the read half):
- **G9a HELD.** The whole cross panel reads 3.014 bits a row, under the per-kind ceiling's 3.07.
- **G9b HELD.** Close-capitals 2.974 (`ρ` 0.09).
- **G9c HELD.** Lowercase reversals 2.86 (`ρ` 0.99), lowercase copies 3.37 (`ρ` 0.97), long copies 8.81.
- **G9d HELD.** The code panel 0.178.

**The held read** (lowercase kinds kept out of the fit, 2,850 places, read whole). Bits a row, against the series and her face alone:
- lowercase reversals: `ρ` 0.345, 5.81 (2.48, 23.9);
- lowercase copies: `ρ` 0.072, 7.42 (3.23, 13.5);
- close-lowercase: `ρ` 0.006, 31.1 (37.0, 31.5).

The switch fitted where she moves opens only partly on the set she never moved.

**Why the gain cannot carry it.** G4's gain sets how fast a store learns on the rows that reach it, and no lowercase move reaches it.
What carries the switch to a set it never saw is its key. The switch reads `⟨a, r̂⟩` at the act's own place, where her read is about to
write a lowercase letter, and `⟨a′, q̄⟩`, a mean over every place of the question, the set's symbols included. Both carry the set. A key
that serves every set reads what every set's rows share: the question's template, the places where every row's path converges.

**G10**, fixed at 06:24Z for the lead, a held read with no training (lowercase kinds kept out of the fit, read whole):
- The switch reads only the question's read weighed by her own agreement,
  `q̄_w = Σ_(q<p<a) w_p r̂_p / Σ w_p`, where `w_p` is her face's probability of the written symbol at `p`.
- `ρ = σ(⟨a′, q̄_w⟩ + b)`, fitted by the joint code as G9 was.
- The template words she codes cheaply weigh in, and the set's symbols, which she codes at near the log of the set's size, weigh out.

The guesses:
- **G10a.** Lowercase reversals: `ρ` over 0.8 and under 3.5 bits a row.
- **G10b.** Lowercase copies: `ρ` over 0.8 and under 4.5 bits a row.
- **G10c.** Close-lowercase within 1 bit a row of her face's 31.5, with `ρ` under 0.1.
- **G10d.** Close-capitals within 0.1 of 3.01, and the code panel within 0.01 of 0.179.

A second column with `⟨a, r̂⟩` dropped but `q̄` unweighted tells which of the two changes carries it.

**G10 read by the lead** (relayed 06:26Z; lowercase out of the fit, read whole). Each key below is fitted by the joint code.

| Key | Reversals: `ρ`, bits a row | Copies: `ρ`, bits a row | Close-lowercase | Close-capitals | Code | Long copies |
|---|---|---|---|---|---|---|
| `q̄_w` | 0.375, 4.47 | 0.684, 3.55 | `ρ` 0.000, 31.51 | 3.13 | 0.176 | 8.76 |
| `q̄` alone | 0.664, 3.19 | 0.840, 3.36 | `ρ` 0.004, 31.25 | 3.03 | 0.177 | 8.74 |
| `r̂ + q̄` (G9) | 5.81 | 7.42 | | | | |

Scores on `q̄_w`:
- **G10a MISSED.**
- **G10b MISSED** on its `ρ` clause (3.55 is under 4.5).
- **G10c HELD.**
- **G10d MISSED** by 0.02 on close-capitals; the code panel held.

**G10's misread term.** I took the set's symbols in the question for what carries the set into the key. The set entered at the act's
own place: dropping `⟨a, r̂⟩` alone carries the switch across sets (reversals 5.81 to 3.19). The question's operand places carry the
move's structure along with the set. Weighing them out by her agreement drowned that part, as the lead read.

**M7**, fixed at 06:27Z before it was written, in `meet.py`. Under the switched series
`m(x) = p(x)[(1 − ρ) + ρ f(x)/u] / [(1 − ρ) + ρZ]`, with the fovea's face `f = Σ_k π_k g_k` and `π_k` a softmax over its kinds:
- **M7a.** Her logits take exactly `m − e_x`, the joint residual, with no weight.
- **M7b.** The kinds' log-weights take `π (E_(m_s)[F_k/f] − π_k) − r (F_k(x)/f(x) − π_k)`, where `F_k = π_k g_k` and `π` is the
  series' prior weight.

Both agree with central differences to `1e-6` on 50 drawn places.

**G11**, fixed at 06:27Z for the lead's arm. The switched series replaces the parallel meet as the join under the fovea's budget. The
switch is `ρ = σ(⟨a′, q̄⟩ + b)`, a kind of its own founded from the `q̄`-alone fit. It is trained by `π − r` at the line's rate, for
1,800 sections beside its control. Scored at the arm's saved mean, with the writes read first:
- **G11a.** Lowercase reversals' items 1 to 3, teacher-forced, under 1.5 bits a place.
- **G11b.** Lowercase reversals written whole in at least a quarter of their rows.
- **G11c.** Lowercase reversals and lowercase copies under 3.6 and 3.8 bits a row.
- **G11d.** Close-capitals within 0.1 bits a row of the control, and the code panel within ±0.05.

**M7 scored** (06:27Z).
- **M7a HIT.** Her logits' covector agrees to 2.6e-9.
- **M7b MISSED** its stated bound at the stated step: 7.6e-6 relative at `h = 1e-6`.
  - The misread term is the check's own round-off, not the formula. The absolute gap is 1.7e-9, on a place where the covector is only
    4.1e-5, so the error is the float's spacing over `h`.
  - The same places read 4.1e-7 relative at `h = 1e-5` and 8.2e-8 at `h = 1e-4`. That read was made in a host session, and `meet.py`
    keeps the stated step.

**What the lead reported at 06:55Z.** F25 (the parallel `1/H` meet beside FWA, 1,800 sections) was not taken.
- Lowercase reversals, teacher-forced: items 4 to 6 read 0.004 bits a place, and items 1 to 3 read 1.61.
- Lowercase moves were written whole 0 of 96 times.
- F26 (G11's arm, FWS beside FWA) is on the card. Its switch is founded from the question-alone fit on FWA0, the arm's start.
- On FWA0 that fit opens little on lowercase: reversals `ρ` 0.09 (10.6 bits a row), copies `ρ` 0.21 (3.03). FWA's mean read 0.66 and
  0.84. Outside every act the founded bias gives `ρ` 0.90.

**What follows.** G11 stands as fixed. Two consequences:
- **The switch cannot follow its key's geometry at the line's rate.** The question read came to carry the move across sets only
  through FWA's 1,800 sections. At `2^-12`, with a credit of about `10^-3` where her face is right (M6c), the founded slopes barely move
  in an arm.
- **Outside acts the switch stands at 0.90.** Where her face disagrees with the fovea (`Z` = 0.1), the series' prior weight `π` is
  still 0.47. So the held passage's code in nats a place is the read that shows whether prose pays for it.

**G12**, fixed at 06:56Z for the lead: a free read of FWA0's founded switch applied to FWA's mean state, lowercase held out. Lowercase
reversals' `ρ` stays under 0.3: FWA0's slopes do not read FWA's geometry.

**G13**, fixed at 06:56Z for the next arm. The switch takes its own gain, G4's law on the switch:
- `P₀` is the founding fit's inverse Hessian of the joint code (its own uncertainty), and one Laplace step a row moves `(a′, b)`.
- Founded from FWA0's fit, 1,800 sections beside F26: G11's four counts hold, where F26 misses G11a.

**G12 read by the lead** (relayed 06:58Z; `switch_ruler.py apply=`). **HELD.** FWA0's founded switch, applied unchanged to FWA's mean
questions:
- lowercase reversals: `ρ` 0.095, 8.89 bits a row;
- lowercase copies: `ρ` 0.185, 5.26 bits a row;
- moved sets: 0.52 to 0.55; closes: 0.001 to 0.004.

The integer founding reproduces the float fit on FWA0's own questions to three decimals.

**The lowercase copy's second place** (`read-routes` on FWM2's mean). How much of the reference each face holds:

| Place | Fovea | Her face | Joined |
|---|---|---|---|
| Lowercase copy, items 1 to 3 | 0.04 | 0.25 | 0.20 |
| Lowercase copy, items 4 to 6 | 0.08 | | |
| Lowercase copy, the spaces after items 1 to 3 | 0.26 | 0.60 | 0.69 |
| Lowercase reversal, items 1 to 3 | 0.63 | | |
| Lowercase reversal, items 4 to 6 | 0.998 | | |

**Two terms, not one.**
- **Items 1 to 3 lack the landmark.** The copy's first source is the operand's start, which stands at no fixed offset from her act.
- **Items 4 to 6 are not a landmark's absence.** Once three items are written, teacher-forced, the copy's lag is in the coincidences.
  A fovea holding 0.08 there means either that its lag kind does not hold the row's lag, or that the kinds' weighing turns it down. The
  kinds' key reads `⟨a_k, r̂⟩` at the act's own place, the term that carried the set into the switch's key (G10). The reversals' mirrors
  survive on lowercase, so it may be the lags that this key turns down.

**G14**, fixed at 06:59Z for the lead, a read on FWM2's mean at lowercase copies' items 4 to 6:
- **G14a.** The lag kind's own face, before the kinds are weighed, holds over 0.8 of the reference.
- **G14b.** The lag kind's weight among the kinds stands under 0.2 there, against over 0.5 at the capital copies' items 4 to 6.

If both hold, the kinds' key drops `⟨a_k, r̂⟩` as the switch's did.

**G15**, fixed at 06:59Z for the lead, a read on the same state.
- The operand's first place is the question's largest rise of her news, `c_t − c_(t−1)`, in over 80% of lowercase copy rows and over
  80% of capital copy rows.
- This is the copy's landmark: an edge of her news, read by the landmark law on the news's first difference (one law on another
  stream). The copy's first source is that edge.

**G14 and G15 read by the lead** (relayed 07:01Z; `read-copy-terms` on FWM2's mean, cross panel, 32 rows a kind).

G15, rows whose operand's first place is the question's largest rise of her news:

| Kind | Rows | Score |
|---|---|---|
| Lowercase copies | 18 of 32 | MISSED |
| Capital copies | 17 of 32 | MISSED |
| Digit copies | 32 of 32 | |
| Bracket copies | 32 of 32 | |
| Lowercase reversals | 24 of 32 | |
| Capital reversals | 15 of 32 | |

G14, the held lags' own face on the reference and their share among every kind, in thousandths:

| Place | Own face | Share |
|---|---|---|
| Lowercase copies, items 1 to 3 | 356 | 0 |
| Lowercase copies, items 4 to 6 | 800 | 17 |
| Lowercase copies, items 7 on | 1000 | 172 |
| Capital copies, items 4 to 6 | 15 | 0 |
| Digit copies, items 4 to 6 | 0 | 0 |
| Bracket copies, items 4 to 6 | 47 | 0 |
| Reversals, every set | 0 to 24 | 0 |

- **G14a MISSED** by its letter: 0.800 at the bound, not over it.
- **G14b HELD** at lowercase copies (under 0.2) and **MISSED** at capital copies (0.000, not over 0.5).

**G15's misread term.** The edge of a run is a change of the news's level, not its first difference. Inside a random operand, a rise
from a cheap letter to a dear one is as large as the rise at the operand's start. That holds wherever the template and the operand are
letters of one kind. Digits and brackets are unlike the verb's letters, so there the rise at the start stands alone (32 of 32).

**G14b's misread term.** I expected the moved sets' copies to keep the held kind open. The budget's convex mixture credits a kind only
where the fovea beats her face. On the moved sets she writes every copy, so the held lags were only ever charged, and the weighing shut
them at every answer item of every move. That is the gate's failure in the kinds. Under the switched series the kinds take M7b's
covector, `− r (F_k(x)/f(x) − π_k)` against `π E_(m_s)[F_k/f]`. That credits a kind wherever it agrees with the written symbol, in
proportion to the responsibility.

**G16**, fixed at 07:02Z for the lead: a read before the kinds' arm, with no training of the machine.
- The kinds' key reads `q̄` alone.
- The weights `(a′_k, b_k)` are founded by a fit on the switched series' joint code over FWA0's moved sets, as the switch was.
- Lowercase is held out, then read whole.

The guesses:
- **G16a.** The held kind's share at lowercase copies' items 4 to 6 stands over 0.5.
- **G16b.** Lowercase copies read under 3.0 bits a row (3.36 with the switch alone).
- **G16c.** Lowercase reversals no worse than the switch alone's 3.19 + 0.2.

**G17**, fixed at 07:02Z for the lead, a host read on FWM2's mean. The operand's first place is the question's single change point of
her news level, the split of the question's places into two runs that most separates their mean news. It holds in over 80% of the
lowercase copy rows and of the capital copy rows.

**G17 read by the lead** (relayed 07:04Z; `read-copy-terms` on FWM2's mean, cross panel). **HELD.** The rise
`n₁n₂/n·(m₂ − m₁)²` is the question's single change point of her news level over places 1 to the act's first. It falls at the operand's
first place in 32 of 32 rows of every move kind (copy, reverse, close) of every set (lowercase, capitals, digits, brackets). The
arithmetic kinds read 0 of 32 to 0 of 64. There the ruler's "operand" is the place after the first space, not where a sum's operands
begin, so that count reads the ruler's parse and not the law.

**G11 read by the lead** (relayed 07:57Z). F26 is G11's arm: the switched series founded on FWA0's moved sets, beside FWA. It was scored
on p324 and was not taken. Paired against FWA:
- the code panel reads −0.104 and the cross panel −0.480 bits a row (z −3.5), long copies −9.51;
- close-capitals read 2.20 bits a row against 7.36;
- lowercase reversals, teacher-forced, items 1 to 3 read 3.259 bits a place against 3.126, and items 4 to 6 read 4.212 against 0.937;
- lowercase copies' items 1 to 3 read 2.828 against 2.896;
- whole rows read: lowercase reversals 20.9 against 29.8, lowercase copies 12.6 against 10.5;
- lowercase moves were written whole 0 of 96 times ("reverse r t" wrote "t right"), cross 447 against 448, code 231 against 226.

- **G11a, G11b, G11c MISSED.**
- **G11d MISSED on the better side:** close-capitals fell 5.16 bits a row, far past the ±0.1 fixed.

**G11's misread term.** I keyed the switch on the question alone, one value for the whole act. That dropped the evidence the act's own
written items bring. FWA's gate read her read at the act's place, which carries the items already written, and it opened from 0.09 at
items 1 to 3 to 0.52 at items 4 to 6. F26's switch stays at its founded 0.09 on lowercase through every item, which is why items 4 to 6
rose from 0.94 to 4.21. G10 was right that her read at the act's place carries the set. It also carries the act's own news, and that
part carries across sets.

**The term.** Whether the fovea applies is fixed over an act, so the switch's posterior runs along the act by Bayes, with unit weight
and nothing learned: `logit ρ_(i) = ⟨a′, q̄⟩ + b + Σ_(j<i) log(m_s(x_j)/p(x_j))`. Each step is `log(f(x_j)/(u Z_j))`, so the switch at
item `j + 1` is the responsibility at item `j` read back in the switch's units (`logit ρ_(j+1) = logit r_j − log Z_j`). The key's read
founds the switch's store at the act's start, and each written item charges it by its own news ratio.

**M8**, fixed at 08:02Z before it was written, in `meet.py`.
- **M8a.** `logit ρ_(j+1) − logit ρ_j = log(m_s(x_j)/p(x_j)) = logit r_j − log Z_j − logit ρ_j`, to 1e-12 on 50 drawn places.
- **M8b.** On a synthetic act shaped like a lowercase reversal, teacher-forced, the running switch codes items 1 to 3 under 1.5 bits a
  place and items 4 to 6 under 0.1. The switch held at its founded `ρ₀` codes them over 2.0 and over 1.0. The act's shape: an alphabet
  of 96; her face 0.05 on the reference; the fovea 0.6 on it at items 1 to 3 and 0.997 at items 4 to 6; `ρ₀` 0.09.
- **M8c.** Under free writes the place hears itself. The expected step is `−D(p‖m_s) ≤ 0` under draws from her face and
  `D(m_s‖p) ≥ 0` under draws from the series, on every one of 50 drawn places, so each regime confirms itself and the lock is a choice.
  The case is a confidently wrong fovea: 0.9 on a symbol her face gives 0.05, her face 0.6 on the reference, from `ρ₀` 0.5.
  - Teacher-forced acts shut it (`ρ` under 0.01 after item 2) in all of 1,000 acts.
  - Free writes drawn from the running mixture lock it open (`ρ` over 0.9 at item 6) in over 70% of them.

**G18**, fixed at 08:02Z for the lead: a read with no training of the machine, on FWS's mean (F26 at +1,800). The switch runs along each
act by M8's law, founded at the act's start by FWS's own `⟨a′, q̄⟩ + b`, and is outside every act as in F26.
- **G18a.** Lowercase reversals, teacher-forced, items 4 to 6 under 1.0 bits a place (F26 4.21, FWA 0.94).
- **G18b.** Items 1 to 3 under 2.0 bits a place (F26 3.26). Item 1 stays at the key's prior, so the gain is at items 2 and 3.
- **G18c.** Lowercase reversals' whole rows under 12 bits a row (F26 20.9, FWA 29.8).
- **G18d.** Close-capitals within 0.2 bits a row of F26's 2.20, and the code panel within ±0.02 of FWS.
- **G18e.** With the running switch in the writer, lowercase reversals are written whole in at least 6 of 96 rows. My estimate is about
  9: item 1 writes the reference about a quarter of the time, and then the switch locks open on the fovea.

**M8 scored** (08:04Z; `meet.py`, 1.1 s wall on one host thread).
- **M8a HIT.** The step and the responsibility read back agree to 4e-15.
- **M8b: three counts HELD, one MISSED.**
  - The running switch codes items 1 to 3 at 0.859 bits a place and items 4 to 6 at 0.001.
  - The held switch codes items 4 to 6 at 1.494.
  - The held switch codes items 1 to 3 at 1.982, not over 2.0. The misread term: I estimated the held switch from a fovea whose
    remainder sits on the symbols her face favours, which brings `m_s` at the reference near 0.65. With the remainders spread evenly,
    as the check declares, `m_s` is 0.88 and the held switch codes 0.02 under the bound.
- **M8c HIT.**
  - The expected steps keep their signs on 50 of 50 places.
  - Teacher forcing shuts the wrong fovea to `ρ` 5.2e-4 after item 2.
  - Free writes lock it open in 795 of 1,000 acts.

**G18 read by the lead** (relayed 08:09Z). The read was on FWS's `MEAN.1800`, with a host ruler (`tools/switch_ruler.py running=`) and
FWS's own key. The evidence is read as `log₂ f(x) − log₂ Σ p f`, which is `log₂(m_s(x)/p(x))`. The ruler's held switch reproduces the
engine's reads to the third digit (lowercase reversals 20.929 against 20.93 bits a row). Teacher-forced, held against running:
- **G18a HELD.** Lowercase reversals' items 4 to 6 went from 4.213 to 0.013 bits a place.
- **G18b HELD.** Items 1 to 3 went from 3.259 to 1.575.
- **G18c HELD.** Whole rows went from 20.93 to 4.70 bits a row.
- **G18d HELD.** Close-capitals went from 2.202 to 2.222, and the code panel moved −0.0015 bits a row over 256 rows.
- The switch's mean on lowercase reversals went from 0.40 to 0.91.
- Lowercase copies went from 12.56 to 12.71 (`ρ` 0.47 to 0.68), close-lowercase from 34.7 to 34.6, and four-digit products from 13.67
  to 13.79. Every other cross kind moved by 0.01 or less.
- **G18e** needs the writer. The lead is building the running switch into the engine (declared word `switched running`), with the
  evidence's path back into her logits and the kinds held.

**What the copies say.** On a lowercase copy the fovea holds 0.04 to 0.08 of the reference (FWM2), so opening the switch there costs a
little. The copy's terms are the kinds (G16) and the landmark (G17), not the switch.

**M9**, fixed at 08:10Z before it was written, in `meet.py`. At the field's own temperature, a free write equals the reference row with
probability `2^(−c)`, where `c` is the row's teacher-forced code in bits. On the reference's path the running switch reads the same
items. On M8b's synthetic act, the share of 20,000 free acts written whole stands within three standard errors of `2^(−c)`.

**G19**, fixed at 08:10Z for the arm FWR. FWR runs from FWS0 with the running switch, 1,800 sections beside FWS, and is read at its
mean:
- **G19a.** Teacher-forced lowercase reversals' items 4 to 6 under 0.1 bits a place.
- **G19b.** Items 1 to 3 within 0.3 of G18's 1.575.
- **G19c.** Whole rows under 6 bits a row.
- **G19d.** Close-capitals within 0.2 of FWS, the cross panel no more than 0.05 bits a row over FWS, and the code panel within ±0.02.

The reason: lowercase never reaches the key, and on the moved sets the evidence opens the switch at the later items, where `π_i − r_i`
then shrinks. So training moves the key little, and the read stands near G18's.

**M9 scored** (08:12Z; `meet.py`, 3.0 s wall on one host thread). **HIT.** The act's teacher-forced code is 2.579 bits, so
`2^(−c)` is 0.1674. Of 20,000 free acts, 0.1709 were written whole, 1.34 standard errors away. G18e can therefore be read before the
build: the expected count of whole writes is `Σ_rows 2^(−c_row)` over the 96 rows of G18's teacher-forced read.

**M9 read on the state by the lead** (relayed 08:11Z). The read was on FWS's `MEAN.1800`, over the cross panel, with every place of a
row listed where the fovea holds, so each row's code is whole. Under FWS's own held switch, `Σ_rows 2^(−c_row)` expects 447.02 whole
writes of 672, and 447 were written. By kind:

| Kind | Expected | Written |
|---|---|---|
| Close-capitals | 16.5 | 16 |
| Capital reversals | 29.3 | 27 |
| Four-digit products | 8.2 | 7 |
| Sums | 54.0 | 54 |
| Differences | 56.0 | 58 |

The writer draws from the read, so F25's 0 of 96 came from its code and not from its writer. Under the running switch the sum expects
449.96 whole writes of 672:
- lowercase reversals 2.73 of 32 (0.12 held);
- lowercase copies 0.75 (0.42);
- close-lowercase 0.00.

- **G18e MISSED by M9's read:** about 3.5 of 96 are expected, against at least 6.
- **The misread term.** My estimate of about 9 took all 96 lowercase rows as reversals. They are three kinds of 32, and only the
  reversals are the switch's. I also took the synthetic's items 1 to 3 at 0.86 bits a place, where the state codes them at 1.58.

**The reversal's row now sits at items 1 to 3.** The 4.70 bits a row are about three items at 1.58. Two terms share them:
- the switch's prior at item 1, where no item of the act has been written yet, so only the key speaks (G13's term);
- the fovea's own hold, the floor with the switch fully open, `−log₂ m_s(x)` (the fovea's kinds and the reversal's landmark).

**G20**, fixed at 08:13Z for the lead: a host read on FWS's `MEAN.1800` of lowercase reversals under the running switch, item by item.
- **G20a.** With the switch fully open (`ρ` = 1), items 1 to 3 code under 1.0 bits a place. More than a third of their 4.7 bits a row
  is then the switch's prior, and not the fovea's hold.
- **G20b.** Under the running switch, item 1 carries over 40% of items 1 to 3's code.
- **G20c.** The switch before item 1 stands under 0.5.

**G20 read by the lead** (relayed 08:15Z; FWS's `MEAN.1800`, lowercase reversals under the running switch, bits a place, `ρ` the switch
before the item):

| Item | Rows | Running | `ρ` = 1 | `ρ` before |
|---|---|---|---|---|
| 1 | 32 | 2.853 | 1.416 | 0.395 (median 0.411) |
| 2 | 32 | 1.163 | 0.978 | 0.923 (median 0.982) |
| 3 | 28 | 0.585 | 0.582 | 0.998 |
| 4 to 6 | | 0.028, 0.003, 0.001 | the same | |

Items 1 to 3 sum to 144.89 bits running and 92.93 at `ρ` = 1.

- **G20a MISSED by its number:** with the switch fully open, items 1 to 3 code 1.010 bits a place, not under 1.0. Its clause holds: the
  switch's prior is 0.359 of items 1 to 3's code, more than a third.
- **G20b HELD:** item 1 carries 0.630 of items 1 to 3's running code.
- **G20c HELD:** the switch before item 1 stands at 0.395.

For contrast:
- capital reversals' item 1 codes 0.146 running and 0.120 at `ρ` = 1, with `ρ` 0.83;
- lowercase copies' item 1 codes 4.17 running and 4.81 at `ρ` = 1.

**G20a's misread term.** I spread G9's series floor (2.48 bits a row on FWA) evenly over items 1 to 3. The fovea's floor stands where no
item of the act agrees yet: 1.42 bits at item 1, 0.98 at item 2 and 0.58 at item 3. It falls as the mirror gathers agreement.

**The floor is the kinds' key** (`crates/engine/src/field/fovea.rs`). The fovea's evidence for a source, `E_d = Σ code` over the places
that agree back from the present, is already Bayes' running posterior. `2^(E_d) = Π 1/p(x_j)` is the ratio of a source that writes `x_j`
surely to her face. So the running law already stands inside the fovea, and what remains at items 1 and 2 is its prior:
- **At item 1** nothing agrees yet. Only a centre's prior and the kinds' log-weight from her read and `q̄` speak: capitals 0.12 bits,
  lowercase 1.42.
- **At item 2** the held lag and the mirror share item 1's agreement (the module's own note: the held lag of the same agreement stands a
  bit over the mirror). Only the kinds' key splits them.

Her read at the act's place carries the set into the kinds' key, as it did into the switch's (G10). This is G16's term, and on lowercase
reversals it is the larger term: 2.98 bits a row of floor, against 1.63 of the switch's prior.

**G21**, fixed at 08:18Z for the lead: G16's read extended to the reversals. It is a host read on FWS's `MEAN.1800` under the running
switch, with no training. The kinds' key reads `q̄` alone, its weights founded by a fit on the joint code over the moved sets, and
lowercase is held out and read whole.
- **G21a.** Lowercase reversals' item 1 at `ρ` = 1 falls from 1.42 to under 0.6 bits a place.
- **G21b.** Item 2 at `ρ` = 1 falls from 0.98 to under 0.4.
- **G21c.** Lowercase reversals' whole rows under the running switch fall from 4.70 to under 3.2 bits a row.
- **G21d.** `Σ_rows 2^(−c_row)` over the 32 lowercase reversal rows rises from 2.73 to over 5.
- **G21e.** Capital reversals' item 1 is no worse than 0.146 + 0.05.

**G13's two terms**, fixed for the lead at 08:18Z (relayed question of 08:16Z).
1. **A row's information is its covector squared**: `I_row = ln 2 · G²`, with `G = Σ_t δsw_t` over the act's places, in bits of code a
   bit of logit. The act's regime is a hidden label, so the row's Fisher information is its expected squared score. For an act-level
   mixture this is `E[(R − ρ₀)²] = Var R = ρ₀(1 − ρ₀) − E[R(1 − R)]`: it equals `ρ₀(1 − ρ₀)` where acts reveal the regime, and is less
   where they do not.
   - `G²` is non-negative row by row, where the observed form can go negative and break the rank-one step.
   - It is unbiased for the information.
   - It is zero on a row that leaves the switch where it was, which told the key nothing.
   - In bits of code and of logit the covector carries no `ln 2` and the curvature carries one (a Bernoulli's is `ln 2 · ρ(1 − ρ)`).
   - The step `G/(1 + I xᵀPx)` saturates at large `G`, so no single row throws the key.
2. **Outside every act the bias is split.** `b_act` stands in the act's key `x = (q̄, 1)`, and `b_out` stands alone outside acts. Both
   are founded at the start state's `b`, so the split changes nothing at founding.
   - The act's key takes the rows' steps, and `b_out` keeps the comparison and rate it has in FWR.
   - One coordinate under both would let about 10⁴ prose places a section pin the act's intercept.
   - Holding prose would leave prose's switch at an intercept no prose place charges.
3. **`P₀`** uses the same information as the steps: `(Σ_rows ln 2 · G_row² x xᵀ + Λ)⁻¹`, at the refit's optimum under the running
   switch, with `Λ` the fit's own regulariser.
   - No leak on `P` in this arm.
   - A store's finite quality would leak `P⁻¹` at the key's drift rate. That is a later term, once the arm shows how fast the key drifts.

**G22**, fixed at 08:18Z for G13's arm beside FWR, from the same start state, 1,800 sections, read at its mean. G13 as fixed was for an
arm beside F26, which will not run.
- **G22a.** The switch before item 1 on lowercase reversals stands over 0.55. The key follows its own state's geometry toward G10's fit
  on FWA's mean, 0.66.
- **G22b.** Lowercase reversals' whole rows code at least 0.6 bits a row under FWR's.
- **G22c.** Close-capitals within 0.2 bits a row of FWR, the cross panel no more than 0.05 over FWR, and the code panel within ±0.02.

**G22's founding** (the lead, relayed 08:29Z; agreed at 08:30Z). The key's own gain is built on the host:
- the rows' covectors along `q̄` equal the return's slope covector entry for entry;
- their sum equals the act's bias covector;
- one act's step matches its rational form within a count.

`P₀` takes each fit row's expected information at the founded key, `ln 2 · ρ₀(1 − ρ₀)`, and not the observed `ln 2 · G²`. The fit's
rows are in sample. At the fit's optimum the key nearly interpolates FWA0's 432 rows (lowercase held out), so `|G|` averages 0.008 bits,
and `G²` reads information as missing exactly where the fit has spent it. The two forms give:

| Form | Logit's spread along a row (median) | Bias sd | Largest step one act can make |
|---|---|---|---|
| Observed | 11.6 bits | 24.7 | about 7 bits, at `G` ≈ 0.1 |
| Expected | 3.9 bits | 13.5 | about `√(s/ln 2)/2` ≈ 2.3 bits |

`ρ₀(1 − ρ₀)` is the information of an act that reveals the regime, the upper bound of `Var R`. On these moves acts do reveal it (items 4
to 6 run at `ρ` ≈ 1). Online every act is out of the fit, so the steps take `ln 2 · G²`. The arm's start state FWG0 is FWR0 with
`b_act = b_out` = FWS0's 3.18 bits and this `P₀`. G22 stands as fixed.

**The held passage read by the lead** (relayed 08:31Z). The read was `read-loudness` at `MEAN.600`, FWS beside FWA, over 11 slices of
20,000 places (220,961 places). FWS costs prose +0.0072 nats a place (0.7249 against 0.7177), and every slice pays:

| Slice | Cost (nats a place) |
|---|---|
| Code | +0.0017 |
| Logic | +0.0034 |
| Theory | +0.0041 |
| Harness | +0.0043 |
| Science | +0.0053 |
| Books | +0.0055 |
| Acts | +0.0086 |
| Dialogue | +0.0088 |
| Web | +0.0095 |
| Wikidata | +0.0129 |
| Wave | +0.0154 |

By surprise fifth the cost is +0.000, +0.001, +0.007, +0.027 and +0.001. On wave, the first four fifths pay +0.015 to +0.075 and the
fifth gains −0.125. Outside acts the switch stands at the bias alone, `ρ` 0.90. It costs the places where her face is unsure and the
fovea points at a source that is not there.

**The term: the same law a third time.** Outside an act the regime is not fixed over a span, but it persists. So the switch is a
fixed-share store (the forward filter of a regime with a hazard; atlas `receiver.population-floored-switching`):

`ρ_i = (1 − h) ρ̃_(i−1) + h σ(b_out)`,

where `ρ̃_(i−1)` is the posterior after place `i − 1` in the switch's units (`logit r − log Z`). Each place's news ratio charges the
store, and it leaks to its base at its hazard. Inside an act the act's founding resets it, and its hazard is nil over the act. A constant
`b_out` cannot tell the fovea's right points from its wrong ones, and a running store can. The hazard is handed in by no number: a mixture
over the hazards `2^(−j)` adapts to where the switches fall (atlas `switching.hazard-ladder-bound`). The host read fits one `h` to see
where it stands.

**G23**, fixed at 08:32Z for the lead: a host read with no training, on FWS's `MEAN.600` held passage beside FWA. `b_out`, and `h` where
it runs, are fitted by the joint code on the first half of each slice's places and read on the second half. Acts keep the running switch.
- **G23a.** With `b_out` alone fitted (a constant switch outside acts), the cost falls from +0.0072 to between +0.003 and +0.006 nats a
  place.
- **G23b.** With the fixed share (`b_out` and `h` fitted), the cost falls under +0.002 nats a place, and every slice's under +0.004.
- **G23c.** Under the fixed share, the fourth surprise fifth's cost falls under +0.008, and wave's fifth fifth keeps a gain under −0.08.
- **G23d.** The fitted `h` stands between `2^(−6)` and `2^(−2)` a place.

**G23's premise, read from the code by the lead** (relayed 08:33Z; checked here in `crates/athena/src/ruler/loudness.rs`, which opens
each held place alone in `OwnedRegion::plain`). The loudness read carries no fovea and no switch. FWS's +0.0072 is her own face alone,
after 600 sections trained under the switched series, and not `ρ` 0.90 at the read.

**G23 cannot be read as fixed.** Its misread term: I took the held passage's read for the joined face. It is her face alone. A switch
outside acts, constant or running, never opens in that read.

**The cost is a term of training.** In training, prose is read as strands, the series joins the fovea there, and her logits take the
joined residual `m − e_x` (M7a). Where the fovea points at a wrong symbol under `ρ` 0.90, `m` carries that point, and her residual
pushes the pointed symbol down to cancel it. She learns to discount the fovea's coincidences where the fovea overreaches, and read alone
she pays for that discount where she is unsure (q3, q4). So the term is the same switch, at training time. A switch that shuts where the
fovea's points have been missing leaves those places' residual to her alone.

**G24**, fixed at 08:35Z for the lead's strand read. The read is host-only and trains nothing: FWS's `MEAN.600` held passage, read as
strands with the fovea joined, with `p(x)`, `f(x)` and `Σ p f` dumped a place. `b_out`, and `h` where it runs, are fitted on each
slice's first half and read on its second.
- **G24a.** Under FWS's constant `ρ`, the joined code stands under FWA's plain code (0.7177) by at least 0.003 nats a place. The pair
  codes the held passage better than her face alone did before the fovea.
- **G24b.** `b_out` alone, fitted, lowers the joined code by under 0.002 nats a place against FWS's constant `ρ`.
- **G24c.** The fixed share lowers it by over 0.003, with most of the fall in the third and fourth surprise fifths.
- **G24d.** The fitted `h` stands between `2^(−6)` and `2^(−2)` a place.

**G24 read by the lead** (relayed 08:49Z). The held passage's stretches were read as strands with the fovea joined, 11 slices, on FWS's
and FWA's `MEAN.600`. Each slice was fitted on the first half of its stretches and read on the second (108,627 places). A strand read is
causal, so it stands far above the plain read's 0.72. Nats a place:

| Read | Nats a place |
|---|---|
| FWS's pair as read (`ρ` 0.90 outside acts) | 1.819 |
| FWS's face alone | 1.921 |
| FWS with `b_out` fitted (about −2.5 bits, `ρ` ≈ 0.15) | 1.556 |
| FWS under the fixed share | 1.536 |
| FWA's own pair | 1.412 |
| FWA's face alone | 1.415 |

- **G24a MISSED.** FWS's pair stands 0.41 above FWA's. My bound named the plain read, which is not comparable.
- **G24b MISSED.** `b_out` alone lowers the code by 0.264, not under 0.002.
- **G24c MISSED on its clause.** The fixed share lowers it by 0.284, but the fall is in q5 (−1.65). By fifth: q1 +0.03, q2 +0.18,
  q3 +0.22, q4 −0.20.
- **G24d MISSED.** `h` fits `2^(−1)` in seven slices, 1 in three and `2^(−2)` in one.

**The misread terms.**
- **(a, b).** I took `b` at 3.18 bits as a prose prior. It is the acts' founding intercept, carried outside acts where no fit read it.
- **(c).** The fovea's confident wrong points cost most where neither receiver knows the symbol, not where she is unsure.
- **(d).** Outside acts the persistence is already in the fovea's own runs (`E_d`), so a second running layer finds no memory.

The switch runs only where a regime is fixed over a span that the fovea's runs cannot see: an act. Training under `ρ` 0.90 also took her
own strand code from 1.415 to 1.921. The writer reads prose as strands, so this is what her prose writes pay. `read-loudness`'s plain
regions showed +0.007 of it.

**The order** (fixed for the lead at 08:50Z).
1. FWR stays running.
2. FWRB is FWR0 with the bias split and `b_out` founded by the strand fit on FWS0, the arm's own start. It runs beside FWR.
3. G22's arm runs from FWRB0, beside FWRB.

Every switched-series arm is also read on the held passage as strands.

**G25**, fixed at 08:50Z for FWRB beside FWR, read at its mean with the held passage read as strands as in G24:
- **G25a.** FWRB's pair within 0.05 nats a place of FWA's pair (1.412).
- **G25b.** FWRB's face alone within 0.10 of FWA's face alone (1.415).
- **G25c.** Acts: lowercase reversal rows within 0.5 bits a row of FWR's, close-capitals within 0.2, the cross panel within 0.1.
- **G25d.** `b_out` at the mean within 0.5 bits of its founding.

**G21 read by the lead** (relayed 08:52Z; FWS's `MEAN.1800`, no training; `read-kind-parts`, `tools/kind_ruler.py`).
- **Calibration.** From the state's own kinds, the ruler reproduces G18 and G20: lowercase reversals 4.714 against 4.699 bits a row,
  and item 1 2.853, with 1.417 at `ρ` = 1.
- **The fit.** The kinds' key was read from `q̄` alone, fitted by the joint code under the running switch with the switch's path held.
  It used alternate rows of each moved kind of the cross, code and long panels, 300 steps, 0.200 to 0.179 bits a place.
- **The read.** It was made on the other rows, with the lowercase kinds whole.

- **G21a HELD.** Lowercase reversals' item 1 at `ρ` = 1 fell from 1.417 to 0.520 bits a place.
- **G21b HELD.** Item 2 at `ρ` = 1 fell from 0.979 to 0.251.
- **G21c HELD.** Whole rows under the running switch fell from 4.70 to 1.50 bits a row.
- **G21d HELD.** `Σ_rows 2^(−c_row)` rose from 2.73 to 14.40 of 32.
- **G21e HELD.** Capital reversals' item 1 reads 0.013 on its read rows.

Beside them:
- lowercase copies fell from 12.69 to 6.08 bits a row (expected whole writes 0.75 to 3.51 of 32);
- close-lowercase is unmoved at 34.8;
- close-capitals read 2.86 on its read rows.

The fitted centres' biases were still drifting at step 300 (3.2 to 3.9 bits) while the code had flattened at 0.1784 to 0.1786.

**What G21 shows.** A key read from the question alone carries the move across sets at both levels, the switch (G10) and the fovea's
kinds. The drift at flat code is one of two things:
- **Collinearity.** A bias trades against the slope along `q̄`'s mean, since `q̄` is never zero on an act. Then
  `b_k + ⟨a_k, mean q̄⟩` holds still.
- **Separation.** A centre always reads the reference on the moved sets, so its log-weight climbs toward a store at rest. Then that sum
  rises.

Either way the founding stands at the regularised optimum, with the fit's own prior as the store's finite quality.

**The order** (08:53Z): FWR, FWRB, then FWK (the kinds keyed on `q̄` alone, refitted on FWRB0), then G22's arm. The kinds' term is
several times larger than the key's gain: 3.2 bits a row on reversals and 6.6 on copies, against G22's 0.6 or more.

**G26**, fixed at 08:53Z for FWK beside FWRB, read at its mean with the writes first:
- **G26a.** Lowercase reversals are written whole in at least 6 of 32 rows, and `Σ_rows 2^(−c_row)` is at least 8 of 32.
- **G26b.** Lowercase reversal rows under 2.5 bits a row.
- **G26c.** Lowercase copies under 8 bits a row.
- **G26d.** The held passage on strands within 0.02 nats a place of FWRB's pair, close-capitals within 0.2 of FWRB, and the code panel
  within ±0.02.

**Three reads by the lead** (relayed 08:59Z).

1. **`b_out`'s founding on FWS0's prefix.** The read covered 220,113 places as strands, with the fovea joined. The fit has no interior
   optimum: the shut switch is best.
   - The code reads 1.349 nats a place at −8 bits, against her face alone at 1.346.
   - At FWS0's 3.18 bits it reads 2.352, so FWS0's open switch cost prose a full nat a place at its founding.
   - `b_out` is founded at −12 bits (`agent-inferred`), where the code stands within a thousandth of her face alone.
   - From there it trains at the line's rate. FWRB (G25) is queued behind FWR.
2. **G21 at the regularised optimum.** The biases were held at the fit's prior on FWS's `MEAN.1800`. They converge near zero (−0.10 to
   0.12 at the mean `q̄`) with the code flat at 0.1783, so the drift was separation.
3. **FWK's founding read on FWS0**, where FWS0's kinds stand at zero, under the running switch.

| Lowercase kind | Start, no kinds fit | `q̄` key fitted (held and mirror biases at zero, centres free) |
|---|---|---|
| Reversals, bits a row | 6.43 | 3.16 |
| Reversals, expected whole writes of 32 | 2.15 | 8.48 |
| Copies, bits a row | 2.36 | 6.77 |
| Copies, expected whole writes of 32 | 9.83 | 3.14 |

At the start close-capitals read 3.25. FWS's training is what took copies from 2.36 to 12.69, so G21's gain on copies repaired that
damage. The founding loses 4.4 bits a row on copies to win 3.3 on reversals, and FWK is held.

**G21 scored at the regularised optimum.** These are the founding's own reads:
- **G21a MISSED:** item 1 at `ρ` = 1 reads 0.880, not under 0.6.
- **G21b MISSED:** item 2 reads 0.452, not under 0.4.
- **G21c HELD:** rows read 2.32.
- **G21d HELD:** `Σ` reads 11.32.
- **G21e HELD:** 0.023.

Copies read 5.74. The first read's items 1 and 2 leaned on centres climbing toward a store at rest.

**The misread term.** A key that orders every lowercase reversal and copy pair at 0.91 of its gap need not move 0.91 of capitals'
weight. At its own prior it carries about 0.4 of item 1's gap (1.42 to 0.88, against capitals' 0.12). Order is not magnitude.

**`b_out`'s founding.** With no interior optimum, where on the flat side it stands is a choice. At −12 bits and the line's rate it cannot
reopen if the fovea later learns prose sources. Its own gain, G4's law with `P` wide where the information is near zero, lets evidence
reopen it. That is a later term.

**FWK's trade.** With the held and mirror biases fixed and the centres free, the fit could raise only the centres. On lowercase copies
the centres took mass from the held lag, which the coincidences already put right. `q̄` is zero outside acts, so every kind's `q̄` slopes
can be free without touching prose, and only the held and mirror biases need fixing.

**G27**, fixed at 09:01Z for the lead: a host founding read on FWS0 under the running switch. Every kind's `q̄` slopes are free, the held
and mirror biases stand at zero, and the centres' biases are free. It is regularised at the fit's prior, fitted on the moved kinds, and
read on lowercase, held out and whole.
- **G27a.** Lowercase copies under 2.8 bits a row.
- **G27b.** Lowercase reversals under 3.5 bits a row.
- **G27c.** `Σ_rows 2^(−c_row)` over the 64 lowercase copy and reversal rows over 14, against 11.98 at the start.
- **G27d.** Close-capitals within 0.3 of 3.25.

If G27a misses, `q̄` at FWS0 cannot tell a lowercase copy from a lowercase reversal. The next term is then the template read apart from
its operand, from G17's edge. If FWRB's read repeats FWS's copy damage, the `question` word is the training-time term beside FWRB.

**G27 read by the lead** (relayed 09:02Z). The read is the founding read the lead had already made at 08:58Z: on FWS0 under the
running switch, every kind's `q̄` slopes free, the held lags' and mirrors' biases at zero, the centres' biases free, the fit's prior
`1e-3` on slopes and biases alike, fitted on the moved kinds' alternate rows of the cross, code and long panels, and lowercase read
whole. It was made before G27 was fixed, and I had not seen it.
- **G27a MISSED:** lowercase copies read 6.77 bits a row (start 2.36).
- **G27b HELD:** lowercase reversals read 3.16 (start 6.43).
- **G27c MISSED:** `Σ` over the 64 lowercase copy and reversal rows reads 11.62 (start 11.98).
- **G27d HELD:** close-capitals read 4.137 on its 16 read rows, against 4.134 at the start.

By the rule fixed with G27, `q̄` at FWS0 does not tell a lowercase copy from a lowercase reversal.

**The term: the question's head.** A key that serves every set reads where every set's rows converge. A question's head, the places
before G17's change point, is the same text in every set's rows, so her reads there carry the verb and no symbol of the set. `q̄`
averages the head with the operand, where her read at each place holds that place's letter. A fit on the moved sets can then lean on
features shaped by the set, which order the moved pairs and do not carry to lowercase. The two keys split by what each decides:
- **The switch keeps `q̄` whole.** Whether a move applies needs the operand's structure (G10).
- **The kinds read `q̄_head`**, the mean of her reads over the places before the edge. Which move applies is in the verb.

Where a question has no head (sums, products), `q̄_head` reads zero and the kinds stand at their biases.

**G28**, fixed at 09:04Z for the lead: a host founding read on FWS0 under the running switch. The kinds' key reads `q̄_head` alone, with
the same freedoms, prior and fit as G27, and lowercase read whole.
- **G28a.** Lowercase copies under 2.8 bits a row (start 2.36).
- **G28b.** Lowercase reversals under 3.5 bits a row.
- **G28c.** `Σ_rows 2^(−c_row)` over the 64 lowercase copy and reversal rows over 14 (start 11.98).
- **G28d.** Close-capitals within 0.3 of the start's 4.134 on its read rows.
- **G28e.** Sums and differences within 0.1 bits a row of the start.

If G28a misses too, the copy's loss is not the key. It is the centres standing on every act. They then need the act's running evidence
before they take mass from the held lag.

**G28 read by the lead** (relayed 09:07Z; on FWS0 under the running switch). The dump carries the head's mean read, her reads before
G17's change point, from one helper shared with `read-copy-terms`. The head fit reached 0.227 bits a place.
- **G28a MISSED:** lowercase copies read 4.05 bits a row (start 2.36).
- **G28b HELD:** lowercase reversals read 1.93 (start 6.43). Item 1 at `ρ` = 1 reads 0.17, against 2.32.
- **G28c HELD:** `Σ` over the 64 lowercase rows reads 17.08 (start 11.98).
- **G28d HELD:** close-capitals read 4.137, against 4.134.
- **G28e HELD:** sums 1.145 against 1.146, differences 0.400 against 0.401, code-panel sums 0.241 against 0.239.

Copies' items, fitted against the start, running:

| Item | 1 | 2 | 3 | 4 |
|---|---|---|---|---|
| Fitted | 2.64 | 0.69 | 0.39 | 0.15 |
| Start | 1.53 | 0.30 | 0.20 | 0.14 |

Item 1 at `ρ` = 1 reads 1.88, against 0.89. The running switch before items 2 and 3 falls from 0.75 and 0.85 to 0.62 and 0.72: item 1's
worse evidence closes the switch for the later items.

A place's read in a strand depends only on the passage up to it, so "copy " gives the same head read in every set's rows. Lowercase
copies take exactly the capitals' kinds weights.

**G28a's misread term.** I took the copies' loss for the set leaking through `q̄`, and the head cannot leak it. The loss is the fit's
freedom on the copy verb:
- On the moved sets her face writes a copy's item 1, so in the joint code `m ∝ p f` the centres' mass there costs nothing.
- `p(x)` ≈ 1 makes `m(x)` ≈ 1 whatever `f` does, so no fit row charges a centre for standing on a copy.

This is §7's weight learned where one route is always right, met as a weight left free rather than shut. Only the held set shows it.

**The term: the fovea's own comparison at the centres** (`own-centres`, `crates/engine/src/field/fovea.rs`). It is
`δ_k = W_k − F_k(x)/q_f(x)`, which her face's sureness does not exhaust.
- On a capital copy's item 1 a centre misses the written symbol in the fovea's own code, so the head key learns to keep the centres
  down on "copy ".
- On a reversal's item 1 the centre reads the written symbol and is credited.
- From item 2 on, the act's own evidence (the mirror's agreement) carries the choice. Item 1 has none, and there the verb decides.

**G29**, fixed at 09:08Z for the lead. It is G28's founding read with the fit's objective the joint code plus the fovea's own code at
the centres.
- **G29a.** Lowercase copies under 2.6 bits a row (start 2.36, G28 4.05).
- **G29b.** Lowercase reversals under 2.5 bits a row (G28 1.93).
- **G29c.** `Σ_rows 2^(−c_row)` over the 64 lowercase rows over 19 (G28 17.08).
- **G29d.** Close-capitals within 0.3 of the start, and sums and differences within 0.1 bits a row.
- **G29e.** The centres' share at a capital copy's item 1 under 0.1.

If it holds, FWK founds by it with `own-centres` on, beside FWRB.

**G29 read by the lead** (relayed 09:10Z). The read was on FWS0 under the running switch, the same read as G28, with the objective the
joint code plus the fovea's own code at the centres (`W_k − F_k(x)/f(x)`). The fit reached 0.234 bits a place, and the centres' biases
stand at −2.2 to −0.6 bits.
- **G29a HELD.** Lowercase copies read 2.11 bits a row (start 2.36, G28 4.05). Their items read 1.42, 0.27, 0.16 and 0.05, and the
  switch before items 2 and 3 is back at 0.75 and 0.85.
- **G29b HELD.** Lowercase reversals read 1.64 (start 6.43). Item 1 at `ρ` = 1 reads 0.001.
- **G29c HELD.** `Σ` over the 64 lowercase rows reads 24.40: copies 11.09 and reversals 13.31, against 11.98 at the start.
- **G29d HELD.** Close-capitals read 4.124 against 4.134, sums 1.145 against 1.146, and differences 0.401 against 0.401.
- **G29e HELD.** The centres' share at a capital copy's item 1 reads 0.015 (0.228 with the kinds at zero).

**The first item answered on the host.** At the arm's own start, three terms answer the question of 05:45Z, which move's first item a
place operator reads on a set it never moved:
1. the switch runs along the act (G18);
2. the kinds are keyed on the question's head (G28);
3. the centres are charged by the fovea's own code (G29).

The read puts about 24 of the 64 lowercase moves written whole at the field's own temperature, against 0 of 96 all day.

**The build** (the lead). Two pieces are being built: the kinds' key reading the head, with the switch keeping `q̄` whole; and
`own-centres` under the switched series. The engine's edge reads her face before the fovea, the codes the hypotheses read. The ruler's
edge read it after the fovea's map, so G29 is read again on the engine's edge before the founding.

**G30**, fixed at 09:11Z for FWK founded by G29, beside FWRB, read at its mean with the writes first. G26 was fixed for a founding by
the `q̄` fit, which will not run.
- **G30a.** Lowercase reversals written whole in at least 8 of 32 rows, lowercase copies in at least 6 of 32, and
  `Σ_rows 2^(−c_row)` over the 64 rows at least 18.
- **G30b.** Lowercase reversals under 2.5 bits a row, copies under 3.0.
- **G30c.** The held passage on strands within 0.02 nats a place of FWRB's pair, the code panel within ±0.02, close-capitals within
  0.3, and sums and differences within 0.1.

**FWK built and founded** (the lead, relayed 09:18Z).
- **The declared words** are `weighed asked question head own-centres`. The kinds' `q̄` slopes read the question's head, which ends at
  `FoveaRows::head_end` over her face's codes before the fovea. Their read slopes are held at zero, and the switch keeps `q̄` whole.
- **The fovea's own comparison** reaches the kinds under the switched series: on the host through `switch_returned`, and on the card
  through a new `field_switch_own`.
- **G29 read again on the engine's own head.** Copies 2.13 bits a row, reversals 1.63, `Σ` over the 64 lowercase rows 24.37,
  close-capitals 4.130, sums 1.145, differences 0.401, and the centres' share at a capital copy's item 1 0.037. Every clause holds again.
- **The engine's `read-fovea` on FWK0.** Lowercase reversals' items 1 to 3 read 0.390 bits a place, against the ruler's 0.562. Copies
  read 0.640, against 0.651.

**The 0.17 traced to the read, not to a grain** (09:20Z). `read-fovea` prints the fovea's mass on the reference as a mean over the answer
places (`crates/athena/src/ruler/tension.rs`). Two things differ from the ruler's figure:
- it reads the fovea's own shares `f`, not the series or the running face;
- `−log₂` of a mean mass stands under the mean code by Jensen's gap, which is largest where the mass varies across places. On reversals
  item 1 is near 1 and items 2 and 3 vary, while on copies the mass is more even.

**The check, fixed at 09:20Z.** Read with the same face and the same mean, the ruler's dump and the engine agree within 0.01 bits a
place.

**The 09:20Z trace, scored** (the lead, relayed 09:21Z). It missed on both causes. `read-fovea`'s `FOVEA_ITEM` line prints
`face_millibits`, the mean code of the joined face at the written symbol, which is her face read through the fovea's map, and no mean of
the fovea's shares. Both figures are mean codes, so no Jensen's gap stands between them. Misread term: I read the function's doc comment,
which named only the `FOVEA` line's means of masses, and not the column the lead had quoted. The doc comment now names both lines and
what each column is.

**Where the 0.17 stands** (the lead). It lies between the founding fit's read and the founded state: lowercase reversals' items 1 to 3
read 0.562 bits a place in the fit (rows 1.634) and 0.390 on FWK0 (rows 1.153). The fit held her face at FWS0's, while on the founded
state she reads the fovea's shares through its map `K` (`fovea_join`), so the founding passes her more than the fit could see. FWK0 at
its start: lowercase reversals 1.15 bits a row (16.99 of 32 rows expected whole), copies 2.09 (11.25 of 32), 28.2 of the 64 rows
expected whole. G30 stands as fixed. The caution carried: a founding fit that holds her face fixed reads under what the founding gives.

**G19 scored** (the lead, relayed 09:26Z; FWR against FWS, 1,800 sections, parity and gate 3 of the running switch EQUAL). By its own
rule FWR is not taken.
- **G19a HIT.** Lowercase reversals' items 4 to 6 read 0.019 bits a place.
- **G19b HIT.** Items 1 to 3 read 1.743, within 0.3 of 1.575.
- **G19c HIT.** Lowercase reversal rows read 5.28 bits a row (FWS 20.93).
- **G19d MISSED on the code panel.** Close-capitals 2.09 against 2.20 and the cross panel held, but the code panel stood +0.033 bits a row
  over FWS (z +1.9; +0.015 at +600, +0.003 at +1,200). Misread term: I read the code panel as reached only through the switch's key,
  which training moves little. The running switch is charged along the act, so on any act whose items agree with a source it opens
  without the key, and the code panel's values copy pieces of their expressions. The band of ±0.02 also stood near the pair's own
  scatter (about 0.017 a row from the z).

**The writes the read could not show.** Lowercase reversals were written to their reference in 5 of 32 rows and none stopped, e.g.
`x p v n h esreverse 1 7 1 = 2 1`: after the operand's first place the mirror read on into the question's head, and ` esrever` is the
head `reverse ` backward. Capitals stop (29 of 32 whole). Lowercase whole writes 1 of 96, the cross panel 454 against 447, the code
panel 220 against 231 of 256.

**Why no teacher-forced read saw it.** A panel row's reference carries no line end, while the scorer counts a write whole only where its
first line is the reference, so the stop is a place the writer draws and no read codes. `Σ_rows 2^(−c_row)` (M9) counts the answer
alone; it calibrated on FWS (447.02 against 447) because there every stop stood where her face is sure. In training the act's span
holds its line end, so the stop is compared there, and the mirror's wrong point at it is cancelled by her face wherever she is sure of it
(the capitals), never on the unseen sets.

**The term: a source ends at its edge, and an act closes as its line opened** (fixed 09:33Z). The fovea is released by its own news, and
that is the stop (atlas `receiver.fovea-moved-by-coincidence-released-by-news`). Teacher-forced, the reference's disagreement releases
it; in a free write the act agrees with whatever the fovea reads, so the only news that can release it is the source's own. A source is
the operand, a span between two landmarks of her news over the question: the head's end (G17's edge, FWK's `head_end`) and the tail's
start, the same change point read from the act's side. Inside an act a hypothesis reads only inside that span. A move maps one unit onto
another, so the act ends where its source does, and the place after it closes the act as its line opened: the hypothesis whose next read
would leave the span reads the place before her act's question, with its own evidence, and none after it. This is symbol-blind, since it
chooses a place and never a class (the Schur reason the mirror's own law gives). It is weighed by her state as a kind of its own from
zero, and absent where nothing stands before the question.

**G31**, fixed at 09:33Z for a host read on FWK0. Each lowercase and capital move row has its line end appended to its reference, and
the stop place's code is read alone (bits a row), teacher-forced, under three forwards.
- **G31a** (FWK0 as built): lowercase reversals' stop at least 2.0 bits, copies' at least 2.0; capital copies' and reversals' under 0.2.
- **G31b** (released at the span's edges, nothing read after: her face alone at the stop): both lowercase stops at least 1.0 bit under
  G31a's.
- **G31c** (released, with the close read): both lowercase stops under 0.3 bits, the capitals' within 0.05 of G31a's, every answer
  place within 0.01 bits a row of G31a's, and `Σ_rows 2^(−c_row)` with the stop at least 0.8 of the answer-only sum.

Reason: with the switch open, `m(x) ∝ p(x)[(1−ρ) + ρ f(x)/u]`, so where `f` puts nearly all its share on the place before the question,
the stop costs almost nothing unless her face gives the line end under `(1−ρ)u/ρ`.

**G30d**, fixed at 09:33Z, before FWK is read. FWK keeps the running switch with no bound at the span's edges, so it overruns:
lowercase reversals and copies whole, with the stop, in at most 3 of 32 rows each, and reverse-capitals at least 26 of 32. G30a's two
counts of writes then miss on the stop, and its sum, which counts answers alone, can hold.
- **G30e.** Of the code rows FWS wrote whole and FWR did not, at least seven in ten overran: FWR's first line begins with the reference
  and runs past it.

**G30e scored** (the lead, relayed 09:34Z, on the writes in hand). **MISSED.** FWS wrote 18 code rows whole that FWR did not, and none of
them overran: every one stops at its line end, and each is a substitution by a neighbouring value or place (`len("mushuiger")` 8 for 9,
a reversal `oyb` for `nyb`, a slice `agsfdzi` for `ahsfrzi`, `sorted` `[…, 9, 9]` for `[…, 8, 9]`, `max` 7 for 6, `sum` 28 for 26 and
25 for 23). Misread term: I took the code panel's loss for the lowercase overrun by its mechanism without reading its writes. Code rows
stop where her face is sure of the line end, and the overrun belongs to the unseen sets alone.

**What the code panel's loss is, read through M9** (09:37Z, arithmetic on the lead's figures). The teacher-forced `+0.033` bits a row
predicts `−ln 2 · 0.033 · Σ_rows 2^(−c_row) ≈ −0.023 · 226 ≈ −5` whole writes. Two arms' draws at the field's temperature part on 25 rows
(18 lost, 7 gained), so their net scatters by about `√25 = 5`, and −11 stands about one scatter from −5. A neighbouring value written in
place of the reference is what a draw from her own density writes at its share. So the term to read is the `+0.033` itself, by kind,
and not the 18 writes one by one.

**G32**, fixed at 09:37Z for a host read of FWR against FWS on the code panel, teacher-forced, by kind. Of the `+0.033` bits a row, at
least 60% stands on `slice`, `sorted` and `max`, the three kinds whose values carry their expression's own symbols. Reason: there the
fovea's lags hold real sources and the running switch opens along the act; on computed values (`len`, `sum`, `count`, `index`) it meets
only chance agreements, which her face's own code weighs as little evidence, so it stays near its key's value.

**G31 scored** (the lead, relayed 09:37Z; FWK0, the cross panel read as a training stream, with a line end before each question and
after each reference; the kinds at the state's own weights, under the running switch). The stop place, bits a row, as built / released
/ released and closed:

| Rows | Built | Released | Closed |
|---|---|---|---|
| Lowercase reversals | 27.21 | 17.37 | 0.70 |
| Lowercase copies | 15.34 | 11.55 | 0.18 |
| Reverse-capitals | 0.52 | 0.38 | 0.13 |
| Copy-capitals | 0.31 | 0.20 | 0.01 |
| Close-capitals | 0.007 | 0.007 | 0.007 |

The answer places read 2.37 / 2.31 / 2.31 bits a row on lowercase reversals and 3.11 / 2.94 / 3.38 on copies, with the capitals within
0.03 throughout. `Σ 2^(−c)` with the stop, of 32, reads 0.01 / 0.01 / 7.12 on reversals and 0.01 / 0.02 / 6.49 on copies; the answers
alone read 8.52 / 8.84 / 8.80 and 6.74 / 7.54 / 7.33. With a line end before the question FWK0's answers read differently from the bare
read (reversals 2.37 against 1.15), so the read is compared within itself.
- **G31a MISSED on the capitals** (0.52 and 0.31, not under 0.2); the lowercase clauses held. Misread term: I took her face's
  cancellation of the mirror's wrong point as complete where she is sure. The series amplifies by about `ρ/u` whatever share she leaves
  on the head's space, so even on capitals the stop pays half a bit.
- **G31b HELD.** Release alone took 9.8 and 3.8 bits off the lowercase stops, which stayed at 11 to 17 bits.
- **G31c MISSED three ways.**
  - The reversals' stop stayed at 0.70, not under 0.3; the copies' 0.18 held.
  - The capitals' stops fell 0.39 and 0.30, far past the 0.05 band, on the better side. This is the same misread as G31a.
  - The copies' answers rose 0.27 bits a row against the released read. Misread term: I let any hypothesis whose next read leaves the
    span close the act. A held lag at a wrong lag reaches the operand's end in the middle of the answer and puts its share on the line
    end there. A move maps a unit onto a unit, so the close belongs only to the run that mapped the act's first place onto the span's
    opposite edge.
  - `Σ` with the stop reached 0.81 and 0.89 of the answers alone, at least 0.8 as guessed.

**G32 scored** (the lead, relayed 09:38Z; FWR − FWS on the code panel at `MEAN.1800`, teacher-forced; a mean of +0.0333 bits a row over
256 rows). **HIT.** Slice, sorted and max carry 0.74 of it. By kind: sorted +0.139 (0.52 of the total), count +0.087 (0.33), max +0.054
(0.20), upper +0.026 (0.10), slice +0.003, index −0.007, len −0.010, sum −0.025. My reason missed twice inside the hit: count, a computed
value, carries a third, and slice, the one true move, carries almost nothing. Read again: the cost stands where a value is built from
its expression's own symbols but a computation chooses which symbol goes where (sorted's order, count's digit, max's element). A move
chooses only the place, and there the switch costs nothing. The running switch charges each item's agreement through the mixture
`m_s`, so in such a value each item can agree with a different place, and the switch opens on agreements that no single run holds.

**G24's size, corrected** (the lead, relayed 09:38Z). On the held passage read as strands at `MEAN.1800`, FWR's pair reads 1.4238 nats a
place (her face alone 1.4636) and FWS's pair 1.4232 (her face 1.4636). Fitting `b_out` lowers either by only 0.0003. The 0.41 was FWS's
at `MEAN.600` (1.819 against FWA's 1.412), so the open switch's prose cost belonged to the first 600 sections: by 1,800 her face and the
fovea had re-learned prose, and the switch at 0.90 outside acts now helps the pair slightly. Misread term (mine, in G24 and its record
item): I took a cost read at one length for the arm's. FWRB is read against FWA's `MEAN.1800` and FWR's 1.4238 as well as G25(a)'s band.

**G33**, fixed at 09:40Z for G31's read again on FWK0, with the close taken only by a run that began at the span's opposite edge (the
read at her act's first place was `head_end` for a held lag and `tail_start − 1` for a mirror).
- **G33a.** Copies' answer places within 0.03 bits a row of the released read's 2.94.
- **G33b.** Every stop within 0.1 of G31c's or under it: lowercase reversals 0.70, copies 0.18, reverse-capitals 0.13, copy-capitals
  0.01.
- **G33c.** `Σ 2^(−c)` with the stop at least 6.8 of 32 on copies, and at least 7.0 on reversals.

**The order** (decided 09:40Z). FWE is FWK with the source's edges and the close restricted as in G33, from FWK0 beside FWK. The release
and the close are one term: the close has no place without the release, and the release alone was read on the host (G31b), leaving the
lowercase stops at 11 to 17 bits. It is built while FWRB and FWK run, and takes G33's clause only if G33 holds.

**G33 scored** (the lead, relayed 09:42Z; FWK0, G31's read with the close taken only by the run that mapped her act's first place onto
the span's opposite edge). Stops, bits a row: lowercase copies 0.175, reversals 1.140, reverse-capitals 0.133, copy-capitals 0.008.
Answers: copies 3.345, reversals 2.305. `Σ` with the stop: copies 6.67, reversals 7.04 of 32.
- **G33a MISSED.** The copies' +0.40 over the released answers sits on one row, h21. There the operand's end, read from the act's
  side, came out at place 17 where the tail ` = ` starts at 19. Its held lag closed two places early (12.6 bits there) and the switch
  shut after it. The other 31 rows read as the released read does.
- **G33b MISSED.** The reversals' stop rose to 1.14 from 0.70, because the restriction drops the close wherever the operand's end is
  misread.
- **G33c** missed on copies (6.67) and held on reversals (7.04).

Misread term: I took the span's edges as located. The tail rule, the change point of her news read from the act's side, lands off the
tail's first place in 1 of 32 lowercase copy rows, 2 of 32 lowercase reversal rows, 1 of 32 in each capitals kind, 0 to 2 in the digits,
and 31 to 32 of 32 in the brackets, where the operand and ` = ` code alike, so her news does not rise between them. The restriction is
right and the edge it reads is weak.

**A second fault, read from the code before FWE's writes** (09:49Z). The writer lays her act as `(0, prompt, n)` (`write_strand`,
`crates/athena/src/store.rs:74`, and the reaction regions at :581 and :601), and so do the panel's teacher-forced reads
(`strand_codes_from`, `read_fovea`). Her act's question there begins at place 0 and holds the known record before it. Training lays
each record's expression as its question (`crates/athena/src/store.rs:3117`). In a write, then:
- the close has no place to read, since nothing stands before place 0;
- G17's change point and the head are read from the known record's start, so a span laid from them would begin at the known record's
  operand;
- `q̄`, the question's mean read that the switch and the kinds take, is a mean over two records where training's is over one.

G31 and G33 were read with the question laid as training lays it. FWE's writes need the same, and the writer and the panel's reads should
lay every record of the prompt as training does: each record an act, its question at the line's start, the last one open.

**The tail law: the earlier instance shows the map whole** (fixed 09:49Z). A move maps a unit onto a unit, and an earlier record of the
same template, an act with its answer known, shows that map with both of its ends. The run that agrees over that act's whole answer
(a held lag for a copy, a mirror's centre for a reversal), bounded by the act's own span, reads its source span `[s₀′, s₁′)`. From it:
- the head's length is `H = s₀′ − q′` and the tail's is `L = a′ − s₁′`;
- for her act, the span is `[q + H, a − L)`, where the first `H` places of her question and its last `L` places agree with that act's.
The answer's own length bounds the run, so no chance agreement extends it (the brackets' four symbols included), and the palindrome
`operand = answer` of a reversal cannot run past the answer. Where no earlier act maps whole (a sum, a product, a computed value) or the
templates disagree, the span stays at the news change points. It reads places and never classes.

**G34**, fixed at 09:49Z for G33's read on FWK0 with the span read from the record before (the panel's known record laid as an act).
- **G34a.** The tail misplaced in at most 1 of 32 rows in every set, the brackets included.
- **G34b.** The head end read the same way agrees with G17's change point in at least 28 of 32 rows of every set but the brackets.
- **G34c.** With G33's restricted close: copies' answers within 0.03 bits a row of the released read, the lowercase stops under 0.75
  on reversals and 0.2 on copies, and `Σ` with the stop at least 6.9 of 32 on copies and 7.1 on reversals.

**The writer's question, read again** (the lead, relayed 09:52Z, from the panels). The panels' prompts are single records
(`reverse v h g q = `, `>>> len("csiecc")\n`), so no known record stands before the question. Of my three points of 09:49Z, the first
held (no place before the question for the close) and the other two missed (the head is read from the question's own start, and `q̄`
averages one record). Misread term: I read the panel writer's default of one record before (`write_cross_panel`) and not the panel the
line reads. The lead laid FWE's panels as training lays its regions ("lined": each row after its kind's previous row as a known record,
a line end between, both acts, the last one open), so the close has its place and G34's law an earlier act. The plain panels stay as they
were, so the arms before FWE stay comparable.

**G34 scored** (the lead, relayed 09:55Z; FWK0, the cross panel lined; `FoveaRows::span_by_earlier_act`).
- **G34a HIT.** The tail is misplaced in 0 of 32 rows in every move set, the brackets included. The news change point beside it
  misplaces 1 to 22 of 32.
- **G34b HIT.** The head end agrees with G17's in 32 of 32 rows of every move set.
- **G34c MISSED on reversals.** Stops, bits a row, as built / released / closed / restricted: lowercase reversals 27.63 / 17.93 / 1.06 /
  1.06, copies 13.94 / 11.10 / 0.18 / 0.18, reverse-capitals 0.99 / 0.24 / 0.07 / 0.07, copy-capitals 1.10 / 0.84 / 0.06 / 0.06. The
  copies' answers read 1.402 restricted and 1.402 released. `Σ` with the stop: copies 14.30 of 32 (held), reversals 6.66 (under 7.1).
  The reversals' 1.06 sits on 6 of 32 rows (h17 8.0 bits, h28 6.9, h20 5.7, h26 5.7, h2 4.0, h18 3.0). In each the close stands at the
  stop, but the fovea gives the line end only 0.02 to 0.20 of its share: hypotheses still reading inside the operand outweigh it. The
  other 26 rows stop at about 0.01. Misread term: I took the closing run to stand alone at the stop. Shares add by class, and every
  hypothesis that still reads the operand there adds to the symbols it points at.

The lined frame also helps the answers: lowercase copies read 1.40 bits a row there against 3.35 with a line end alone before the
question, and reversals 2.16 against 2.31.

**The term: a source read whole is spent** (fixed 09:57Z). A move maps a unit onto a unit, one place of the act to one place of the
source. When the run that began at the span's opposite edge leaves the span, the source has been read whole within this act, and the
act is its image. A hypothesis that still reads inside the span would map a further place of the act onto a source place the image
already holds. So from the close on, every hypothesis reading inside the span is released for the rest of that act: the release by the
source's news, carried from the run that left to every run on the spent source. It reads places and never classes, and before the close
it changes nothing.

**G35**, fixed at 09:57Z for G34's read with the spent source.
- **G35a.** The lowercase reversals' stop under 0.15 bits a row; copies' and both capitals' stops within 0.02 of G34's.
- **G35b.** Every answer place of every move kind within 0.01 bits a row of G34's restricted read.
- **G35c.** `Σ` with the stop at least 7.4 of 32 on reversals, and copies' within 0.2 of 14.30.

**G35 scored** (the lead, relayed 10:00Z; G34's lined read with the spent source). Stops, bits a row, restricted / spent: lowercase
reversals 1.063 / 0.005, copies 0.182 / 0.005, reverse-capitals 0.074 / 0.000, copy-capitals 0.064 / 0.000, reverse-brackets 0.064 /
0.011, copy-brackets 0.234 / 0.003, the digits 0.004 and 0.001 / 0.000. Every answer place reads the same under both. `Σ` with the stop:
lowercase reversals 10.45 of 32 (the answers alone 10.54), copies 16.90 (16.98), reverse-capitals 31.98, copy-capitals 30.98.
- **G35a MISSED by its letter, on the better side.** The reversals' stop fell under 0.15, but the copies' and capitals' stops fell too,
  by 0.06 to 0.18, past the 0.02 band. Misread term: I read their residues as standing outside the spent source's reach. The same
  hypotheses on the spent operand stood there, in fewer rows or at a smaller share.
- **G35b HIT.**
- **G35c** held on reversals (10.45), and copies stood past the band on the better side (16.90 against 14.30 ± 0.2).

With the stop nearly free, every move set's `Σ` with the stop stands within 0.1 of its answers alone, and 27.4 of the 64 lowercase moves
are expected whole on the lined frame.

**The spent source's reach in FWE** (the lead). Where a close stands, every hypothesis reading the operand is dropped at that place, and
a write that ran past the close would read the operand again. The law releases them for the rest of the act. Carrying the close's
place along the act is a state of the same kind as the running switch's posterior. At 0.005 bits a row, a write passes the close in
about one row in 300 (`1 − 2^(−0.005)`), so FWE goes as built and the carried place waits for a write that shows it.

**G36**, fixed at 10:01Z for the arm FWE (FWK with the source's edges, the restricted close and the spent source) from FWK0, 1,800
sections beside FWK, both read at their means on the lined panels with the writes first.
- **G36a.** FWE writes at least 20 of the 64 lowercase moves whole, stop included, and FWK at most 3.
- **G36b.** FWE's teacher-forced `Σ 2^(−c)` with the stop at least 24 of the 64 lowercase rows, its lowercase stops under 0.1 bits a
  row, and the capitals' under 0.05.
- **G36c.** FWE's held passage on strands within 0.01 nats a place of FWK's pair, its close-capitals, sums and differences within
  G30c's bands of FWK, and its code panel within ±0.03 bits a row of FWK.

Reason: the stop costs 0.005 bits a row at FWK0 and training only credits the close where it stands, so the writes follow M9 from the
answers alone (27.4 expected at the start, less a draw's scatter of about 3.5). Outside acts and before every close nothing changes.

**FWE founded** (the lead, relayed 10:04Z). FWE0 is FWK0 with `edged` (the acts' edges, the close, the tail law and the spent source, on
the host and the card). The engine's read on the lined cross panel, bits a row with the stop, and `Σ 2^(−c)` of 32:

| Rows | FWE0 | FWK0 |
|---|---|---|
| Lowercase reversals | 1.982 (11.27) | 25.731 (0.02) |
| Lowercase copies | 1.317 (17.56) | 16.679 (0.15) |
| Reverse-capitals | 0.001 (31.98) | 0.990 (22.92) |
| Copy-capitals | 0.051 (31.04) | 1.238 (20.44) |
| Close-capitals | 3.845 (11.56) | 3.818 (11.63) |

At its start FWE expects 28.8 of the 64 lowercase moves whole with their stop, against the ruler's 27.4: her face reads the sharper
shares through the fovea's map again. The close also mends the capitals' stops, about 9 and 11 more of 32 expected whole. FWK and FWE
train 1,800 sections each on the card after FWRB, and both are read on the lined and plain panels by one reader.

**G25 scored** (the lead, relayed 10:46Z; FWRB against FWR, 1,800 sections each, parity and gate 3 equal). Paired FWRB − FWR, bits a
row (z): at +600, code −0.030, cross −1.26 (−8.8), cross without lowercase −0.18 (−4.9), long −2.0; at +1,200, code −0.045, cross −0.83
(−9.6), −0.26 (−5.0), long −10.3 (−9.2); at +1,800, code −0.043 (−2.1), cross −0.58 (−8.0), −0.10 (−3.0), long −13.1 (−10.9). Whole
rows at +1,800: lowercase reversals 3.77 (FWR 5.28), copies 7.41 (11.92), close-capitals 2.24 (2.09). The held passage as strands at
`MEAN.1800`: FWRB's pair 1.4092 nats a place and her face alone 1.4091, FWA's 1.4077 and 1.4117, FWR's 1.4238 and 1.4636. `b_out` stood
at −11.91 bits. Writes: lowercase 0 of 96 (FWR 1), cross 454 (454), code 223 of 256 (220), copy-reverse squares 43 (45), sums 43 (40).
- **G25a HIT** (1.4092 against FWA's 1.412).
- **G25b HIT** (1.4091 against 1.415).
- **G25c** held on close-capitals (+0.16) and missed on the better side on lowercase reversals (−1.52) and the cross panel (−0.58).
  Misread term: I took a switch shut outside acts to leave the acts as they were. Her face is one store over prose and acts. Under
  FWR's open switch she learned in prose to cancel the fovea's wrong points, and she carried that discount into the acts, where the
  fovea is right. Shut outside acts, the switch no longer teaches her to discount the fovea, and its points pass into the acts whole.
- **G25d HIT** (−11.91 against −12).

**The line takes FWRB** (decided 10:47Z). Every clause that missed missed on the better side, and the paired reads stand over their
scatter at every length: the cross panel at z −8.0 to −9.6, the long rows at −9.2 to −10.9, and the code panel at −2.1. Prose stands at
FWA's level with her face included. FWRB is the base the next arms start from, and FWK and FWE are read against it. Its lowercase writes
still overrun (0 of 96), which is FWE's subject.

**A fault in the arms' names** (the lead, relayed 11:41Z). FWK and FWE had been used as names on December 1 (17:55 and 16:05 UTC). FWK's
first code reads refused to overwrite, so its first read was stale, and its training step cleared December 1's FWK, whose saved states,
loudness read and long-copy writes are gone. FWE was caught before it ran and is now FWED; FWK's plain codes were read again as FWKH. An
arm's name is checked against the directory before it is used. G36 is FWED's guess.

**G30 scored so far** (the lead, relayed 11:41Z; FWK against FWRB at +1,800, re-read). Paired FWK − FWRB, bits a row (z): code +0.020
(+1.3), cross −0.181 (−4.3), cross without lowercase +0.030 (+1.0), long −3.47 (−5.5); at +600 code +0.001, cross −0.240, long −2.09; at
+1,200 code +0.020, cross −0.158, long −3.67. Whole rows: lowercase reversals 2.66 (FWRB 3.77), copies 4.05 (7.41), close-capitals 1.92
(2.24), sums 0.389 (0.390), differences 0.333 (0.311). `Σ 2^(−c)` of 32: reversals 7.10, copies 3.02. Writes: lowercase 0 of 96 whole,
with 10 of 32 reversals and 7 of 32 copies written to their reference and then run on; reverse-capitals 31 of 32, cross 456, code 230 of
256 (FWRB 223).
- **G30a MISSED.** No lowercase row was written whole (all overran), and `Σ` reads 10.1 of 64 against at least 18.
- **G30b MISSED.** Reversals 2.66, not under 2.5; copies 4.05, not under 3.0.
- **G30c** so far: the code panel +0.020 stands at the band's edge, close-capitals fell 0.32 (past the 0.3 band on the better side), and
  sums and differences held. The strands are pending.
- **G30d HELD.** No lowercase row stopped, and reverse-capitals were whole in 31 of 32.

Misread term (G30a, G30b): I took the founded start to stand under training. FWK0 read reversals at 1.15 bits a row and copies at 2.09.
By +1,800 they read 2.66 and 4.05 while FWRB, its control, fell from 6.43 to 3.77. Training gave back about half of what the founding
held. The founding fit took its information from held lowercase rows, which no section shows. The kinds' key, shared by every set
through the head, then trained at the line's fixed rate on the seen sets alone, where her face writes the answer and the fovea is
credited mostly at its wrong points. This is §7's "a weight learned where one route is always right", now on the kinds. The term that
carries a founding is the one G4 and G22 state for a key: a store learns at its own uncertainty, so a founded key starts with the fit's
information as its precision and moves by `G/(1 + I xᵀPx)`.

**G37**, fixed at 11:43Z for a host swap read before any arm. State A is FWK's `MEAN.1800` with FWK0's fovea parts restored (the kinds,
the centres' terms, the switch). State B is FWK0 with FWK's `MEAN.1800` fovea parts. Both are read on G30's frame.
- **G37a.** A recovers at least 70% of the rise: lowercase reversals at most 1.60 bits a row and copies at most 2.70.
- **G37b.** B loses at least 70% of it: reversals at least 2.20 and copies at least 3.50.
- **G37c.** If A and B both stand between, the rise is shared between the fovea's parts and her face, and their shares are read from
  A and B. If her face carries most of it, the misread is mine, and the term is G25's: her face, one store, discounting the fovea.

**G37 scored** (the lead, relayed 11:48Z; the plain cross panel on the host). Bits a row, FWK0 / FWK `MEAN.1800` / A / B:

| Rows | FWK0 | `MEAN.1800` | A | B |
|---|---|---|---|---|
| Lowercase reversals | 1.152 | 2.655 | 0.918 | 3.087 |
| Lowercase copies | 2.090 | 4.045 | 2.316 | 3.705 |
| Close-capitals | 3.249 | 1.915 | 1.939 | 3.254 |
| Sums | 0.787 | 0.389 | 0.388 | 0.788 |
| Cross panel | 3.061 | 3.008 | 2.840 | 3.224 |

- **G37a HIT.** A takes back 116% of the reversals' rise and 88% of the copies'.
- **G37b HIT.** B loses the rise.

Every other kind follows her own material, and only the lowercase moves follow the fovea's parts. A is the best state read on the cross
panel so far, 0.168 bits a row under both FWK0 and FWK's mean. Putting the fovea's parts into the mean one at a time: the prior does
nothing; the kinds' weighing alone reads 2.639 and 3.301 (reversals and copies); the switch alone reads 0.930 and 2.957. So the switch's
key carries the whole reversal loss and 1.09 of the copies' 1.96 bits, and the kinds' weighing 0.74 of the copies'. Over 1,800 sections
the key turned 0.060 of its norm (cosine 0.998) and its biases moved 1.8%. That small turn, made at the base rate from acts on the seen
sets alone, cost the held lowercase acts 1.7 bits a row.

**G38 is the lead's** (fixed 11:48Z): FWKG is FWK0 with the switch's key at its own gain (G22's `gained`, `P₀` from the founding fit's
expected information), 1,800 sections beside FWK. The switch's gain is built and runs first; the kinds' own gain, which carries the
copies' other 0.74, follows.

**A caution, fixed as G39** (11:49Z). `P₀` is the fit's expected information, `Σ_rows ln 2 · ρ(1 − ρ) x xᵀ`. A row where the fit opened
the switch fully adds little to it, so a direction informed only by confident held rows can keep a large gain and still turn. What
restrains the turn is the information along the direction FWK took. Let `Δ` be FWK's turn of the key and `I` the founding's information.
Then `R = Δᵀ I Δ / (|Δ|² · tr I / D)`.
- **G39a.** `R` is at least 1: FWK turned along a direction the fit informed at least as much as its mean direction, so G38(b) can hold.
- **G39b.** If `R` reads under 0.3, the own gain will not hold the key there. The term is then the held rows' information kept at the
  saturated rows' own curvature, and G38(b) misses.

**G39 scored** (the lead, relayed 11:50Z; over the key's 224 slopes, `I` the inverse of FWA0's `P₀`, the fit's prior included).
- **G39a HIT.** `R` reads 9.7 at FWK's `MEAN.1800`, 16.5 at `MEAN.600`, 14.8 at `MEAN.1200` and 7.6 at the end state.
- FWK turned along the directions the founding informed most: 58% of the turn's power lies in the top tenth of `I`'s spectrum and 3.5%
  in the lowest tenth.
- The turn is 11.2 posterior standard deviations along its own direction, and the fit's rows would pay 62 bits for it in expectation
  (59.6 on the slopes, 0.03 on the bias).
- Read over the whole key, `R` is 0.02 only because the bias stands on `2^(−16)` and the slopes on `2^(−24)`. The bias entry then holds
  the trace by its unit and not by its information, so a ratio over a key is read with its entries in one unit.

So the key moved hardest where the held rows had pinned it: the directions in which questions differ most are the ones the seen sets'
acts push along. The own gain divides a step by the information along it, so G38(b) can hold.

**G30 scored whole** (the lead, relayed 11:54Z; FWK against FWRB, parity and gate 3 equal, median section 1,029 ms). Writes at +1,800:
0 of 64 lowercase moves whole for both. Seventeen FWK rows reach their reference and run on with no stop (FWRB 4), e.g.
`q g h v esreverse v h g q = q g`. Cross 456 of 672 (454), code 230 of 256 (223), copy-reverse squares 44 (43), sums 42 (43). Bits a row,
FWK / FWRB: lowercase reversals 2.655 / 3.765, copies 4.045 / 7.408, close-capitals 1.915 / 2.243, sums 0.389 / 0.390, differences 0.333
/ 0.311, cross 3.008 / 3.190, code 0.2864 / 0.2662, long copies 4.58 / 8.05. Strands: FWK's pair 1.4098 nats a place, FWRB's 1.4092.
- **G30c** held on the strands, sums and differences. It missed the code panel by 0.0002 (+0.0202 against ±0.02), and close-capitals
  fell past the band on the better side.
- **A regression no clause named.** Width-one products went from 0.882 to 2.208 bits a row. It follows her material (G37's A reads
  2.195), so FWK's training under the kinds cost her own face on those rows.
- **G36's control** (FWK's `MEAN.1800` on the lined panels, no edges): lowercase reversals 25.92 and copies 15.08 (`Σ` 0.03 and 0.16 of
  32), close-capitals 2.834, cross 5.379, code 0.2637. It wrote 438 of 672 cross rows, 222 of 256 code rows and no lowercase move.

**The term: a move is one run carried from her act's first place** (fixed 11:55Z). The running switch charges each item by `log(m_s/p)`,
where `m_s` mixes every run at that item. That is the likelihood of a regime in which each item is copied from somewhere. A move's regime
is that one map carries the whole act. Its Bayes factor is the marginal over runs of the act's whole likelihood, `Σ_r w_r Π_j f_r(x_j)`,
and never the product of the items' mixtures, `Π_j Σ_r w_r f_r(x_j)`, which lets each item choose a different run. The fovea's own
evidence `E_r` already is a run's log likelihood along its run, cleared at a disagreement. So the switch reads
`logit ρ_i = key + log₂ Σ_r w_r 2^(E_r(a, i))`, over the runs alive since her act's first place `a`, with `E_r(a, i)` the run's evidence
over the act's items before `i`.
- On a move one run carries every item, and both charges agree after the first.
- On a value a computation builds from the expression's symbols (sorted, count, max, a width-one product's digits), no run lives past one
  item, so the switch returns to its key.

The restricted close and the spent source already read the runs alive since `a`. The switch, the close and the release then read one
object: the run that carries the act.

**G40**, fixed at 11:55Z for a host read on FWK's `MEAN.1800`, the switch charged by the runs alive since `a` and nothing else changed.
- **G40a.** Every move kind's rows within 0.05 bits a row of FWK's, on the plain and the lined cross panels.
- **G40b.** The code panel's sorted, count and max fall by at least 0.1 bits a row summed over the three kinds, and no other code kind
  moves by more than 0.03.
- **G40c.** On width-one product acts the current switch stands open (a mean `ρ` of at least 0.3 over their answer places), and the
  alive-run charge brings it under half that. Their rows move by less than 0.3 bits a row in this read, because the rise sits in her
  material. An arm with the alive-run switch would return them within 0.2 of FWRB's 0.882.

**G40 scored** (the lead, relayed 12:04Z; the host's word `alive`, `FoveaRows::alive_charge`: the charge `log₂(Σ_alive 2^(e_r(i)) + 1) −
log₂ Z_a`, the no-source unit counted as a run of ratio one, `Z_a` the fovea's total at her act's first place; the card refuses the word
for now, and the build reads FWK's mean without it bit for bit). Every panel row now prints its switch's mean `ρ` over the answer
places. **All three clauses MISSED, and (c) at its premise.**
- **G40c.** Width-one products read 2.208 → 2.208 with `ρ` 0.005 → 0.003: the switch was already shut, where I assumed at least 0.3.
  Their rise from FWRB's 0.882 is in her material alone (G37's A reads 2.195), and no charge of the switch reaches it.
- **G40b.** Sorted 0.815 → 0.846 (`ρ` 0.044 → 0.018), count 0.571 → 0.571 (`ρ` 0.007), max 0.060 → 0.060 (`ρ` 0.061): already shut.
  Slice 0.031 → 0.018 (`ρ` 0.361 → 0.579).
- **G40a.** Plain: lowercase reversals 2.655 → 1.957 (`ρ` 0.507 → 0.653), copies 4.045 → 4.157, copy-capitals 0.064 → 0.131 (`ρ` 0.186 →
  0.052), copy-digits `ρ` 0.744 → 0.538, cross 3.008 → 2.981. Lined, with no edges: reversals 25.92 → 29.13, copies 15.08 → 15.80,
  copy-capitals 0.184 → 0.242, cross 5.379 → 5.568.

Misread terms:
- I took the switch to stand open on built values and fixed a guess on it without reading `ρ` there. That is the premise rule's case:
  a premise is a presence at the consumer, read before the build.
- I left the runs' weights `w_r` unstated. The build weighed them by the fovea's posterior at her act's first place, which carries the
  template's agreement before the act. On the capitals' and digits' copies that posterior went to template runs, and it closed the
  switch where the carrying run then lived. The derivation means `w_r` to be the prior at `a`, the kinds' log-weights alone, with
  `E_r(a, i)` counted over the act's items. That is the lead's next term.

**What stands.** The switch is shut on every built value, so G32's cost and the width-one products' rise sit in her material. The term
for them is not the switch's charge. FWAL is not trained as specified, and `alive` stays off the line until G42 reads it as derived.

**G41**, fixed at 12:05Z for a host swap read on FWK's `MEAN.1800`: where in her material the width-one products' rise sits. With the
switch shut, the series passes her face alone. Her face also reads the fovea's shares through the map `K` at every place, and nothing
gates that by `ρ`. The kinds and the centres' own code reweight the hypotheses at the product acts too.
- **G41a.** With FWRB's `MEAN.1800` map `K` in FWK's mean, width-one products read within 0.3 of FWRB's 0.882.
- **G41b.** With FWRB's own rows in FWK's mean and FWK's `K` kept, they stay within 0.3 of 2.208.
- If G41a misses and G41b holds, the rise is in her own rows, trained where the joined face differs, and the read moves to those rows
  by block.

**G42**, fixed at 12:05Z for `alive` as derived (`w_r` the kinds' log-weights at `a`, the evidence over the act's items alone), on FWK's
mean.
- **G42a.** Plain lowercase reversals at most 2.0 bits a row.
- **G42b.** Copy-capitals within 0.02 of 0.064, and copy-digits' `ρ` within 0.05 of 0.744.
- **G42c.** Lowercase copies within 0.05 of 4.045, and the plain cross panel at most 2.98.

**G41 scored** (the lead, relayed 12:11Z; FWK's `MEAN.1800` on the host). **Both letters MISSED**: the rise sits in her own rows and
not in `K`.
- **G41a.** With FWRB's `K`, width-one products read 2.230 (FWK 2.208, FWRB 0.882).
- **G41b.** With FWRB's own rows and FWK's whole fovea, they read 0.896, so the products follow her rows.
- **By line.** The fine field's material from FWRB alone gives 0.895 (cross 2.945, lowercase copies 3.716, reversals 2.266). The level's
  rows and the chart's change nothing.
- **By block**, each block of the fine material from FWRB alone: pair contacts (`a`, `b`, `w`, biases) 1.678, carry circles 1.681,
  pump and friction 2.020, encodings 2.135, probe and tempers 2.146, moments and pace 2.185, readout 2.192, opening 2.208, `q`/`v`/`out`
  2.275. The rise is spread: about 0.53 bits a row each in the pair contacts and the carry circles, 0.19 in the pump, and no block
  holds it alone.
- **A composite.** FWRB's trained material with FWK0's founded fovea reads cross 2.835, products 0.966, lowercase copies 2.244,
  reversals 0.945 and close-capitals 2.204. That is the best composite read so far (G37's A read 2.840). Training under the kinds bought
  close-capitals 0.27 and cost the products 1.24, both in her material.

Misread term: I reasoned from where the fovea reaches her face at the product's own places. The rise came from training at other
places, carried by rows the products share: the contacts and circles that carry her digits.

**G42 scored** (`alive` as derived: each run's prior its kind's log-weight at `a`, over the kinds' total and the no-source unit, the
act's items' codes as evidence).
- **G42a HIT.** Plain lowercase reversals 1.958.
- **G42b MISSED.** Copy-capitals 0.096 (0.032 over the band), and copy-digits' `ρ` 0.623 (0.121 under).
- **G42c HIT.** Lowercase copies 4.053, the plain cross panel 2.975.
- **Lined, no edges.** Reversals 25.92 → 28.97 and copies 15.08 → 16.93; code 0.2864 → 0.2902 (sorted +0.033).

Misread term: I took the kinds' log-weights for a prior over runs. Normalised over every kind and the no-source unit, they dilute the
carrying run wherever several kinds stand at `a` (the lead's inference, not read). Under a move's regime, the no-source hypothesis is
the other regime, which the key already weighs. `alive` stays off the line.

**G43**, fixed at 12:12Z for a host read of where FWK's training moved her rows. Over one section under FWK0's fovea parts and one under
FWRB0's, both on FWRB0's material, accumulate her pair contacts' and carry circles' covectors by kind of place: product acts, digit
moves, letter moves, the other acts, and prose. Project each kind's difference onto the direction those rows moved, FWK's
`MEAN.1800` minus FWRB's.
- **G43a.** At least 60% of the aligned difference comes from the digit moves (copy, reverse and close on the digits). There the switch
  stands open (copy-digits `ρ` 0.744), and the fovea's points on digits enter her residual through rows the products share.
- **G43b.** Prose and the product acts together give at most 15%.

**FWKG stands as dispatched**, from FWK0 beside FWK, with one change. The composite above is the line's next founding: FWRB's mean, the
line's state, with the founded fovea parts. It waits on FWKG's read and G43, since an arm that trains it would cost the products again
if G43's cause stands.

**G43's first read** (the lead, 12:23 UTC; `read-kind-covectors` on the host, one section under each of FWK0's and FWRB0's fovea
parts, projected onto FWK's `MEAN.1800` minus FWRB's over the pair contacts and carry circles). Shares along that direction: the other
acts (sums, differences, the sentence and code worlds; 39 regions) 0.759, capital moves (4) 0.165, product acts (15) 0.091, bracket
moves (1) −0.015, digit moves (1) 0.0001, prose (50 stretches) 0.000, since the kinds and the shut switch leave prose as it was. Each
kind's difference meets the direction at a cosine near 0.003. As it stands G43a misses and G43b holds; one section held one digit
region, so four sections run as g43r before the score.

A term on the read. A direction drawn at random meets that difference at about `1/√N`, where `N` is the entries of the two blocks
(0.003 at `N ≈ 10⁵`), so shares of that projection follow each kind's norm and its noise. The direction that reads the products is
their own: `d_P`, those rows' descent covector summed over the held width-one products under FWRB0. A deposit `δ` moves the products'
code by `−⟨d_P, δ⟩` to first order, so a kind's share of the rise is `−⟨d_P, δ_k⟩`, with `δ_k` the difference of its covectors under
the two parts (attribution by gradient alignment, TracIn in its own literature).

The mechanism. Her logits' covector is `m − q`, with `m ∝ p·f′`. Where both parts hold the switch shut, `m = p` under each and `δ_k`
vanishes (products, sums, differences, built code values). It stands only where the kinds open differently: the copies of the code and
sentence worlds, the capital and digit moves. There FWK0's fovea carries the copy, `m_t` is near one, and her rows receive almost
nothing: the fovea explains them away. Those copies were where her pair contacts learned to address operand places at a lag, the
addressing a product needs where no fovea helps.

**G44**, fixed at 12:25Z for g43r with `d_P` added.
- **G44a.** Each kind's cosine with the trajectories' difference stays under `3/√N`, and one of the three largest shares changes sign
  across the four sections.
- **G44b.** Along `d_P`, the code and sentence worlds with the capital and digit moves give at least 70% of the products' rise; sums,
  differences and products together give under 20%.
- **G44c.** Her rows' covector power at those kinds is at least 10% lower under FWK0's parts than under FWRB0's, and within 3% at the
  products.

If G44c holds, the term is her own comparison inside acts: her face alone against the written symbol trains her rows beside the
joint's, two receivers in one act. Her face alone is the strand pass with no act (`strand_faces_of`), where the joint is
`strand_faces_acted`. (The message of 12:25 said that `read-fovea`'s `two_receivers_millibits` parts the code so; it does not: that
column is the ruler's own partition of lags and the no-source share.)

**G43 and G44 scored** (the lead, 12:50 UTC; g44r, four sections on the host, FWK0's fovea parts against FWRB0's on FWRB0's material,
over the pair contacts and carry circles, `N` = 1,021,472 entries, so a chance cosine stands near 0.00099; `d_P` the covector of the
cross panel's 32 width-one product rows under FWRB0, their answers compared).
- **G44a HELD.** Every kind's cosine with the trajectories' difference stands under `3/√N` (the largest 0.00285), and the code world's
  share changes sign across the sections (+716, −470, +149, −1,641).
- **G44b MISSED.** Along `d_P` the summed step difference lowers the products' code (−3.29·10⁹ on the read's grain; by section +0.13,
  +1.09, −0.70 and −3.79·10⁹, so four sections do not tell the sign). Of the sum, the code and sentence worlds with the capital and
  digit moves give 0.607, and the sums, differences and products 0.392.
- **G44c MISSED.** Covector power under FWK0's parts over FWRB0's: capital moves (16 regions) 1.627, sentences 1.009, code 1.006,
  digits 1.000, products 0.995.
- **G43a MISSED** (digit moves 0.0001: her mix held one digit-move region in four sections, one of about 200 terrain regions, so the
  open digit-copy switch hardly reaches training) and **G43b MISSED** (products 0.47 along the trajectories' difference, a share at a
  chance cosine).

Misread terms. G44b: I took a shut switch for no difference. `ρ ≤ 0.06` is not zero and differs between the two parts' keys, and a
difference at the products lies along `d_P` itself, since the same rows read the same answers: half a percent of power there counts
as much as a large difference elsewhere that meets `d_P` at a chance cosine. G44c: I took the open fovea for right. At a capital move
it opens on the source letter while the written symbol is its capital, so `m_t` falls under `p_t` and her rows counter it. The term
conditioned on G44c, her own comparison inside acts, does not stand.

What the read settles. At the founding FWK0's parts do not raise the products' code to first order. The 1.24 bits a row that FWK's
material cost the products (G41) were not paid there: they came as the parts moved, and the part that moved most was the key (G37).
FWKG tests it.

**G45**, fixed at 12:52Z for FWKG at `MEAN.1800`, read as G41 read FWRB: its trained material with FWK0's founded fovea parts.
- **G45a.** The width-one products cost under 1.30 bits a row (FWRB's material read so: 0.966; FWK's own state: 2.208).
- **G45b.** If G45a misses, `d_P` read along the trajectory, FWK's `MEAN.600` parts against FWRB's on FWRB's `MEAN.600` material, gives
  the open kinds over half the rise; that read is the one worth a card dispatch of forty sections.

**G36 scored** (the lead, 13:03 UTC; p329, FWED beside FWK from FWK0, 1,800 sections; e5vc's parity and gate 3 EQUAL; the median
section 1,067 ms). The writes first, on the lined cross panel at `MEAN.1800`: 17 of the 64 lowercase moves whole with their stop (13
copies and 4 reversals; FWK none), as `copy r v j v f f c = r v j v f f c`, `reverse v h g q = q g h v` and `reverse r t = t r`. Two
of the rest: `reverse m g b v c` wrote `v c v b g`, and `copy e w a` wrote `e` and ran on into prose. The lined cross wrote 461 of 672
rows (FWK 438), the lined code 220 of 256 (222), the lined long copies 14 of 32 (none); the squares, copy-reverse 46 (44) and sums 45
(42).

| Lined, bits a row with the stop | FWED | FWK |
|---|---|---|
| Lowercase copies | 1.562 (stop 0.006; `Σ 2^(−c)` 14.50 of 32) | 15.08 (9.77; 0.16) |
| Lowercase reversals | 3.574 (0.001; 4.81) | 25.92 (19.48; 0.03) |
| Capitals' stops | 0.000 to 0.001 | |
| Cross | 3.622 | 5.379 |
| Long copies | 2.99 | 33.35 |

Plain, FWED / FWK: cross 2.881 / 3.008, lowercase copies 2.787 / 4.045, reversals 1.555 / 2.655, width-one products 1.268 / 2.208, sums
0.507 / 0.389, code 0.2672 / 0.2864; the held passage on strands 1.4099 against the pair's 1.4098.
- **G36a MISSED** by letter: 17 whole against 20; FWK's none holds.
- **G36b MISSED**: `Σ 2^(−c)` 19.3 against 24. The stops HELD.
- **G36c HELD** on the strands, close-capitals, differences and code, and missed on the plain sums (+0.118 against the band's 0.1).
- **Outside the guess**: plain long copies 74.3 bits a row (FWK 4.6). FWE0 read 119 at its founding (FWK0 7.6), so the cost stands in
  the edges at reading, not in training; laid as lined, where the tail law reads the edges, the long copies fall to 3.0.

Misread terms. G36a and G36b: I took the founded answers' code to stand under training. Training gave the reversals back inside the
items (1.982 to 3.574 bits a row, `Σ` 11.27 to 4.81), not at the stop: the key's turn that G37 read later, whose term FWKG runs. G36c's
sums (inference, not read): a plain row takes its edges from the change points, and a sum's operand holds its operator.

The long copies' edges. `head_end` and `tail_start` each split the question's news once, by `n₁n₂(m₂ − m₁)²/n`, the likelihood ratio of
one shift of mean. At the true edge it is about `H·Δ²`, the template's places times the square of the news step, and it does not grow
with the operand. Inside the operand letters and spaces alternate, about 4.7 bits and near zero, and the largest split of that noise
grows with the operand's length, so a short template's edge is outrun by a long operand's own fluctuation. The template is known by
recurrence and not by surprise: `H` after the question's first place and `L` before her act's first place are the same whatever the
operand's length, which is why the tail law holds where an earlier act stands.

**G46**, fixed at 13:11Z for a host read place by place on FWED's mean, over the plain long copies and the plain sums.
- **G46a.** The change points put `head_end` or `tail_start` more than two places from the true edge, inside the operand, on at least
  half the long rows.
- **G46b.** Every long row's true `H` and `L` equal those of its kind's lined earlier act.
- **G46c.** With the edges set at those `H` and `L` (a ruler standing in for a held offset), the plain long copies fall under 6 bits a
  row and the plain sums come within 0.03 of FWK's 0.389.

If G46 holds, the law: `H` and `L` are held as the fovea's prior centres are, relative to `q` and to `a`, deposited where an act's answer
is seen whole and read through the kinds' key from the question's head; the change points stand for a template she has never trained.

**G46 scored** (the lead, 13:16 UTC; FWED's `MEAN.1800` on the host; the held offsets from a ruler, `Constitution::ruler_edges`, read
by `read-panel-code … edges`: the question's word and its space, then ` = `).
- **G46a HELD.** On the plain long copies the change points stand more than two places from a true edge on 30 of 32 rows (capitals 14
  of 16, digits 16 of 16), inside the operand on 29: `copy 4 2 6 6 1 6 0 9 8 8 = ` reads its end at 19 where it is at 5.
- **G46b HELD.** Laid as lined, every long row's earlier act gives its true `H` and `L` (32 of 32). The change points still miss on the
  lined digit rows (an end at 66 where it is at 52), and the tail law stands in front of them.
- **G46c HELD on the long copies and MISSED on the sums.** With the edges held at each row's own offsets, the plain long copies read
  2.93 bits a row (capitals 1.34, digits 4.51) against 74.33 from the change points (FWK 4.58). The plain sums read 0.507 with the edges
  held, as with the change points (FWK 0.389), and the differences 0.406 (FWK 0.333): their cost is not in their edges. Code moves from
  0.2672 to 0.2685, since its rows end on no ` = `.

Misread term (G46c's sums): I took the sums' rise for the plain rows' edges; held edges leave it as it was, so it stands elsewhere.

**The edge store** (derived, 13:21 UTC; one change, an arm from FWED). Beside the kinds, two faces over offsets, `H` counted from `q`
and `L` counted back from `a`, read through the kinds' key from the question's head, each beside a unit of weight one that stands for
the change points, as the no-source unit stands beside the lags. In training every act's answer is known, so the run that maps its
whole answer gives its `H` and `L` with no earlier act, and each face compares itself to that offset at its own gain (G22), the kinds'
own comparison. In a write the close and the spent source stand at each offset by its share and at the change points by the unit's;
shares add by class, as in the switched series. Founded at zero it is FWED bit for bit; founded from a fit over the training mix's acts,
as FWK0's key was, it holds what the tail law reads from an earlier act. The code world's rows teach their own tails.

**G47**, fixed at 13:21Z.
- **G47a.** FWED's rise over FWK on the plain sums (+0.118) and differences (+0.073) sits at the line end: at least 70% of each in the
  stop's code. The close carries the moves' stops (a thousandth of a bit), so her rows no longer learn the line end after an answer
  from the moves; the sums, with no close, keep only their own.
- **G47b.** Founded from that fit, the edge store reads the plain long copies under 4 bits a row, the plain lowercase copies and
  reversals no worse than FWED's 2.787 and 1.555, and code within ±0.002 of FWED's 0.2672.

**G47a scored** (the lead, 13:22 UTC; 64 plain sums and 64 differences read with and without a line end after each reference, on
FWED's and FWK's means). **MISSED.** The stop costs nothing under both. The rise is in the answers' own places: sums 0.507 against
0.389, differences 0.405 against 0.333; the stop's share 0.000 and −0.007. Misread term: I took the sums' rise for the stop.

**The edge store's founding** (the lead's plan, 13:22 UTC, with the answer of 13:24). The release is a mixture of spans,
`f(c) = Σ_span π(span) f_span(c)` with `π(e, t) = π_H(e − q) π_L(a − t)` and the change points' span carrying the unit; a span holds a
close only where one hypothesis maps `a` onto its opposite edge, and every other span's total is a range sum over the hypotheses reading
inside it. The store's weight beside the unit is founded at the bottom of the grain, so the founding is FWED bit for bit. A shut weight
learned by the joint covector never opens, since the mixture's derivative carries `π(1 − π)`; the weight is the store's evidence against
the change points, as the running switch's logit adds `log(m_s/p)` along an act: over trained acts
`Σ log₂ π_store(true offsets) − log₂ π_cp(true offsets)`, the change points' share at their span's grain where they miss, accumulated at
the store's own rate with its leak. The store plays on every act, its faces comparing themselves to each act's offsets whether its
weight is open or shut, and a store founded from a fit takes its weight from the same sum over the fit's acts. Staged: the host's
forward founded from a fit on the line's own act rows first (G47b), and the adjoint, the card and the arm only if G47b holds.

**G48**, fixed at 13:24Z, read beside stage one where it costs little (the composite reads of G41).
- **G48a.** The sums' and differences' rise is in her material: FWED's material under FWK0's fovea parts reads the plain sums within
  0.03 of 0.507 and the differences within 0.03 of 0.405, and FWK's material under FWED0's parts reads them within 0.03 of 0.389 and
  0.333.

**G48 scored** (the lead, 13:25 UTC). **G48a HELD**: the sums' and differences' rise follows her material, each within 0.002 of its
material's own state. On the plain cross panel, X is FWED's material with FWK0's fovea rows and Y is FWK's material with FWE0's edged
fovea rows.

| Plain, bits a row | X | Y |
|---|---|---|
| Sums | 0.507 | 0.387 |
| Differences | 0.405 | 0.332 |
| Width-one products | 1.324 | 2.315 |
| Close-capitals | 1.914 | 1.935 |
| Lowercase copies | 2.693 | 2.272 |
| Lowercase reversals | 1.155 | 1.226 |
| Cross | 2.916 | 2.873 |

FWK's material costs the products, FWED's the sums, and FWRB's neither (products 0.966 under FWK0's fovea, sums 0.390): each arm that
trained the kinds moved the shared rows somewhere. FWKG reads whether the key's turn moved them. The line's next founding is Z,
FWRB's mean material with FWE0's edged fovea rows, with the edge store founded from its fit once its host read stands.

**G49**, fixed at 13:26Z for Z, read on the host beside FWKG's reads.
- **G49a.** Plain sums within 0.01 of 0.390 and differences within 0.01 of FWRB's own; width-one products within 0.05 of 0.966.
- **G49b.** On the lined panel, `Σ 2^(−c)` of at least 28 of the 64 lowercase moves with their stop (FWE0 28.8), the stops under 0.01
  bits a row, and close-capitals within 0.05 of 2.204.

**G49 scored** (the lead, 13:29 UTC; Z, FWRB's mean material with FWE0's edged fovea rows, on the host). Plain, Z / FWRB: sums 0.390
/ 0.390, differences 0.308 / 0.311, width-one products 0.972 / 0.882, close-capitals 2.184 / 2.243, lowercase copies 2.108 / 7.408,
reversals 0.944 / 3.765, cross 2.815 / 3.190 (the best composite read), code 0.2615 / 0.2662. Lined, bits a row with the stop (each
stop the row's code less the same row's without it): lowercase copies 1.160 (stop 0.0032, `Σ 2^(−c)` 17.83 of 32), reversals 2.856
(0.0015, 7.38), close-capitals 2.703, copy-capitals 0.067, reverse-capitals 0.005, sums 0.194, differences 0.296, cross 3.556.
- **G49a HELD.**
- **G49b MISSED** on `Σ 2^(−c)`: 25.2 of 64 against 28. The stops HELD. Close-capitals missed as written (lined 2.703); the miss is
  the guess's, which set a plain figure (2.204) against a lined read; Z's plain close-capitals, 2.184, stands within 0.05 of it.

Misread term: I took FWE0's `Σ` for its fovea's on any material. The copies kept theirs (17.83 against about 17.5), and the reversals
fell from 11.27 to 7.38: on Z a lined reversal costs 2.856 bits a row where a plain one costs 0.944. Z stands as the founding.

The lined reversals (derived, not read). The edges confine the fovea to the span, but her face reads the whole lined row, the earlier
record's answer among it, itself a reversal of other letters. A face trained on prose continues what it has seen, so at each item she
may put mass on the earlier answer's letter, and the joint is a product, `m ∝ p·f′`: a confident face that is wrong pulls it off the
mirror's letter, and the switch does not overrule her.

**G50**, fixed at 13:28Z for Z, the lined reversals against the plain ones, by item.
- **G50a.** The lined reversals' extra code stands in the items, spread so that no single item index holds over half of it.
- **G50b.** At those items her own face (the strand pass with no act) puts at least twice the mass on the earlier answer's letter at
  the same index as on the plain row, and the switch's mean `ρ` over the answers differs between lined and plain by under 0.05.

**G50 scored** (the lead, 13:31 UTC; a new host ruler, `read-item-faces`, reading each row plain and lined at its answer's items: the
joined code of the written letter, the switch's `ρ`, and her own face's share, the strand pass with no act; item 1 is the act's first
place). The lowercase reversals' extra lined cost is 1.910 bits a row, all in the items' letters.

| Item | Code, plain → lined | Share of the extra | `ρ`, plain / lined |
|---|---|---|---|
| 1 | 0.646 → 2.188 | 0.808 | 0.096 / 0.098 |
| 2 | 0.225 → 0.544 | 0.167 | 0.559 / 0.526 |
| 3 | 0.066 → 0.118 | 0.024 | 0.906 / 0.919 |
| 4 on | nothing | | |

Her own share of the earlier record's answer letter at the same item, lined over plain: 1.98 at item 1, 2.72 at item 2, 2.23 at item
3; her share of the written letter at item 1 falls from 0.129 to 0.100. The kinds' log-weights read from the question's head fall after
an earlier record (row h0's centres 5.99, 9.53, 19.8, 11.0 and 3.5 bits plain against 4.04, 4.66, 8.2, 5.43 and 2.4 lined; read with
`read-kind-parts`' lags, not the engine's in-span set). The copies go the other way: lined, 0.97 bits a row under plain, the first item
1.894 → 0.731, her share of the written letter 0.085 → 0.371.
- **G50a MISSED**: item 1 holds 0.81 of the extra.
- **G50b MISSED** by letter at item 1 (1.98 against 2) and HELD at items 2 and 3; `ρ` differs by under 0.05 at every item.

Misread term: I took her face's pull toward the earlier letter for the cause. At item 1 the switch stands near 0.1 under both, so the
joint there rests on how strongly the kinds point, and their log-weights fall by 2 to 11 bits after an earlier record; her pull is real
and second.

The term (derived, 13:32 UTC). The keys read her reads of the head, and her reads carry everything before the question. A template is
what recurs across acts, and the theory's object for a unit's identity is its strand face, the head's own words turned back by the
rings' phases counted from `q` (atlas `tower.level-unit-is-the-epochs-strand-face`): the difference of the phase-carried moments over
`[q, s₀)` brought to `q`'s frame. It depends on the head's symbols alone, so it is the same for every act of the template whatever came
before. The kinds' key and the switch's key read it, refit on FWK0's fit rows; the head's edge comes from the tail law, the edge store
or the change points, in that order. Her own face's copying in context is left as it is.

**G51**, fixed at 13:32Z, with the keys reading the head's strand face, refit and read on Z's material.
- **G51a.** Row h0's centres' log-weights differ by under 1 bit between plain and lined; on the lowercase reversals, lined item 1
  falls under 1.0 bit (from 2.188) and lined reversals cost under 1.6 bits a row.
- **G51b.** Plain reversals and copies stay within 0.05 bits a row of Z's 0.944 and 2.108.

**G51 scored** (the lead, relayed 13:39 UTC; its note carried 13:47, ahead of the clock here). Built on the host only (the card refuses
the word): `headface`, the kinds' key reading the head's strand face `m = Σ_(q≤t<s₀) Ĝ(t − q)⁻¹ E⁺(u_t)` over the 16 turned modes'
moment encodings (32 reals), without the rings' fade, `s₀` from the tail law where an earlier act maps and from the change point
otherwise. The kinds were refit as FWK0's were (three panels, lowercase held out, the head's own centres, 800 steps; code 0.186 a place)
on C, FWRB's mean material with FWK0's fovea read with the head face. Z′ is FWRB's mean material with FWRB0's fovea, that fit's kinds,
the edges and `headface`; the switch's key unchanged.
- **G51a HELD.** Row h0's kinds' log-weights read the same plain and lined to the last digit (Z: 5.99 to 19.8 plain, 2.4 to 8.2
  lined). Lined reversals' first item 0.903 bits (plain 0.644); lined reversals 1.151 bits a row against Z's 2.856, `Σ 2^(−c)` 16.90
  of 32 against 7.38.
- **G51b MISSED** on the copies. Plain reversals held (0.942 against 0.944). Plain copies 4.454 against 2.108, copy-capitals 0.213
  against 0.035, copy-brackets 0.167 against 0.098; lined copies 2.899 against 1.160, so the lined cross only breaks even (3.552
  against 3.556); plain cross 2.934 against 2.815. On every copy question the head face gives the held lags 1.58 bits and centre 2
  5.69 (Z's key 4.85 and 6.05). The fit's own read without edges kept the copies near FWK0's (lowercase 2.465 against 2.129, capitals
  0.110 against 0.173).

Misread term: I took the change to be in the key's input alone. The kinds were refit without the edges and read with them, so the fit's
receiver was not the read's: its weights cover the copies where every lag in the question stands, and fall short where only the
in-span set does. The term: a fit compares the code of the receiver that will read it, so the kinds are refit on the head face with the
edges in place (the engine's in-span set, its close and its spent source); the switch's key stays.

**G52**, fixed at 13:40Z for Z's material with that refit.
- **G52a.** Plain copies within 0.15 of 2.108, lined copies within 0.15 of 1.160, and copy-capitals under 0.06 bits a row.
- **G52b.** Lined reversals under 1.3 bits a row, and the 64 lowercase moves' lined `Σ 2^(−c)` at least 33.

**G52 scored** (the lead, 13:43 UTC). `read-kind-parts` now hands the fit the engine's own hypotheses where the field reads with its
edges (the in-span set, the close and the spent source); the kinds were refit on the head face over Z′'s parts, otherwise as before. The
fit's code is 0.412 bits a place against 0.186 without the edges, the centres' biases −0.97 to −2.49 bits. No close entered the fit,
since a plain row's question starts at its first place with no line end before it, so the close's row stays at zero. Z″ is FWRB's mean
material with FWRB0's fovea, this fit's kinds, the edges and the head face.

| Bits a row | Z″ | Z′ | Z |
|---|---|---|---|
| Plain lowercase copies | 2.696 | 4.454 | 2.108 |
| Plain lowercase reversals | 0.965 | 0.942 | 0.944 |
| Copy-capitals | 0.033 | 0.213 | 0.035 |
| Plain cross | 2.848 | 2.934 | 2.815 |
| Lined copies | 1.653 | 2.899 | 1.160 |
| Lined reversals | 1.182 | 1.151 | 2.856 |
| Lined `Σ 2^(−c)`, 64 lowercase moves | 30.59 | 23.69 | 25.22 |
| Lined cross | 3.491 | 3.552 | 3.556 |
| Code | 0.2650 | 0.2636 | 0.2615 |

- **G52a MISSED** on the copies (plain 0.59 over Z, lined 0.49 over); copy-capitals 0.033 HELD.
- **G52b**: lined reversals 1.182 HELD; `Σ 2^(−c)` 30.59 against 33 MISSED, the most of any state read. Z″ reads the lined cross best.

Misread term: I took the copies' loss for the fit's receiver alone; the rest sits in the frame of the centres. A reversal's first source
place, `s₁ − 1 = a − L − 1`, stands at a fixed offset from her act, so centres counted from `a` hold it at any operand length. A copy's,
`s₀ = q + H`, stands at a fixed offset from the question's first place, so its distance from `a` grows with the operand. Z's key read
her reads, which carry the operand's length, and could shift weight among the `a`-counted centres; the head face carries none. The
edges know the start already: the restricted close names the copy's run as the lag that maps `a` onto `s₀`.

The term (derived, 13:44 UTC): a centre counted from the span's head edge, the lag `d₀ = a − s₀` standing as a hypothesis at item 1,
weighed by the kinds' key from the head face and entering the fit with the edges in place; the tail-side start stays counted from `a`.
The fit on lined rows, so the close enters it, is the next single change after this one.

**G53**, fixed at 13:44Z.
- **G53a**, a premise read on Z″ with `read-item-faces` before the build: at least 70% of the plain copies' extra over Z sits at item 1.
- **G53b**, with the head-edge centre and the refit: plain copies within 0.10 of Z's 2.108 or under it, lined copies under 1.25, lined
  reversals within 0.05 of 1.182, and lined `Σ 2^(−c)` at least 33 of 64.

**G53 scored** (the lead, 13:52 UTC). Built on the host only (the card refuses the word): `headedge` after `edged`. At each place of her
act, the run that reads the operand from its first place, `s₀ + (i − a)`, stands as its own kind after the close's, whatever its
agreement: its evidence is that agreement plus its kind's log-weight, it takes the place of the held lag `d₀ = a − s₀`, and its bias is
the weighing's third. The kinds were refit on the head face with the edges and this run in place (code 0.4125 a place; the run's bias
−1.58 bits; the close held at zero). Z3 is FWRB's mean material with FWRB0's fovea, the edges, the run, the refit kinds and the head
face.

| Bits a row | Z3 | Z″ | Z |
|---|---|---|---|
| Plain lowercase copies | 0.333 | 2.696 | 2.108 |
| Plain lowercase reversals | 0.947 | 0.965 | 0.944 |
| Copy-capitals | 0.002 | 0.033 | 0.035 |
| Close-capitals; sums | 2.188; 0.392 | | |
| Plain cross | 2.730 | 2.848 | 2.815 |
| Lined copies | 0.215 | 1.653 | 1.160 |
| Lined reversals | 1.161 | 1.182 | 2.856 |
| Lined `Σ 2^(−c)`, 64 lowercase moves | 45.00 | 30.59 | 25.22 |
| Lined cross | 3.386 | 3.491 | 3.556 |
| Code | 0.2690 | 0.2650 | 0.2615 |

- **G53a HELD.** On Z″ against Z, 0.929 of the plain copies' extra 0.578 bits a row sits at the first item (1.894 → 2.431).
- **G53b HELD** on all four parts.

The writes wait on the card's realization of the two words; these are reads of code.

The next term (derived, 13:52 UTC). A move is one run carried from her act's first place, and the edges fix the two runs a span admits:
the copy run forward from the head edge, `s₀ + (i − a)`, and its reflection backward from the tail edge, `s₁ − 1 − (i − a)`, the screw
and its reflection, the helical code's pairing of a strand with its reverse. Z3 stands the first as its own kind; the reversals still go
through the mirror's hypotheses, which weigh nothing until letters agree, and the centres counted from `a`. The reflected run stands as
its own kind beside the copy run, after the close's, with its evidence and bias as `headedge` has them, and the kinds are refit as Z3's.

**G54**, fixed at 13:52Z, with the reflected run, refit and read as Z3.
- **G54a.** Plain reversals under 0.50 bits a row (0.947), lined reversals under 0.50 (1.161), and the lined reversals' first item
  under 0.40.
- **G54b.** Copies within 0.05 of Z3's (0.333 plain, 0.215 lined), the lined `Σ 2^(−c)` at least 52 of 64, and code within 0.003 of
  Z3's 0.2690.

**G54 scored** (the lead, 14:01 UTC). Built on the host only: `tailedge` after `headedge`, the run reflected from the operand's last
place, `s₁ − 1 − (i − a)` (the mirror about `c = s₁ − 1 + a`), standing as a kind after the head edge's whatever its agreement, in the
place of that mirror and centre, its bias the weighing's fourth. The kinds were refit as Z3's (code 0.4108 a place; the reflected run's
bias −2.65 bits); the fit's own read of the lowercase reversals came out at 1.403 against Z3's fit's 0.967. Z4 is Z3 with this run and
that fit. Z4 / Z3, bits a row: plain lowercase reversals 1.005 / 0.947, copies 0.325 / 0.333, cross 2.731 / 2.730; lined reversals
1.258 / 1.161 (first item 1.002 / 0.912), lined copies 0.212 / 0.215; `Σ 2^(−c)` 44.30 / 45.00; lined cross 3.402 / 3.386; code 0.2688
/ 0.2690. Plain long copies: Z3 48.38 from the change points and 8.75 with the edges held (FWED 74.33 and 2.93); Z4 46.35. By item, Z4's
plain lowercase reversals cost 0.696 at item 1 under `ρ` 0.096, 0.228 at item 2 under 0.564 and 0.075 at item 3 under 0.908, and the
fit's own read of item 1 at `ρ = 1` is 0.057 bits.
- **G54a MISSED.**
- **G54b** HELD on the copies and code, MISSED on `Σ`.

Misread term: I put the reversals' cost in the kinds, where it sits in the switch: the switch's key still reads the question's whole
mean read and holds `ρ` near 0.1 at her act's first place. And I went against G52's own reading: a reversal starts at a fixed offset
from `a`, so the centres counted from `a` hold its start and the mirror carries it after, and the reflected run duplicates that pair,
where no `a`-counted centre could place a copy's `s₀`. `tailedge` stays off the founding; its reads stand here as a reading, and Z3
stands.

The term (derived, 14:02 UTC), as G51 stated it: the switch's key reads the head's strand face too. The question's whole mean read
carries the operand and what came before, and the switch's prior at her act's first place is the template's alone. `switch_ruler` is
refit with the head face as its input, on Z3's parts with the edges in place, so the fit compares the read's receiver (G52).

**G55**, fixed at 14:02Z, on Z3 with the switch's key so refit.
- **G55a.** Plain reversals' item-1 `ρ` above 0.5, plain reversals under 0.60 bits a row, lined reversals under 0.70.
- **G55b.** Plain copies under 0.30 and lined copies under 0.21, `Σ 2^(−c)` at least 50 of 64, code within 0.003 of 0.2690, plain sums
  within 0.01 of 0.392.
- **G55c.** Plain long copies with the edges held fall under 4 bits a row, from Z3's 8.75.

**G55 scored** (the lead, relayed 14:06 UTC). Built on the host only: `headswitch` after `headface`, the switch's key reading the head's
strand face (`read-switch-parts` puts the head face in its question column wherever the keys read it; `switch_ruler.py runfit` fits the
key under the running switch, the evidence path held). Refit on Z3's parts (three panels, lowercase held out): code 0.340 a place, the
act's bias −7.66 bits. Z5 is Z3 with that key, `b_out` kept.

| Bits a row | Z5 | Z3 |
|---|---|---|
| Plain lowercase reversals (mean `ρ`) | 0.084 (0.919) | 0.947 (0.697) |
| Plain lowercase copies | 0.070 | 0.333 |
| Plain sums; close-capitals | 0.387; 2.223 | 0.392; 2.188 |
| Plain cross | 2.665 | 2.730 |
| Lined reversals; lined copies | 0.150; 0.031 | 1.161; 0.215 |
| Lined `Σ 2^(−c)`, 64 lowercase moves | 60.65 | 45.00 |
| Lined cross | 3.328 | 3.386 |
| Code | 0.2718 | 0.2690 |

The plain reversals by item: 0.067 bits at the first (`ρ` 0.628), 0.012 at the second (0.930), 0.004 at the third.
- **G55a HELD.**
- **G55b HELD** (code +0.0028, inside the band; sums −0.005).
- **G55c MISSED.** Plain long copies with the edges held read 8.784 bits a row against 4 (Z3 8.752): the switch's key does not reach
  them.

Misread term: I took the long rows' cost for the switch's. On a plain row the head face takes `s₀` from the change points, which stand
inside the operand on 29 of 32 long rows, so the face reads part of the operand as its head, a template no act trained. The held edges
mended FWED's long rows (2.93) because its key read her reads, which need no `s₀`; Z5's two keys read the head face, which does.

The term (derived, 14:06 UTC): the span has one head edge. The head face reads `[q, s₀)` with the `s₀` the span takes, from the tail
law, the edge store and the change points in that order, and wherever the edges are held or stored the face reads them too.

**G56**, fixed at 14:06Z.
- **G56a**, a premise read on Z5's plain long rows with the edges held: the head face's `s₀` stands where the change points put it,
  inside the operand, on at least 29 of 32.
- **G56b**, with the head face's `s₀` taken from the held edges as the span's is: plain long copies under 3 bits a row, and the 64
  lowercase moves and the code panel within 0.003 bits a row of Z5's.

**G56 scored** (the lead, relayed 14:12 UTC). **G56a HELD**: on Z5's plain long rows the change point puts the head's end more than two
places inside the operand on 30 of 32. **G56b HELD**: with the head face's `s₀` the span's one head edge (from the tail law, else a held
offset, else the change point), Z5 with the edges held reads the plain long copies at 1.504 bits a row (8.784 with the face at the
change point); the lowercase moves plain and lined and their `Σ 2^(−c)` 60.65 read as without held edges; the plain cross 2.667
(2.665), sums 0.389 (0.387), code 0.2718 (unchanged). The ruler `read-panel-code … edges` now leaves a question that gives no offset on
the change points (the code panel's rows open on no word and end on no ` = `): its first read gave them offsets of zero and the code
panel read 0.385, the ruler's offsets and not the law's, which is the edge store's unit standing where no offset is known.

The arm follows FWKG's read: with its key law where G38 and G45 hold, Z5 with the edge store from its fit trains beside the line's
control from FWRB's mean, its guess fixed once the card writes Z5, and its writes shown first.

**G38 and G45 scored** (the lead, 14:14 UTC; p331, FWKG under e5vh beside FWK; parity EQUAL on six calls with the switch's rows, gate 3
EQUAL; the median section 1,046 ms). Writes at 1,800 sections, plain: lowercase 0 of 64 (FWK 0), cross 447 of 672 (456), code 219 of
256 (230), the squares copy-reverse 44 (44) and sums 48 (42). Bits a row, FWKG / FWK: lowercase reversals 3.908 / 2.655, copies 5.220
/ 4.045, close-capitals 2.116 / 1.915, sums 0.370 / 0.389, differences 0.283 / 0.333, width-one products 0.750 / 2.208, copy-capitals
0.084 / 0.064, cross 3.049 / 3.008, code 0.2865 / 0.2864, long copies 10.19 / 4.58. Under its own gain the switch's key ran: it moved
1.88 times its norm from the founding (cosine 0.229), the act's bias went from +3.18 to −10.78 bits, and `b_out` did not move.
- **G38 (the lead's) MISSED** on all four clauses.
- **G45a HELD.** FWKG's material with FWK0's fovea reads the width-one products at 0.815 (the FWRB composite 0.966, FWK 2.195),
  lowercase reversals 1.207, copies 2.601, cross 2.833.

Misread term (G39, mine): I read `R` as the guard; it measured the direction FWK turned, and FWKG ran along another. The runaway is an
error times a gain. The founding fit saw only the moves' panels; most acts in training are sums, sentences and code, where that fit was
wrong; its information along the act's bias came from rows it already held near `ρ = 1`, so it was small and the gain there large. The
key read the question's mean, which cannot shut one template without shutting all, so the shared bias took the whole correction. With
G41, G44c and G45: the products' cost came from her rows training through a switch open where the fovea is wrong, countering it as
they countered the wrong case at the capitals.

The term (derived, 14:15 UTC): a founding fit compares on the rows training will meet. The kinds' key and the switch's key are fit on
the line's own act rows, every template in its share of the mix, as the edge store's fit is, with the head face as input; training's
errors then start small wherever the fit holds, and the own gain holds. Under `headswitch` the switch shuts the sums and products by
template and stays open on the moves; the adjoint's switch rows read the head face first.

**G57**, fixed at 14:15Z.
- **G57a**, a premise read on Z5: the switch's mean `ρ` over the plain sums', differences' and width-one products' answers under 0.05
  each, against over 0.9 on the lowercase moves.
- **G57b**, with both keys refit on the line's own act rows: one section's covector at the switch's key, read on the host, under a tenth
  of the same read at FWKG's founding; the plain lowercase moves within 0.05 bits a row of Z5's, and the sums, products and code within
  0.005.

**G57a scored** (the lead, relayed 14:17 UTC). On Z5, plain cross, the switch's mean `ρ` over each row's answer:

| Set | Mean `ρ` |
|---|---|
| Sums; differences | 0.005; 0.004 |
| Width-one products (widths two, three) | 0.005 (0.005, 0.005) |
| Close-capitals | 0.007 |
| Lowercase reversals; copies | 0.919; 0.880 |
| Reverse-capitals; copy-capitals | 0.723; 0.523 |
| Reverse-digits; copy-digits | 0.643; 0.515 |

- **G57a MISSED** by its letter on one figure: the lowercase copies read 0.880 against over 0.9. The shut clause HELD on every built
  value, under 0.01 on each, two orders under the moves.

Misread term: I read a move's mean `ρ` as how far the switch opens. The running switch moves only by news, `log(m_s/p)` at each place
the act has written: at the first item it stands at the key's prior (0.628 on the plain reversals, G55), and where her face already
gives the symbol the fovea gives, the ratio is near one and `ρ` keeps its prior. That is the moved sets: she holds the capitals' and
digits' copies (copy-capitals 0.002 bits a row on Z3, G53), so their `ρ` stays near the prior's half (0.52 and 0.52), and she holds
their reversals less well, so they open further (0.72 and 0.64). A `ρ` where the two receivers agree costs nothing either way: the
joint `(1−ρ)u + ρf` is the same symbol, and the law does not fix it. The copies' mean falls under the reversals' for the same reason
(her face agrees with a copy more often than with a reversal). The switch is read where the receivers disagree, weighed by their
disagreement, and a mean of `ρ` over an answer is no law's quantity.

G57b waits on the card: the lead realizes `headface`, `headswitch` and `headedge` on the card with their parity first, then refits both
keys on the line's own act rows.

**G57b scored** (the lead, relayed 14:35 UTC; `GUESS_F1.txt`). Both keys were refit on the line's own act rows with the head face read:
48 training records of each of the cross world's six kinds (`write-cross-rows`) and the code panel, alternate rows fitted, lowercase held
out; the kinds first (code 0.122 a place), then the switch on the state carrying them (`runfit`; code 0.108 a place, the act's bias
−8.55 bits). Zks is Z5 with both.

| Bits a row | Zks | Z5 |
|---|---|---|
| Plain lowercase reversals; copies | 0.259; 0.315 | 0.084; 0.070 |
| Sums; differences | 0.388; 0.314 | 0.387; 0.317 |
| Width-one products; close-capitals | 0.920; 2.237 | 0.928; 2.223 |
| Plain cross | 2.690 | 2.665 |
| Lined reversals; lined copies | 0.378; 0.143 | 0.150; 0.031 |
| Lined `Σ 2^(−c)`, 64 lowercase moves | 54.97 | 60.65 |
| Code | 0.2671 | 0.2718 |

The switch's covector over the line's first section (`read-kind-covectors`, its 226 entries), Zks against FWKG0, by kind of act:
products 9.8e17 against 4.5e20, capital moves 9.0e18 against 1.6e22, the code world 5.5e18 against 3.7e21, the sentence world 8.6e17
against 2.1e21, each under a hundredth in power and a tenth in norm. With prose, 0.053 of FWKG0's power (0.23 of its norm), most of it
the bias outside every act, fed by prose (3.5e21 alone).
- **G57b HELD** on the covector at every kind of act, on the sums (+0.001) and on the code (−0.0047).
- **G57b MISSED** on the lowercase moves (0.175 and 0.245 over Z5, against a band of 0.05), and on the width-one products by its letter,
  on the better side (−0.008 against 0.005).

Misread term: I took the rows training meets for rows that inform the key. By G57a's term the switch moves only where the two receivers
disagree, and a fit of the joint code learns the same way: a row where her face already gives the fovea's symbol leaves the code the same
at every `ρ` and every kind, so it carries nothing to either key. The line's act rows hold the capitals' moves, which she holds
(copy-capitals 0.002 and reverse-capitals 0.005 bits a row); they told the keys nothing about opening on a move, while every shut
template pulled the head face's shared directions shut, and the act's bias went from −7.66 to −8.55 bits. Z5's fit had the long panel,
whose copies she does not hold (74 bits a row on the change points), and the digits' moves; that is where its keys learned to open.

The term (derived, 14:38 UTC): a fit's code is a sum over its rows, and the information a row gives a key is the disagreement it carries.
The founding takes its rows from both: the line's own act rows, in their share, which carry what shuts, and the panels' moved rows,
where she does not hold the move, which carry what opens; lowercase stays held out. That keeps G57b's covector on the acts and Z5's
opening on the moves.

**G58**, fixed at 14:38Z, read after p332b's parity and gate, one heavy host job at a time.
- **G58a**, a premise read on Zks: the plain long copies with the edges held read over 3 bits a row (Z5 1.504), since its fit met no
  long row.
- **G58b**, Zu, Z5 with both keys refit on the union of Zks's rows and Z5's (the three panels' fit halves), lowercase held out, the
  head face read: plain lowercase reversals and copies within 0.05 bits a row of Z5's, and lined `Σ 2^(−c)` at least 59 of 64.
- **G58c**, on Zu: the switch's covector over the line's first section under a tenth of FWKG0's in norm on each kind of act; sums and
  products within 0.01 of Zks's, and the code under Z5's 0.2718.

If G58b and G58c hold, Zu is the arm's founding: Zu with the edge store from its fit, the keys at their own gain, beside the line's
control from FWRB's mean, its writes read first on the whole panel. The prose covector at `b_out` points shut (its founding read had no
interior optimum and shut is best), so it moves no act.

**The card's parity of the head face** (the lead, p332b and p333, relayed 15:09 UTC). With the head-edge run planted and both keys on
the head face, three sections differed on 101 of about 40,000 sites. Split one part each: the kinds' key on the head face differs on
107, both keys on 108, the head-edge run alone is EQUAL. My prediction (fixed in a message at 14:47 UTC: the sites lie inside later
acts whose earlier act maps whole, where the card's change-point end and the span's tail-law edge part) MISSED: the card's `s₀` already
follows the tail law. The cause is the operand the card hands the face. A passage read by two streams is staged on the card as its known
places followed by as many open places, and an open place carries the class it is compared with, zero where it is not compared; the
card's head face, and the edges' tail law before it, read those open classes, while the host reads the act's own classes. Wherever a
question's head stands on uncompared places the card summed `E⁺` of class zero. The edges' parity had passed because its tail law
rarely met such places. The fix reads the known stream's classes for the tail law and the head face, which is the law's: a question's
head is what the passage gave, never what she is compared on. p334 reruns parity and gate 3 from 15:08 UTC.

**Z5 writes on the card** (the lead, relayed 15:27 UTC; parity EQUAL on all three parts at 15:15, gate 3 of e5vs EQUAL at 15:25; the
writes on e5vs at 15:26, shown to Brandon whole and kept outside the repository). Lined cross 513 of 672 whole: lowercase moves 59 of 64
(copies 31, reversals 28; FWED 17, FWK 0; the host expected 60.65), sums 58 of 64, differences 56, close-capitals 13 of 32, close-lowercase
none (a pairing she was never shown), every move on capitals, digits and brackets 31 or 32 of 32. Plain cross 458 of 672: 62 of the 64
lowercase moves reach their reference and none stops. Code 225 of 256. Lined long copies 23 of 32. What the writes show, in words:
- On a plain row she writes the lowercase operand and then reads it again, back and forth: `copy e w a = ` gives `e w a a w e w a w e`,
  `copy m b x = ` gives `m b x b x b x`.
- On the long copies that miss she stops near the operand's middle: 6 of 12 symbols, 8 of 14, 6 of 16, 8 of 18.
- Of the five lined lowercase misses, two leave the move for the code world's words after the first item or before it.

The plain rows' term (derived from `lags_of`, 15:29 UTC): the spent source stands only where the close does. The rule as built keeps the
close alone once the run has read the operand's opposite edge, and the close is pushed only where a place stands before the question
(`q ≥ 1`) to read; a plain row's question opens the passage, so no close is pushed, nothing is retained, and the mirror and her act's
centres read the operand again past its edge. A source read whole is spent whether or not a close stands: past the edge no hypothesis
reads the operand, the fovea holds only the no-source weight, and her face writes what follows. The line end that closes a line no
symbol opened is hers.

The long rows' term: with no earlier act mapping whole, the card's span takes the operand's end from the change points, which stand
inside a long operand on 30 of 32 rows (G46a), so the run reaches its tail early, the source is spent and the close writes. That is the
edge store's place (G47b), and it needs no new law.

**G59**, fixed at 15:29Z.
- **G59a**, with the spent source standing at the operand's opposite edge, close or none (host and card, with parity): no plain lowercase
  move reads its operand a second time, her face ends the answer with a line end on at least 32 of the 64, and the lined lowercase moves
  stay at 59 of 64 whole or more.
- **G59b**, a premise read on the nine lined long copies that stop early: the card's span took the operand's end from the change points,
  and her line end stands within one place of that end, on at least seven of the nine.

**G58 and G59b scored** (the lead, relayed 15:39 UTC; `GUESS_F1.txt`). Zu is Z5 with both keys refit on the union of the line's act rows
and the three panels' fit halves, lowercase held out, the head face read.

| Bits a row | Zu | Zks | Z5 |
|---|---|---|---|
| Plain lowercase reversals; copies | 0.158; 0.089 | 0.259; 0.315 | 0.084; 0.070 |
| Lined reversals; copies | 0.244; 0.040 | 0.378; 0.143 | 0.150; 0.031 |
| Lined `Σ 2^(−c)`, 64 lowercase moves | 58.90 | 54.97 | 60.65 |
| Plain cross; close-capitals | 2.676; 2.260 | 2.690; 2.237 | 2.665; 2.223 |
| Plain long copies, edges held | 1.692 | 2.696 | 1.504 |
| Code | 0.2633 | 0.2671 | 0.2718 |

The switch's covector over the line's first section, Zu against FWKG0 in norm: products 0.08, capital moves and the code world 0.06,
the sentence world 0.36, sums and differences 0.76, digit moves 2.5, bracket moves 1.1.
- **G58a MISSED** by its letter: Zks's plain long copies 2.696 against over 3 (Z5 1.504); the direction held.
- **G58b MISSED** on the reversals (+0.074 against 0.05) and on `Σ` by a tenth (58.90 against 59); the copies held (+0.019).
- **G58c** held on the products, the capital moves and the code world, and on the sums, products and code bounds; it missed on the
  sentence world, the sums and differences, the digit moves and the bracket moves.

Misread term (G58c): I took the union's optimum for a key training would keep. At the optimum of a code summed over two sets of rows
the two sets' covectors cancel, so each set's covector is the other's pull: on the line's rows Zu's key carries the panels' pull at
full strength, and training, which meets only the line's rows, moves it toward Zks's fit and gives the moves' opening back, as training
gave back FWK's founding (G30). G57's condition (fit on the rows training meets) and G58's (fit on rows that carry the opening's news)
hold together only where training's own rows carry that news.

**G59b MISSED**, for another cause than its premise. `write-next` lays a lined row's known record as an act before her own, and
`read-kind-parts head` on Z5 gives all nine early-stopping long rows their span from the tail law (`[5, s₁)`; the change points stand at
19 to 29). Three of the nine wrote the operand's length with items changed (digits n12, capitals n22, digits n40). Six wrote their first
6 to 8 items and a line end, 11 to 15 places in, where a run spanned by the change points would close 9 to 11 places in. The lead's
inference, not yet read place by place: her own face writes that line end where the mix's copies end; the cross world draws copies of 2
to 7 items.

Misread term (G59b): I took the stop for the fovea's. By G57a's term, on a move she holds the switch stays at its prior (about a half on
the capitals' and digits' copies), so `f′ = (1−ρ)u + ρf` keeps a floor of `(1−ρ)/|A|` on every symbol, and the series `m ∝ p·f′` lets
her face's line end win wherever she prefers it to the operand's next symbol by more than that floor's ratio. She learned where a copy
ends from a world whose copies end by the seventh item, and the switch learned nothing that opens it on a move she holds. Both of the
day's last misses are one term: the line's world teaches the length of a move as a count of its draw, never as the operand's end, and
its moves carry no news for the switch's key. The terrain draws each move's operand at every length the passage holds, with no length
privileged (log-uniform, for one), so that a move's end is the operand's and a long move she does not yet hold carries news on the
line's own rows.

**G60a**, fixed at 15:40Z, a premise read place by place on Z5's six lined long copies that stop early, at the place of the early line
end: her face prefers the line end to the operand's next symbol by more than 6 bits, the fovea's face gives the operand's next symbol
over 0.9, and the switch's `ρ` stands under 0.8. The arm whose world draws moves at every length is fixed once that read and G59a's
build stand.

**G60a scored** (the lead, relayed 15:49 UTC; `GUESS_F1.txt`). Teacher-forced, at the item where the card's writer wrote its line end on
the six lined long copies that stop early: her face's share of the line end 0.0000 to 0.0001 and of the operand's next symbol 0.17 to
0.97; the fovea's share of the next symbol 0.968 to 0.9999; `ρ` 0.906 to 1.000; the joint code of the next symbol 0.000 to 0.001 bits.
- **G60a MISSED** on its first and third clauses (her face prefers the next symbol on all six; `ρ` stands over 0.8 on all six) and held
  on the second (the fovea held).

Misread term: I took the field's faces for the writer's draw, and the lead's inference for a read. Teacher-forced, the field writes on
with no doubt, and her face holds no length for a copy (her share of the line end at most a ten-thousandth). G59b's term, that she
learned where a copy ends from the world's draw and wins through the switch's floor, is withdrawn: it was never present at its consumer.
The line end comes from the writer's own path (the card's `write-next` region: the prompt, the written places and the void, her act
ending at the void). The lead reads the host's writer on the same six rows beside the card's: if the host writes on, the card's write
path parts from the host's on long acts; if the host stops too, the writer's region differs from the teacher-forced one. The three rows
that wrote the operand's length with items changed are read the same way.

What stands of G59b's and G58's terms: the union's covector (G58c) stands on its own read, and with it the term that the line's own rows
carry no news for the switch on a move she holds, so a world drawing moves at every length is still the key's remedy; its claim on the
long copies' stop is withdrawn with G59b's term.

G59a's spent source passed its parity (EQUAL, 15:48 UTC); gate 3 and Z5's writes under it run as p336.

**G59a scored, and the writer's bisect** (the lead, relayed 16:04 UTC; `GUESS_F1.txt`; e5vt with the spent source standing close or
none, parity EQUAL 15:48 UTC, gate 3 EQUAL 15:59; the writes shown to Brandon with the file, kept outside the repository). Lined cross
513 of 672 and lowercase moves 59 of 64, as before; plain cross 470 of 672 (458): of the 64 plain lowercase moves 62 reach their
reference and 9 end the line there (none before); code 226 of 256; lined long copies 23 of 32.
- **G59a MISSED** on its first two clauses (four plain rows still go on with operand items, against none; 9 line ends against at least
  32) and held on the lined panel.

What the plain writes show: past the spent edge her face writes on, reading the answer's last letters as the start of the passage's
words and code (`copy e w a = ` gives `e w always`, `reverse r t = ` gives `t rfl`, `copy m d = ` gives `m d.capacity`). Misread term: I
took her face for the closer of a line that no symbol opened. Nothing in a plain row marks the answer as an act's line, so her face does
not end it; the lined rows end because the close reads the line end that opened their question. The four rows that go on with operand
items: past the edge no hypothesis reads the operand, so they are her face's own repetition (`agent-inferred`, not read place by place).

The term (derived, 16:07 UTC): an act closes as its line opened, and a passage's first place opens a line as surely as a line end
does. What stands before a passage's first place is the codec's opening unit, for a text codec its line end, declared at the boundary
chart beside the void (a fact of the chart, read by one law on every stream). The close at a question that opens the passage (`q = 0`)
reads that unit, and where a region is a cut of a longer passage it reads the place before the question wherever it stands (a heard
place). The series admits the line end there as it does on the lined rows, since her face gives a line end its share at an answer's
end.

**G61**, fixed at 16:07Z, with the close at `q = 0` reading the codec's opening unit (host and card, with parity), Z5's writes:
- **G61a.** Of the 64 plain lowercase moves, at least 48 write the reference and end the line there.
- **G61b.** The lined cross within 3 whole rows of 513, the code panel within 3 of 226, and the plain cross at least 500 of 672.

The bisect (host `write-next` on e5vt, the nine lined long rows the card did not write whole): the host wrote four whole (capitals n12,
digits n16, n34, n40), stopped early on three (digits n12 after 6 items, capitals n14 and n18 after 8), and on all nine its draws part
from the card's within the first 4 to 22 characters. Two things stand: a gap between the card's and the host's faces on long acts that
the parity state's short sections do not reach, and an early stop that the host's writer makes too, where teacher-forced the field
writes on (G60a). The lead reads the per-site head face and span arrays on long regions first.

**G60a re-scored, and G59b's term reinstated** (the lead, relayed 16:29 UTC). The read of 15:49 stood at the item after the last one
written, where a write ends its line at the separator's place after its last item (the reference holds the space there), so clause
one's competitor is the separator. Re-read at that separator, teacher-forced, on the four rows whose written items equal the
reference's (the card's 32-row write on e5vs):

| Row | Her face, line end over separator | Fovea's share of the separator | `ρ` | Joined line end |
|---|---|---|---|---|
| Capitals n12 | 7.78 bits | 0.998 | 0.5445 | 0.42 |
| Capitals n14 | 11.25 bits | 0.999 | 0.8193 | 0.69 |
| Digits n16 | 7.90 bits | 0.996 | 0.7004 | 0.30 |
| Digits n26 | 2.83 bits | 0.995 | 0.5325 | 0.025 |

- **G60a**: clause one holds on three of four (n26 2.83 bits), clause two on four of four, clause three on three of four (n14 0.82).
  Capitals n18 and digits n34 wrote items that part from the reference (n18 at item 2, n34 at item 6), so the teacher-forced read is not
  their writer's state.

G59b's term stands: at the separator after the items the line's world taught her (its copies end at 2 to 7), her face prefers the line
end by 8 to 11 bits, the fovea holds the separator, and the switch, which no news has moved while the two receivers agreed, stands near
its prior, so `f′`'s floor `(1 − ρ)/|A|` lets her line end through (0.42, 0.69, 0.30). Its withdrawal at 15:50 stood on a read at the
wrong place; I withdrew a term on a read whose place I did not check against the guess's own ("at the place of the early line end").

The writer's bisect is closed (the lead, 16:30 UTC): the card's writes of the 32-row long panel had been set beside the host's writes of
a nine-row table, and the writer draws each row from the key stream at its index in its table, so the two drew those rows at different
keys. On the same nine-row table the card writes the host's nine writes character for character, and the per-place dump (head faces,
`ρ` at each row's last place over three steps) reads the same on both. There is no gap.

The lead's read on e5vw (Z5, the lined long panel, teacher-forced, the separator after each item) shows the whole of it: her face
copies a long copy's first 5 or 6 items at 0.85 to 0.9998 an item as the fovea does (0.91 to 0.99), so the act carries almost no news and
`ρ` stays near the key's prior; at the separator after the fifth to seventh item her face writes the line end at 0.88 to 0.9997 and the
fovea holds the space at 0.99; one place later her face loses the items (0.005 to 0.9) and `ρ` reads 0.98 to 1.0. Capitals n18 is the
control: her face missed its second item, `ρ` stood at 0.995 from there, and her line end at the separators reached the joined face at
0.0002. The stops are draws from the switch's prior where the two receivers had agreed until then.

No term on the join: the switched series is the average over whether the fovea applies, weighed by its posterior, and where the two
receivers agree no evidence moves that posterior, so at their first parting the prior decides. The prior is the key's, and the key was
fit on rows where they never part (G57b). The lever is the world: moves drawn at every length put the parting places on the line's own
rows, where her face's length law and the switch's key both meet the news.

**G62**, fixed at 16:30Z, the arm. The cross world draws each move's operand length `L` with weight `1/L` over 1 to 48 items, for the
copies, reversals and closes on digits, capitals and brackets (lowercase held out as now), its share of move records and every other
kind unchanged. The arm founds both keys on its own world's act rows with the head face (G57's law), the control is Zks on the present
world's rows, both on FWRB's mean material with Z5's fovea parts, the spent source (G59a) and the close at a passage's opening (G61) where
it is built; 1,800 sections each, keys at their own gain, read at their saved means, writes first, loudness beside.
- **G62a**, writes: the lined long copies at least 28 of 32 whole in the arm, against at most 24 in the control; the lined lowercase
  moves at least 59 of 64 in the arm; at the separators of G60a's four rows the joined line end under 0.05 in the arm.
- **G62b**, the switch: the item-1 `ρ` on the copy and reversal questions at least 0.9 in the arm, and under 0.01 on the sums',
  differences' and products' answers.
- **G62c**, the rest: sums and differences whole within 2 rows of the control's, width-one products at least the control's, code within
  3 rows, and the held code within 0.002 nats a place of the control's.
- **G62d**, a premise at the arm's founding: its switch's covector over the first section under a tenth of FWKG0's in norm on each kind
  of act.

**G61 scored** (the lead, relayed 16:47 UTC). Built: the boundary chart declares its opening unit beside the void (`Codec::opening`; for
text its line end, class 1 on `CODEC_M`), the fovea carries it (`opening C`, set by `found-opening`), and a close at a question that opens
the passage reads that class (`FoveaRows::lags_of` on the host, `field_fovea_weights` on the card). Parity on `FB2_fovhf_parity` with the
opening EQUAL on three sections, the pairs reading 418,817,813 against 418,818,172 without it, so the new branch was exercised. Z6 is Z5
with the opening and nothing else; its writes on the card (e5vx), shown to Brandon whole: plain cross 518 of 672 (Z5 470), of the 64
plain lowercase moves 57 whole (copies 29 of 32, reversals 28; Z5 3 and 6); lined cross 513, lowercase moves 59; code 226 of 256; lined
long copies 23 of 32.
- **G61a HELD** (57 against at least 48).
- **G61b HELD** (lined 513, code 226, plain 518 against at least 500).

Of the seven plain lowercase misses, two leave the move before its first item for the code world's words (the switch's prior at a copy
question that her face reads as code), one ends a line a separator late, and three reversals write one item past the operand's first
(`reverse o p = ` gives `p o p`); the long copies wait on G62's world.

**G62d scored** (the lead, relayed 17:17 UTC; commit `a7774d8e3`). Built: the terrain word `lengths` draws each move's operand length `L`
with weight `1/L` over 1 to 48 items (`cross_record_lengths`, `move_length`; integer weights over the lengths' common multiple),
lowercase held, every other kind as it stood; `write-cross-rows … lengths` gives 288 rows (copies 14.3 items on average, reversals 15.8,
closes 8.3, the longest 48). G62_A founds on Z6: the kinds refit on those rows and the code panel with the head face (2.79 bits a place
under Z3's switch), the close's bias held at zero, then the switch (`runfit`; 0.965 bits a place, mean `ρ` 0.468, the act's bias −6.44
bits). Its own gain is `P` inverted over the 32 head-face coordinates the key reads, the constant coordinates held at zero (with them
in, `P`'s entries passed 2^63). G62_C is Zks with the opening and G57's own gain on the present world. The two differ in the fovea's
kinds, the switch and the gain lines and the one terrain word.

The switch's covector over the line's first section of the arm's world, G62_A against FWKG0's G57 read, in norm: products 0.15, capital
moves 0.54, bracket moves 535 (one long bracket move, 59 compared places), sums and differences 1.27, the sentence world 0.07, the code
world 0.04; the section held no digit move.
- **G62d MISSED** on the products, the capital and bracket moves and the sums and differences; it held on the sentence and code worlds.

Misread term: I took a fit on the line's world's rows for a key at the line's pull, as if the world alone set where the line pulls. A
joint fit's gradient vanishes only as a sum over its rows, and the kinds share the 32 head-face coordinates, so at its optimum each
kind's covector is the other kinds' pull through them (G58c's term, inside one world). The optimum is the line's stationary point only
where the rows stand in the shares the line draws them in, by kind and by length. Under the old world's moves every kind carried little
news, the kinds' pulls were small beside FWKG0's and the shares mattered little (G57b). Under `1/L` a move's news grows with its operand
past the length her face holds (G60a: 8 to 11 bits at a separator past it), so the kinds' pulls are large, and 48 rows a kind weigh them
by count where the line weighs them by draw and length. The yardstick has the same defect: FWKG0's covector was read on the old world's
first section, and a covector is a sum over its section's news, so on every kind whose draws the world changed the ratio sets this
world's news against that world's, and on a kind the section drew once (one bracket move) it reads that draw. The lap at its own gain
refits the shares as the line draws them; G62a to G62c stand as fixed, read at the mean.

**G63**, fixed at 17:20Z, on the host beside or after the arms, one heavy job at a time: the switch's covector summed over the arm's
world's first ten sections.
- **G63a**: summed over every act, G62_A's `MEAN.1800` under a third of its founding's in norm.
- **G63b**: by kind, at `MEAN.1800`, the capital moves, the bracket moves and the sums and differences each at least a third of the
  founding's in norm: they carry one another's pull through the shared coordinates, and training moves the shares, never the contention.
- **G63c**: the founding, summed over every act, under half of Z6's on the same sections (Z6's keys met the panels and no world of
  long moves).

If G63a misses, the key had not reached the line's pull by section 800 and G62's clauses read a key in transit; if G63b misses, the
kinds do not contend on the shared coordinates and the founding's miss was its shares alone.
