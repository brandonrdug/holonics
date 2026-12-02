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
