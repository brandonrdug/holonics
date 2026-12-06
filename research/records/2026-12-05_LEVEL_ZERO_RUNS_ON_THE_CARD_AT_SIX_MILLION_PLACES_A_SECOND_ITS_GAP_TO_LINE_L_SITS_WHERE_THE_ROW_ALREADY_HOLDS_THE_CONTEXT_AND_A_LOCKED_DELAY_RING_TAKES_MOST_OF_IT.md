# Level 0 runs on the card at six million places a second; its gap to line L sits where the row already holds the context, and a locked delay ring takes most of it

Refs #404. Status: [measured, December 5 (UTC), the PC lead; steps 0 and 1 of the recomposition and the first object of step 2, built
and read on the card]. Owners it builds: [THE_LEVEL](../../docs/THE_LEVEL.md) (the law on one page), `crates/hnn`, `crates/hnn-card`.
It follows the premise read of the same day
([A level that learns only at its own face…](2026-12-05_A_LEVEL_THAT_LEARNS_ONLY_AT_ITS_OWN_FACE_AND_FOUNDS_ITS_OWN_RINGS_READS_PROSE_LEAN_AND_RUST_IN_ONE_PASS_THE_SYMBOLS_WORD_IS_RELEASED_SITE_BY_SITE_AND_REST_WITHOUT_WAKING_LOSES_WHAT_WAS_LEARNED.md)).
Receipts: [`receipts/2026-12-05_level0_card/`](receipts/2026-12-05_level0_card/).

## 1. What was built

- **The law crate** (`holonics-hnn`, integers only): the octet's word on rings 5, 7, 9 released ring by ring; the face's logarithms and
  powers of two from tables computed by squaring; the level's site stores, contacts, face, step and founding as the CPU reference.
  On the premise diet it reproduces the premise reader's codes within 0.01 bit at every tenth.
- **The card** (`holonics-hnn-card`, binary `hnn` with six commands): one warp reads one stream, a block's warps are one walker
  sharing its exponents, the site stores are charged by atomics in any order, the walkers merged as their mean after each lap. The
  CPU reference and the card agree bit for bit on 4,096 places: every place's news, every exponent, every saving and every written
  unit (`hnn check`).
- **The state** is a list of parts (`PARTS`, `key=value` words) with each store's slots beside it.
- **The width census reads both crates.** Their two widths have rows (`FACE_BITS`, picked: the plan's grid of `2^-16` for the face's
  logarithms, not derived, which raises the picked ceiling to 14; `TABLE_BITS`, the chord tables' realization), and their literal
  shifts are counted from here (23 and 41): the packing of counts, digits and keys into words, not yet named from the widths they
  follow.

**The face's step stays a rate by number.** Three forms of the patch solve from the moments were read on the premise diet before
the card was built, against the premise reader's step on the same structure: the met power halved each lap (0.15 to 0.2 bits an
octet worse, and it diverged when founding), the met power leaking as a site's counts do (0.06 to 0.08 worse, diverged when
founding), and the face-weighted moment (diverged). The step is the premise read's (its scale `2^10`, its leak `2^-12`), an open
defect of the precision law and of gap 3.

## 2. Level 0 alone on her store (L0A)

2,750 laps of 983,040 places, 2.7 G octets of her store's diet, stores of `2^27` slots a ring (7.5 GB on the card), in 15.5 minutes:
about 4.5 M compared places a second on the card with 40 contacts, against line L's 16,000.

Her held rows (`store600`, 108,105 places), with no deposit, in nats a place, beside line L at step 74 (its own diet, about 270 M
octets):

| | books | code | logic | science | theory | web | wikidata | all |
|---|---|---|---|---|---|---|---|---|
| line L, step 74 | 1.603 | 1.191 | 0.986 | 1.499 | 1.351 | 1.435 | 1.141 | 1.314 |
| L0A, lap 275 (270 M octets) | 1.704 | 1.642 | 1.248 | 1.649 | 1.575 | 1.648 | 1.837 | 1.616 |
| L0A, lap 2725 (2.7 G octets) | 1.688 | 1.603 | 1.211 | 1.615 | 1.540 | 1.599 | 1.718 | 1.569 |

Both guesses missed (1.50 at lap 275, 1.40 at lap 2750). Ten times the diet bought 0.05 nats. The stores are full: at lap 275, 85%
of the slots hold a site in every ring, 21% of them charged once.

**The room binds** (L0B, guess 0.05): the same law with stores a quarter the size read the held rows at 1.688 at lap 275, 0.072
worse.

## 3. Where the gap sits

Each place of the held rows split by the longest run, ending just before it, that the same row already held earlier, and whether the
octet after that earlier run is this one (a copy from within the row would name it). Nats a place at lap 275 (`copy_gap.py`):

| run held | copy | share of places | line L | L0A | L0C | L0D |
|---|---|---|---|---|---|---|
| 0-3 | no | 0.705 | 1.598 | 1.679 | 1.825 | 1.783 |
| 0-3 | yes | 0.124 | 0.556 | 1.140 | 0.758 | 0.761 |
| 4-7 | yes | 0.058 | 0.199 | 1.209 | 0.388 | 0.384 |
| 8-15 | yes | 0.043 | 0.154 | 1.632 | 0.344 | 0.320 |
| 16+ | yes | 0.035 | 0.119 | 1.318 | 0.205 | 0.186 |
| all | | 1.000 | 1.314 | 1.616 | 1.539 | 1.506 |

At the 14% of places whose context the row already holds four or more octets back, line L codes 0.12 to 0.20 nats and L0A 1.2 to
1.6: 54% of L0A's gap. At places the row holds no such context, L0A stands 0.08 from line L.

## 4. The delay rings (L0C) and founding by balance (L0D)

A delay ring of length `n` (1 to 512) is driven by the stream and presents the unit `n` places behind; its charge is the run of places
at which the stream agreed with it. The ring of most charge is locked: the lag at which the stream closes on itself. Its unit and the
octave of its charge are a base source, which trials may found by measured saving like any other (THE_LEVEL, the law). It was founded
alone at lap 1 (saving 1.62 bits a place) and in products with the units one to four behind at laps 2 to 8.

L0C (guess 1.46 held, copy places at most 0.5, the rest within 0.02): copy places fell to 0.21 to 0.39 nats, but the places with no
held context rose from 1.68 to 1.83 and the held rows read 1.539. Founding had stalled: after lap 13 no trial passed the grain of
2^-10 bits a place, 33 contacts stood, and the long products L0A had founded early were never founded. Resting the locked ring's
contacts on L0C's state made those places worse still (1.878), so the loss was the structure, not the lock.

L0D (guess 1.50 held, those places at most 1.72): a standing contact whose saving is negative rests by its own balance, and under
capacity any trial that saves founds. 33 founded, 18 rested, 16 standing at lap 275; the held rows read 1.506 (live, each row alone:
1.484), the places with no held context 1.783, the diet's news 1.211 against L0C's 1.278. Both guesses missed narrowly. **Correction
(§8):** the spread that judges a founding change is run to run, not lap to lap. The same law run four times reads 1.506 to 1.579 at
lap 275, so this gain over L0C is inside it; founding by balance stays in the law by the theory's rule (a part is kept or rested by its
own balance), not by this measurement.

| | books | code | logic | science | theory | web | wikidata | all |
|---|---|---|---|---|---|---|---|---|
| L0D, lap 275, no deposit | 1.713 | 1.466 | 1.248 | 1.650 | 1.581 | 1.604 | 1.301 | 1.506 |
| L0D, lap 275, live, each row alone | 1.701 | 1.458 | 1.233 | 1.627 | 1.555 | 1.584 | 1.253 | 1.484 |
| L0D, lap 275, the diet's news (live) | 1.581 | 1.078 | 0.881 | 1.386 | 1.174 | 1.382 | 0.735 | 1.211 |

**The lock census separates kinds** (`lock_census.py` on each slice's first 40,000 held octets; the rings' charges are a function of
the stream alone). The share of places whose locked ring holds 8 or more places of charge, and the lengths that lock most:

| kind | charge 8+ | lengths that lock most |
|---|---|---|
| images | 0.685 | 29 (13,132 places: the image's line), 60, 89, 31, 118 |
| sound | 0.224 | 1, 60 to 63 (its period) |
| code | 0.381 | 1 (indent), then whole lines repeated at 100 to 471 |
| wikidata | 0.357 | 35 to 70 (an entity's name on every line) |
| dialogue | 0.357 | 368 to 491 (turns repeated) |
| web, science, logic | 0.18 | lines and blocks repeated at 36 to 474 |
| theory | 0.040 | 23 to 271 |
| books | 0.023 | none above 19 places |

This is the plan's expectation for step 2: an image locks the ring of its line length, a sound its period, code its indent and lines,
prose nothing at this level.

## 5. What she wrote

The persistence panel's prompts, 256 places each, drawn from her face at its own temperature, beside line L's writes on the same
prompts. Level 0 writes the words and idioms of the register for a few places and leaves it within a window: books keep their kind in
0.06 to 0.31 of the 32-octet windows (line L 0.19 to 0.38), code 0.00 to 0.44 (line L 0.50 to 0.69); images keep theirs in 0.44 to
0.88 with the delay rings and 0.19 to 0.94 without (line L 1.00). Three, at L0D's lap 275:

```text
PROMPT   …  Holonics.Foundation.PadicTower⏎import Mathlib.NumberTheory.Padics.RingHoms⏎import Holonic
REF      s.Foundation.Holon⏎import Holonics.Foundation.Receiver⏎import Holonics.Foundation.SectionResidual
LEVEL 0  s.Foundation.PadicTower and⏎pander the diameteorolonics.Founds the issues within is in and⏎soc.
LINE L   s.Foundation.PadicTower⏎import Mathlib.NumberTheory.Padics.RingHoms⏎import Holonics.Foundation.PadicTower

PROMPT   …yright 2015 Square Inc.⏎//⏎// Licensed under the Apache License, Version 2.0 (the "License
REF      ");⏎// you may not use this file except in compliance with the License.
LEVEL 0  "); you want to the License in a normal; iflands on unassust link', continue in Answer(ne to main
LINE L   ");⏎//⏎// - Copyright 2015 Square Inc.⏎# Update Notification Substituting Page<SkipContact>

PROMPT   …s one's first thought, on reading the poem, is given to the sad deterioration of Solomon.
REF      It is hard to recognize in this handsome nullity, the great king " who was wiser than all men."
LEVEL 0  G�J 5̢lepp{ą =!��gfirebrows and/or ind-reen LS meluatrue⏎ * @version class. I had remedy.
LINE L   The decomposition of each entire Combine Lean, Whom. What was worth to ask ; p. rhoway violence*
```

A level with no held state keeps no kind: the plan's expected miss of steps 1 and 2, which step 3 answers. The writer draws octets
that share a residue with a likely letter (high octets after `G` above): the hand-set key of the word (residues mod 5, 7, 9) shares
sites between unrelated octets, the open item the premise read named.

## 6. What this decides

- **Step 1's criterion is not met.** Level 0 does not reach line L's code on her held rows (1.506 against 1.314 at the same diet).
  The gap is not where the local law is weak: at places with no context held in the row level 0 stands 0.08 to 0.19 from line L.
- **Reach is the binding piece, and the theory's own object carries most of it.** The locked delay ring took the copy places from
  1.2-1.6 nats to 0.19-0.38. What remains at them is short runs (0-3 octets held, copy holds: 0.76 against line L's 0.56).
- **The room binds, and upkeep is next.** A quarter of the room costs 0.07 nats, and resting contacts that do not pay their way
  helped more than any founding: the stores need the law by which a site pays for its slot.
- Next, in the plan's order: the supply and the share between locks (two tubes), a site's upkeep, then closure and level 1 for kind.

## 7. Closure by the level's own news, as sources at level 0 (L0E): missed

The first stage of step 3, built and read the same night. A unit closes where level 0's news peaks (the octet whose news stands above
both neighbours' opens the next unit, read one place late); a unit is named by the chain of its octets. Three base sources were put in
level 0's pool beside the delay ring: the last closed unit, the one before it, and the open unit (each drawn about as often as a near
lag). The card and the CPU reference agreed bit for bit. Guess (fixed at 04:30 UTC): held rows at most 1.42, places with no held
context at most 1.70, books' windows kept at 0.20 or more on average.

[measured, lap 275, beside L0D] Held rows 1.592 against 1.506; places with no held context 1.883 against 1.783 (`copy_gap_L0E.txt`); the
diet's news 1.291 against 1.211; books' windows kept 0.07 on average (L0D 0.11). Every guess missed and every slice is worse.

- The units the peaks cut are syllables (mean 3.2 octets: `ana|ly|sis`, `de|fect`, `Less|er`), so the open unit is a context of one
  to three octets.
- The open unit alone saved 1.84 bits a place at lap 1 and was founded first; from then nearly every trial was a product with it, and
  the products of the units behind that L0D founds (two to six octets, crossing a unit's start) were never proposed. Founding's draw,
  which picks the standing contact to extend by its saving's rank, kept to the first winner.

The change left the line. **Revised (§9):** at a fixed structure the same particles, read by contacts given by command, take the held
rows 0.044 lower; L0E's loss is inside founding's spread (§8), and what it showed is founding's draw keeping to its first winner, not
particles that carry nothing.

## 8. Founding is the scatter: one law founds structures that read 1.506 to 1.579

[measured] The same law (L0D's), run again from nothing on the same diet with the same draws, read her held rows at lap 275 at 1.506
(L0D), about 1.53 (L0G's control, 1.537 at lap 250 and 1.524 at lap 300), 1.568 and 1.579 (`L0R`): a spread of 0.07. The card's
order of deposits changes the savings in their last places, and founding turns that into another structure. The structure L0D
founded (16 contacts), given by command to a level that founds nothing, reads 1.504 and 1.502 in two runs from nothing: one
structure reproduces to 0.002. So a structure accounts for the code, founding finds structures 0.07 apart, and a founding change
read in one run proves nothing under that size. Three readings above stand inside the spread and are withdrawn as measurements:
L0D over L0C (§4), L0E's loss (1.592, §7), and two arms read the same night, upkeep as a slot's claim (1.555, then 1.593) and the beat
of the news as a base source (1.585). The copy places' fall under the delay rings (§3, §4: 1.2-1.6 to 0.2-0.4 nats) stands far
above it.

**Arms at a fixed structure** (L0D's 16 contacts by command, founding off, lap 275; `L0F`), where the spread is 0.002:

| | held rows | the diet's news, laps 251-275 |
|---|---|---|
| control, two runs | 1.504, 1.502 | 1.216, 1.216 |
| the face's step paid once a pair (PR 1475 §7.1: `d_s = g_s / (a_s Σ a)`, no rate by number) | 1.493 | 1.340 |
| upkeep as a slot's claim (a site's charge, halved per turnover of the room since its last visit, decides only which site gives up its slot) | 1.501 | 1.216 |

The step paid once a pair reads the held rows 0.010 lower and the diet, which she reads while learning, 0.124 higher: its steps are
sized for the worst pair, so the exponents move too slowly to follow her stream. It is not taken. Upkeep as a claim changes nothing
by lap 275. Upkeep as a leak of the counts themselves (L0G, from nothing with founding, to lap 1000) read 1.561 against its control's
1.494 and the diet 1.285 against 1.197; that difference is near the founding spread and is not counted either way, but halving a rare
site's counts between visits takes the precision the face reads it with.

**Founding arms over several runs** (`L0K`; held rows at lap 275, the control's three runs 1.506, 1.568, 1.579, mean 1.551):

| | runs | mean |
|---|---|---|
| a quarter of the trials drawn as pairs of units behind on one ring, neither standing (PR 1475 §7.2) | 1.579, 1.562, 1.506 | 1.549 |
| the beat of the news (places since its last peak, the last particle's length) in the trials' pool | 1.585, 1.544, 1.549 | 1.559 |

Neither moved the mean or narrowed the spread (the pairs' guess, 0.02 under, missed; the beat's, within 0.02, held). The first
foundings are the same in every run (the locked ring at lap 1, then single rings of the unit one behind); the runs part where the
long products are drawn. The structures that read best hold the whole unit one behind joined with whole or nearly whole units two and
three behind. Both changes left the line, with the step paid once a pair and upkeep as a claim; `hnn live masks=STATE` stays, to
read the step and the stores at one structure.

## 9. The particles carry what level 0's eight octets miss (the premise read for level 1)

At a fixed structure (L0D's 16 contacts by command, founding off, lap 275; the spread there is 0.002), contacts given by command that
read the particles closed at the peaks of level 0's news (`L1P`; the particle named by the chain of its octets, as in §7):

| contacts added | held rows | the diet's news, laps 251-275 |
|---|---|---|
| none (control) | 1.502 | 1.215 |
| the last particle with the unit one behind; the last two particles with it | 1.485 | 1.194 |
| the open particle with the last particle; the open particle alone | 1.468 | 1.186 |
| all four | 1.458 | 1.180 |

Guesses (0.010, 0.015, 0.020 under) were each exceeded. Every slice is lower (all four: books 1.714 to 1.683, code 1.461 to 1.412,
logic 1.244 to 1.187, science 1.650 to 1.614, theory 1.582 to 1.547, web 1.600 to 1.564, wikidata 1.284 to 1.227), and the gain lands
at the places the row gives no earlier context for (1.785 to 1.731 nats, `copy_gap_L1P.txt`), where line L led. The particles, cut by
the level's own news and nobody's segmenter, are prose's rhythmic units in the sense of the Holonic Encoding record of September 11:
reusable constituents located by the stream. So the premise of level 1 holds: a face over particles has something to predict that
level 0 does not reach, and its row is what level 0 should read (PR 1475 §7.3).

## 10. Level 1's first form: its own face and receipt, its particle read by level 0 (L1E): built, no gain yet

Built (`crates/hnn/src/upper.rs`; the card's `upper_pass`, `upper_close`): level 1 over the particles level 0 closes, each named on
rings 5, 7, 9, 11 and 13 (45,045 names). Its face is level 0's law over its own stores, with contacts of orders 0, 1 and 2 over the
particles behind, given by command; at each closure it reads the particle that closed against what it had given (its receipt, its
step, its stores charged), then gives the open particle its released word, each ring's most likely site given the sites released
before it. Level 0 reads that word and the place in the open particle as one base source (`level::INTENT`), the decoder's input. No
covector crosses between the levels. The CPU tower and the card agree bit for bit on the check's stream: every place's news, both
levels' exponents and every written unit. The writer runs level 1 at every closure of what it writes.

[measured, `L1E`, at L0D's structure with the four particle contacts by command, lap 275; guess fixed at 05:29 UTC]

| | held rows | the diet's news | level 1's code a particle |
|---|---|---|---|
| E0, the structure alone | 1.462 | 1.180 | |
| E1, plus level 1 and three contacts reading its particle | 1.466 | 1.188 | 8.35 bits at lap 25, 7.39 at lap 275 |

Level 1 learns (its code a particle falls by a bit over the run, under the guess of 12) but level 0 reads nothing from its particle:
the held rows did not fall (guess 0.015) and her writes' kind moved within the panel's noise (books' windows kept 0.11 against 0.18,
code's 0.27 against 0.16; guess for books missed). At 7.4 bits a particle of about 3.2 octets, level 1's released word is right too
seldom to spell from, and with orders up to 2 it reaches no further back than level 0's own particle contacts. Its reach (orders past
the octets level 0 reads) and the row as an operand (PR 1475 §7.3) in place of one released word are the next forms. The machinery
stays: unused, level 1 holds no contacts and the level is as before.

## 11. The best structure's data curve (L0S)

L0D's 16 contacts and the four particle contacts by command, founding off, stores of `2^27`, 10,000 laps: 9.8 G octets of her diet,
36 times her line's, in 20.7 minutes. Guess (1.43 at lap 2750, 1.41 at lap 10000) beaten at both. Her held rows, no deposit:

| lap (G octets) | books | code | logic | science | theory | web | wikidata | all |
|---|---|---|---|---|---|---|---|---|
| 250 (0.25) | 1.683 | 1.424 | 1.187 | 1.628 | 1.542 | 1.567 | 1.227 | 1.462 |
| 1000 (0.98) | 1.652 | 1.375 | 1.144 | 1.574 | 1.515 | 1.525 | 1.166 | 1.418 |
| 2750 (2.7) | 1.645 | 1.360 | 1.142 | 1.558 | 1.507 | 1.492 | 1.149 | 1.403 |
| 10000 (9.8) | 1.637 | 1.353 | 1.134 | 1.553 | 1.493 | 1.483 | 1.119 | 1.392 |
| line L, step 74 | 1.603 | 1.191 | 0.986 | 1.499 | 1.351 | 1.435 | 1.141 | 1.314 |

The curve flattens as the stores fill: past lap 2750 it gains 0.011 in 7,250 laps. Wikidata reads under line L; books are 0.034
above it, code 0.162 and logic 0.148 above it (the slices whose places draw on context further back than a particle or two). Her
writes still keep their kind for a few places (books' windows 0.08 on average, code 0.32, images 0.81, sound 0.55): a level with no
held state.

**The card waited on the CPU.** At this structure a lap took 175 ms of which the card ran 60: the diet was cut on the same thread
between sections. Cut on its own thread two sections ahead, a lap takes 81 ms with the card running 62, and the code is unchanged
(lap 60's diet news 1.2390 against 1.2386).

## 12. Founding run long settles, on a poor structure (L0T)

Three runs of the merged law with founding (no structure by command), 2,750 laps each (2.7 G octets): her held rows 1.545, 1.546,
1.545 at lap 1000 and 1.529, 1.527, 1.527 at lap 2750, each run founding 33 contacts and resting 22, 12 standing at the end. Long, the
runs agree; they agree on a structure 0.13 worse than the best read tonight (L0D's by command with the particle contacts reads 1.403
at the same lap, §11). The structure they settle on is the locked ring with near units and a chain of products of the units one to
six behind (`L0T_T1.tsv`); resting by balance takes it to 12 contacts. Guess (a spread under 0.03, held) and its mean near 1.44
(missed). Founding is the part of the level that most limits it: the law that founds by measured saving over one lap keeps what
saves first and rests what saves little in its lap, and that is not the structure that reads best.

## 13. Names by their futures (L1F); the lock read against the square-root floor

Level 1's second form (PR 1480 section 7, item 1): a particle's name is located by deposition from what follows it. A future store,
keyed by the particle's spelling, is charged at each closure with the octet that opened the next particle (on rings 5, 7, 9, chained
as level 0's face is); the particle's name is the octet that store most often releases. Particles most often followed alike share a
name (at most 257 names). Level 1 runs over names; level 0 can read the last two names (`level::NAME1`, `NAME2`) and level 1's released
name (`INTENT`). The CPU tower and the card agree bit for bit with either naming (`hnn check futures=1`).

[measured, `L1F`, at L0D's structure with the four particle contacts by command, lap 275; guess fixed at 07:09 UTC]

| | held rows | the diet's news | level 1's code a name |
|---|---|---|---|
| F0, the structure (control) | 1.464 | 1.180 | |
| F2, plus level 1 by futures and three contacts reading the names behind | 1.462 | 1.186 | 4.46 bits |
| F1, as F2 plus three contacts reading level 1's released name | 1.459 | 1.193 | 4.45 bits |

Both guesses (0.010 and 0.015 under) missed: 0.002 and 0.005, at the edge of the spread of a fixed structure (0.002 to 0.004), and
the diet read while learning rose. A particle's most likely next octet is a summary level 0 already holds; the row itself, as the
operand, and a name located among standing rows by its whole row (the review's founding of names where a row lies outside them) are
what this naming leaves out. Both namings stay in the code (`futures=1`), level 1 unused by default.

**The lock read against the square-root floor** (the review's item 3; `lock_floor.py`): for each ring length, the places whose unit
equals the unit `n` behind against what independent phases give (`W p0`, `p0` the kind's own sum of squared octet shares), read as
`(A - W p0)^2 / (W p0 (1 - p0))`, with no threshold by number. The strongest ring as a share of its ceiling: images 0.285 (length
29, 82% agreeing), sound 0.210 (length 1, the wave's smoothness, then 2, 3 and 89), code 0.013 (lengths 1 to 6, indentation), dialogue
0.005 (392), prose and the rest under 0.004. It reads what the charge census read (§4), without its eight.

## 14. Without rest by balance (L0U); the late rise was the contacts' ids wrapping (§18)

Two runs of founding where a contact rests only when a better trial displaces it at capacity (`balance=0`), to lap 2750. Guess (at
most 1.48 at lap 2750, the runs within 0.005): missed. Held rows 1.517 and 1.503 at lap 1000, 1.505 and 1.493 at lap 2500, better than
L0T's eroding runs (1.530 at lap 2500), and then 1.703 and 1.531 at lap 2750. Both runs founded at lap 2738 (long products with the
locked ring, saving 98 and 140 in `2^-16` of a bit a place), and her diet's news rose lap after lap from then (one run
1.25 to 1.41 in twelve laps, the other 1.21 to 1.25), live as well as on the held rows.

*Corrected (§18):* the rise at lap 2738 is not a flood. Both runs had made 2^16 contacts by then, the ids wrapped, and the trials took
the ids of the base contact and the first contacts founded, sharing their sites and emptying them when they died. The reading that
follows, written before the wrap was found, stands only as the occasion of the room's charge, whose gain §15 measured on runs that
never wrapped. A contact founded on full stores floods them: each place makes it up to three new sites, each displacing the site of least charge in
its window, so every other contact loses sites it had read. Its saving was measured over one lap on its own trial sites and never
charged for the room it takes from the rest; rest by balance (L0T) hides the flood by resting such contacts and with them good ones.
The room's price is measured (L0B: a quarter of the room costs 0.072 nats, about 0.036 a halving), so a contact that takes a share `f`
of the slots costs the face about `0.05 f` nats a place. Founding owes that charge: a part kept by its saving over its upkeep, the
upkeep here the room its sites hold.

## 15. Founding charged for the room a contact holds (L0P, L0V)

**The room's price at a fixed structure** (`L0P`; L0D's contacts and the particle contacts by command, lap 275, where runs agree to
0.004): stores of `2^27`, `2^26` and `2^25` slots a ring read her held rows at 1.464, 1.476 and 1.503 and her diet at 1.180, 1.204 and
1.239. A halving of the stores costs the held rows 0.012 nats and the diet 0.024 (L0B's 0.072 a quarter came from founding runs, inside
founding's spread; guesses 0.020 and 0.045 missed on the low side). On the diet, which founding measures its savings on, a share `f`
of the slots costs about `0.035 log2(1 / (1 - f))`, about `0.050 f`, bits a place.

**Founding with that charge** (`L0V`): each lap a census counts the slots each contact holds over every ring's store (card and CPU
agree); a contact's upkeep is its share of the slots at the room's price. A trial founds where its saving passes its upkeep, and a
standing contact rests where its saving left out falls under it. Two runs from nothing to lap 2750:

| | lap 1000 | lap 2500 | lap 2750 | standing at the end |
|---|---|---|---|---|
| founding without the charge, rest by balance (L0T, three runs) | 1.545 | 1.530 | 1.528 | 12 |
| founding without rest by balance (L0U, two runs) | 1.517, 1.503 | 1.505, 1.493 | 1.703, 1.531 (a flood) | 37, 39 |
| founding charged for room (L0V, two runs) | 1.474, 1.478 | 1.459, 1.470 | 1.457, 1.463 | 14, 17 |

Guess: at most 1.48 at lap 2750 (held), the runs within 0.005 (missed by 0.001), no rise after a late founding (held: the held rows
fall to the end in both runs, her diet's news 1.154 and 1.159 over laps 2700 to 2750). Founding by saving over upkeep, the theory's own
rule, takes the level 0.07 under founding without it and within 0.06 of the best structure read tonight (1.403 at lap 2750 with the
particle contacts by command, which these runs do not draw). It is the law as merged, with the price a measured number owed as the
stores' own state.

## 16. Under the charge, the particles in the trials' pool still pull founding to the open particle (L0W)

Founding charged for room with the particles in the trials' pool (`particles=1`: the last particle one draw in eight, the one before
it and the open one one in sixteen each). Guess (at most 1.43 at lap 2750, the runs within 0.01): missed. Held rows 1.526 and 1.551 at
lap 2750 against the law's 1.457 and 1.463 without them; 87 and 74 founded, 70 and 58 rested. Both runs stand on the open particle and
its products with the unit one behind, and none holds a product of the units two and three behind whole: as without the charge (§7),
the first winner leads every later draw, and the charge only makes the churn costlier. The particles help when the structure holds
them beside the long products (§9, §11); founding's draw does not reach that structure. What founding lacks is a draw located where the
face cannot bridge (the tension of THE_LEVEL's founding line, not built) or one that covers the products of base sources (PR 1475
§7.2) under the charge. The switch stays off. *(Read against the law's own scatter, the held rows of these runs are not shown worse: §19.)*

## 17. An even draw does not mend founding (L0X)

Trials that extend every standing contact alike (`even=1`), not the best saving most often, one run each to lap 2750 under the room's
charge. Guesses missed: without the particles in the pool (within 0.01 of the law's 1.457 and 1.463), 1.513; with them (at most 1.44),
1.514 (the ranked draw with them: 1.526 and 1.551). The even draw spends its trials on contacts that save little and reaches neither the
law's structure nor the particles' best. The ranked draw stays. Founding's draw is the level's open part: the structure that reads best
(L0D's founded contacts with the particle contacts beside them, by command: 1.403 at lap 2750) is not one any draw read tonight
reaches from nothing. *(Both runs lie inside the law's own scatter: §19.)*

## 18. The law to 9.8 G octets, and the contacts' ids that wrapped (L0Y)

The law as merged (founding charged for room, the ranked draw) from nothing to lap 10000, her held rows every 250 laps (`L0Y.tsv`).
Guess (1.43 at lap 10000): missed, and the run does not read the law. Her held rows fell to 1.483 at lap 2750 (the two L0V runs:
1.457 and 1.463) and to 1.478 at lap 3750, then jumped to 1.540 at lap 4000, fell again to 1.465 at lap 8750, and jumped to 1.560 at
lap 9000 (1.502 at the end, 10 contacts standing, 72 founded and 63 rested). Each jump follows a cascade of rests by balance at laps
3808 to 3821 and 8912 to 8955, of contacts that had stood for thousands of laps, each with a saving far under nothing in its lap (the
first locked-ring products: -305, -938, -930; at lap 8919, -1790).

The cascade is a defect of the code, not of the law. A contact's id is 16 bits; it keys the contact's sites and names them for the
purge. The ids were handed out in turn and wrapped past 2^16 contacts made (trials included) with no check for the living contacts,
so the 65,536th contact took the base contact's id, the next ones the first contacts founded: each such trial deposited sites under a
standing contact's id and, when it failed, its purge emptied the standing contact's sites. The rests follow the founding order
exactly (the contacts founded at laps 3, 5 and 9 rest at laps 3808, 3812 and 3819), and the saved counters agree: L0Y made 65,536
contacts by lap 3808, 131,072 by lap 8919, and 142,649 at the end. The same wrap is the late rise of L0U (§14; both runs past 2^16 at
lap 2738, their saved counters at 491). The other founding runs never reached it at lap 2750 (L0T 40,000 to 40,611 contacts made, L0V
44,679 and 48,867, L0W 65,249 and 63,570, L0X 44,525 and 64,594), so §12, §15, §16 and §17 stand.

A contact now never takes an id a living contact holds (`Level::add`, with a test). Before its first wrap L0Y read the law to lap 3750
(1.478), and between the wraps it kept falling (1.465 at lap 8750); the law's long run is read again with the fix.

## 19. A draw located by tension, and the law's own scatter (L0Z, L0Y2)

Trials that extend a standing contact in proportion to the tension its locus leaves unbridged (each place's news credited to the
deepest standing contact with a site there; `located=1`, the CPU and the card agreeing bit for bit), one run each to lap 2750 under
the room's charge. Guesses missed: without the particles in the pool (at most 1.45) 1.515, founding done by lap 78 on 18 contacts;
with them (at most 1.43) 1.525, standing on the open particle's products as L0W did. The located draw leaves the code.

The law itself, run again to lap 10000 with the ids fixed (L0Y2, the panel written every 250 laps), read 1.541 at lap 2750 and 1.540
at lap 10000 (guess: at most 1.46, missed; `L0Y2.tsv`): its last founding was at lap 11, and 14 contacts stood at lap 2750. The same law has now read, at lap 2750:

| run | binary | held rows at lap 1000 | at lap 2750 | founded, rested |
|---|---|---|---|---|
| L0V V1 | the charge's merge | 1.474 | 1.457 | 33, 20 |
| L0V V2 | the charge's merge | 1.478 | 1.463 | 42, 26 |
| L0Y | the even draw's merge | 1.500 | 1.483 | 36, 21 |
| L0Y2 | the ids fixed | 1.550 | 1.541 | 34, 21 |

Every binary runs the same law; the trials drawn differ between them (the even draw's merge took the locked ring's one draw in
eight from a different residue of the same word), and between two runs of one binary the card's order of deposits differs. Founding
settles in its first laps on whichever contacts won them and keeps them (the last founding of L0V V1 at lap 232, of L0Y2 at lap 11,
of L0T at lap 11; after it no trial measured over one lap from empty sites saves more than its upkeep against contacts whose sites
have filled): its outcome scatters by 0.08 over runs of one law. L0V's
two runs agreed by chance near the low end. §16 and §17 compared one or two runs of a draw with them, and every draw read tonight
(even: 1.513, 1.514; the particles in the pool: 1.526, 1.551, 1.525; located: 1.515) lies inside the law's scatter: none is shown
better or worse than the ranked draw. The founding runs without the charge (L0T) agreed to 0.003 over three runs of one binary.
What the law lacks is not a better draw but decisions that do not hang on the lap's accidents.

## 20. Founding and rest by the contact's balance (L0Q)

A contact's balance is a store of its laps' net readings `r = saving - upkeep`: their number `n`, sum `S` and sum of squares `Q`,
halved together when `n` reaches the stores' fill, as a site's counts are. Its mean stands past its standard error exactly when
`S^2 > Q` (`(S/n)^2 > (Q - S^2/n) / (n (n-1))` reduces to it: the readings' cross terms are positive), so the balance decides only
where it stands clear of its own spread, with no tolerance handed in: a trial founds where it clears above nothing and dies where it
clears below, else stays a trial with its sites; of the standing contacts clear below nothing, the one of lowest mean rests, one a lap
(a saving left out is read with every other contact standing). A trial's first lap never decides (`S^2 = Q`). Three runs by balance
(`by_balance=1`, diet seeds 1, 2, 3) beside two more runs of the law (seeds 2, 3), to lap 2750:

| | held rows at lap 1000 | at lap 2750 | standing, founded, rested at lap 2750 | foundings after lap 1000 |
|---|---|---|---|---|
| by balance, seed 1 | 1.458 | 1.442 | 28, 63, 36 | 11 |
| by balance, seed 2 | 1.440 | 1.414 | 30, 73, 44 | 16 |
| by balance, seed 3 | 1.456 | 1.427 | 29, 70, 42 | 14 |
| the law, seed 2 | 1.567 | 1.550 | 16, 37, 22 | |
| the law, seed 3 | 1.513 | 1.494 | 14, 93, 80 | |
| the law's six runs (§19 and these) | | 1.457 to 1.550, mean 1.498 | | |
| the best structure by command (L0S) | 1.418 | 1.403 | 20 by command | |

Guess (the three within 0.02, their mean at most 1.47, the law's six spread over 0.05): the spread missed (0.028), the mean held
(1.428), the law spread 0.093. Every run by balance reads under every run of the law, by 0.070 at the means, and the spread falls
by a factor of three. Founding is a step of every lap again: trials found over 5 to 13 laps and contacts rest over 100 to 200 until the
run's end, and the runs stand on 28 to 30 contacts where the law's settled on 13 to 17. The second run reads within 0.011 of the
structure given by command, and under it on logic (1.129 against 1.142); the gap left is in books, web and theory (0.015 to 0.023)
and is not yet over the scatter. Founding by balance is the law (`by_balance=0` reads the first form); its run to lap 10000 and the
particles in its pool are read next.

## 21. By balance to 9.8 G octets; the particles in its pool (L0M, L0N)

**Her writes at lap 10000** (L0M, by balance, the persistence panel, 256 octets each; private rows, read here by what they keep).
Of the eight text rows, the writes run 5 to 160 characters before their first octet that is no text (books 29, web 120, science 27,
theory 160, logic 55, code 9, wikidata 29, acts 5), and past it they alternate runs of such octets with runs of words. Before it they keep
the prompt's register: the web row continues an address into a repository path, the logic row a Lean module path
(`s.Foundation.…`), the code row the closing of a licence string and its next comment line, the theory row a run of words in the
guides' manner; the raster and sound rows write their own kind throughout. A drawn octet of another kind is where a write leaves its
prompt: the contexts after it are ones the stores hold from raster and sound passages, and level 0 holds no state slower than its
eight octets and its delay rings that keeps the passage's kind.

**The held rows** (guess: at most 1.395 at lap 10000, founding at work past lap 5000): 1.418 at lap 2750, 1.417 at 5000, 1.413 at
10000 (`L0M.tsv`); the guess missed on the reading and held on founding (117 founded, 90 rested, 28 standing at the end; long
products found over 5 to 13 laps and rest after 150 to 250). The curve is flat past lap 2000 within its read-to-read scatter of 0.005,
where the structure given by command (L0S, no upkeep) kept falling to 1.392. By the row's own context (`copy_gap_10000.txt`, beside
line L's step 74): founding by balance reads better than the structure by command where the row holds a run of 4 to 16 octets and the
next one is new (2.91 against 3.09 nats), worse at copies of runs of 8 octets and more (0.35 against 0.27; 16 and more, 0.20 against
0.13), and 0.02 worse at places with no earlier run, which hold half of what is left to line L (1.669 against 1.648 and line L's
1.598).

**The particles in the pool** (`by_balance=1 particles=1`, seeds 1 and 2; guess at most 1.41 at lap 2750): 1.431 and 1.442 (seed for
seed against 1.442 and 1.414 without them): missed, inside the scatter. The particle contacts found in the first laps and stand to
the end; they do not add to what founding by balance finds without them. The switch stays off.

## 22. Where her writes leave their prompt: the face's tail at plain text

Two reads of §21's finding, at L0M's state (lap 10000).

**A slow mode of the stream carries nothing past its sparsity** (`slow_mode.py`, `slow_mode.txt`; a ruler on 4 M places of her diet
cut as the live run cuts it). Each ring's residue of most charge in a count of the octets behind that fades by 1/512 a place, a word
on the level's own rings, added to the last one to four octets as context: held-out code rises in every text slice at every depth
(all slices, 2.29 to 2.41 nats at four octets back; each context drawn toward its parent with weight 4). Not built.

**The face gives octets that never come at plain text a share of its mass** (`hnn observe STATE HELD tail=1`, the face over all 256
octets at every place of her held rows on the CPU, `tail_L0M.txt`; the code it reads agrees with the card's to 0.017 a slice):

| slice | code | mass past 0x7F | their share | control mass | at plain places: mass past 0x7F | control mass |
|---|---|---|---|---|---|---|
| books | 1.671 | 0.016 | 0.008 | 0.002 | 0.009 | 0.002 |
| code | 1.382 | 0.015 | 0.001 | 0.004 | 0.012 | 0.003 |
| logic | 1.140 | 0.031 | 0.025 | 0.002 | 0.009 | 0.001 |
| science | 1.572 | 0.019 | 0.006 | 0.003 | 0.013 | 0.003 |
| theory | 1.524 | 0.017 | 0.007 | 0.003 | 0.008 | 0.002 |
| web | 1.521 | 0.013 | 0.002 | 0.002 | 0.010 | 0.002 |
| wikidata | 1.151 | 0.160 | 0.156 | 0.004 | 0.014 | 0.003 |

A plain place is one whose own octet and the eight behind it are printable text, tab, newline or return (72 to 96 percent of a text
slice's places), and the face gives octets past 0x7F and control octets 1.0 to 1.7 percent of its mass there. *(Corrected in §25: by
that definition none comes at a plain place, but after eight plain octets one truly comes 0.01 to 1.1 percent of the time by slice;
the face over-gives it three to a hundred times in most slices, not without limit.)* Over
the code slice it gives octets past 0x7F twenty times their share. A write of 256 octets that draws from this face meets about three
or four such draws in a text row, and the first one is where §21's writes leave their prompt (5 to 160 characters in). The face is
miscalibrated in its tail, not short of context: the next step is to read which ring and which contacts carry that mass, and the law
of the face's floor that removes it, judged by the writes on the panel.

## 23. The face's own exponent, read by the place's reach (RCH, RCA)

**The premise** (`hnn observe STATE HELD tail=1`, its `TAIL_REACH` table at L0M's state). A place's reach on a ring is the number of
sources the deepest standing contact with a site there reads. 78 percent of plain places reach 16; there the face gives octets that
never come 0.5 percent of its mass. At the 22 percent that reach 14 or less it gives them 2 to 50 percent, and those places carry
about 70 percent of the tail. Every exponent scaled by 3/2 lowers the code at reaches 4 to 11 (by 0.05 to 0.25 nats) and raises it at
12 and over: the face is too unsure where only shallow contacts hold the place, and its exponents are fitted to the deep places that
are most of the stream.

**The law.** The face takes one more exponent on each ring, read by the place's reach, `z(r) = F_k(a) sum_s w_s,b ell_s(r)`. It is
stepped as the contacts' are, its receipt moment `sum_r t(r) sum_s w_s,b ell_s(r)`, and each contact's step carries the factor `F_k(a)`
(`Level::face_w`; the card's arrays carry it past the contacts' exponents). The CPU and the card agree bit for bit with it, without
it, and with one such exponent a ring not read by reach.

**The arms**, at L0M's structure by command (28 contacts, founding off), from empty stores to lap 275, diet seeds 1 and 2; held rows
at lap 275, her diet's news over laps 251 to 275:

| | seed 1: held | diet | seed 2: held | diet |
|---|---|---|---|---|
| without (`by_reach=0`) | 1.468 | 1.164 | 1.456 | 1.162 |
| one exponent a ring, not by reach (`by_reach=2`) | 1.468 | 1.137 | 1.459 | 1.136 |
| by reach (`by_reach=1`) | 1.440 | 1.125 | 1.431 | 1.123 |

Guesses. RCH: at least 0.005 under the controls, which would agree within 0.004, held: 0.028 and 0.025 under, every slice, though
the seeds spread the controls by 0.012. RCH, at least 30 percent less mass on foreign octets at plain places: missed, unchanged
(1.0 to 1.4 percent; `tail_RCH_C1.txt`, `tail_RCH_R1.txt`). RCA, one exponent a ring within 0.005 of the reach arms: missed. It
reads with the controls on the held rows and between them on the diet. The reach carries the held gain; the face's scale alone, which
it learns near 0.2 a ring, only makes the stream's own news cheaper.

The exponents it learns lie at 0.2 to 0.4 at every reach it meets. The contacts' exponents grow to carry the scale (their mean size
2.6 times the control's), and the gain is in how `F` differs between reaches. The text writes run 5 to 255 characters before their first foreign octet in both arms (medians 39
and 97 without, 59 and 60 with, on eight rows each): the tail at plain text is still the writes' way out. The exponent by reach is the
law (`by_reach=0` reads without it).

## 24. The law from nothing with the exponent by reach (L0K2); the tail sits in the word's untried branches

**Her writes at lap 2750** (seed 2, the persistence panel). The text rows run 12 to 254 characters before their first foreign
octet (seed 1: 18 to 256, two rows none in 256). They keep the prompt's register for longer than before, in runs of English words
and of code: the books row writes a clause of words and the web row a block of code. The logic row continues the Lean module path
and writes a `/-- [proved-…` doc comment and a typed binder `(z : ℝ → ℝ :`. The raster and sound rows keep their kind.

**The held rows** (guess: each run at least 0.015 under its seed's run by balance without the exponent, 1.442 and 1.414): 1.399
and 1.392 at lap 2750 (`L0K2_K1.tsv`, `L0K2_K2.tsv`), held. Both runs stand at the capacity of 40 contacts (149 and 120 founded, 110
and 81 rested), and both read under the best structure given by command at the same lap (1.403). The second equals that structure's
reading at lap 10000 (1.392): founding by balance with the face's exponent by reach reaches in 2.7 G octets what the structure by
command took 9.8 G to read. By slice (seed 2) against line L's step 74: books 1.640 (1.603), code 1.338 (1.191), logic 1.116 (0.986),
science 1.554 (1.499), theory 1.500 (1.351), web 1.494 (1.435), wikidata 1.134 (1.141).

**Where the tail sits** (`tail_L0K2_K2.txt`). At plain places this state gives octets that never come there 0.8 to 1.1 percent of its
mass. Of that, 0.10 to 0.12 percent lies in the arrived octet's own class of the first two rings (the octets that share its residues
on 5 and 7, which the last ring separates); the rest, near nine tenths, lies in classes that did not arrive. The code reads the last
ring's face only under the class that arrived, so its face under every other class at that place is never compared with anything,
and a write that draws such a class draws its last digit from that untried face. On rings 5, 7 and 9 every class of the first two
holds two to four plain octets and three to five of the others, so nothing earlier in the word tells text from the rest. A word that
releases a leading digit of the octet's magnitude before the residues would carry that decision on a ring the code reads at every
place; it is the next construction.

## 25. A leading digit in the octet's word does not take the tail away (L0W2); the tail read against what truly comes

**What truly comes** (`foreign_after_plain.py`, `foreign_after_plain.txt`). §22 to §24 read the face's mass on octets that are no
text at places whose own octet and the eight behind are plain, where by that definition none comes. Read instead after eight plain
octets, whatever comes next, such an octet comes 0.01 percent of the time in code, 0.08 in web, 0.2 to 0.3 in science, theory and
books, 0.6 in logic and 1.1 in wikidata (UTF-8 in prose, Lean's symbols, names in other scripts). The face at L0K2's state gives them
0.8 to 1.1 percent: a hundred times their share in code, ten in web, three to five in books, science and theory, one and a half in
logic, and about their share in wikidata. The writes' way out is the face's excess in the slices whose text is plain.

**The arm** (guess fixed before: held rows within 0.01 of L0K2 seed for seed, the face's mass on such octets at most 0.3 percent in
every text slice, the text writes' median run at least 128 characters). The octet's word became its leading digit (`octet / 32`, its
eighth of the alphabet) and then its residues on 5 and 7, so that the face decides text against the rest on a ring the code
compares at every place. It was bit for bit on the CPU and the card. From nothing under the full law, to lap 2750:

| seed | old word (L0K2) | leading digit (L0W2) |
|---|---|---|
| 1 | 1.3987 | 1.3965 |
| 2 | 1.3921 | 1.4072 |

The held rows are within 0.01 on seed 1 and 0.015 worse on seed 2. The mass on octets that are no text at plain places rose, to 1.1 to
1.6 percent (`tail_L0W2_W1.txt`). Almost none of it now lies at the last ring (0.03 percent), so it moved to the leading digit itself,
which the code compares at every place and still leaves too sure of the other kinds. The writes at lap 1000 ran 4 to 252 characters
before their first such octet, no longer than the old word's. Guesses missed. The word goes back to residues on 5, 7 and 9 (the arm's
code is the commit before its revert).

The arm also shows that the excess is not a matter of which digit decides kind: a ring compared at every place still gives octets
of the other kinds a percent where they come a hundredth of that. Every contact's site gives every residue a floor of one eighth of a
count (`8 c + 1`), and a product of sites whose exponents sit under one keeps that floor's share where only a few contacts hold the
place. The next construction reads the floor itself.

## 26. The residues the deepest contact has not met (a premise read)

`hnn observe STATE HELD tail=1` now also reads, on each ring along the arrived octet's word, whether the arrived residue is one the
deepest standing contact with a site there has never met, beside the face's mass on all such residues (`Level::novelty`,
`novel_L0M.txt`, at L0M's state, every place of her held rows):

| ring | arrivals the deepest contact had not met | the face's mass on what it had not met |
|---|---|---|
| 5 | 0.038 | 0.048 |
| 7 | 0.031 | 0.048 |
| 9 | 0.008 | 0.017 |

The face gives the residues its deepest evidence has not met 1.3, 1.5 and 2.2 times as much as they arrive. An exponent of its own
on them, by ring and reach, would be learned where every place compares it. But the miss it would mend is worth about a
thousandth of a nat a ring, and it is far from the three to a hundred times by which the face over-gives the other kinds after plain
text (§25). That excess sits in the face's softness as a whole: its exponent by reach settles near 0.3 at every reach (§23). The reading
(`agent-inferred`, not yet measured apart) is that contacts reading nested contexts count the same evidence again, and the step
shrinks their sum to stay calibrated on the octets that come; with that sum soft, the floor of every site keeps about a percent on
what never comes. The face's law takes each contact's evidence whole, beside the contacts it contains. The next construction of the
face reads each contact only by what it adds over the contact it extends, its ratio taken against that contact's face.

## 27. Each contact read by what it adds over the contact it extends (GAN)

**Her writes at lap 275** (seed 2, L0M's structure by command, the persistence panel). The text rows run 43 to 256 characters
before their first octet that is no text (three of them reach 256), against 12 to 256 without (seed 1: 23 to 256 against 11 to 224).
The web row writes an address and then a Java test (`@Test(new CustomEventHandler…`), the code row a comment line and a call
(`the Login("h;`), the science and books rows runs of words, the logic row the Lean module path, and the wikidata row a shell
command and then a numbered list.

**The law.** A contact's reference is the deepest standing contact whose sources are a proper part of its own (the contact it
extends; the contact of no sources has none). Its term in the face is `w_c,b (ell_c(r) - ell_ref(c)(r))` where its reference holds
the place, else its whole ratio, and its step reads the same difference (`Level::references`, `Level::by_gain`). Before it the face
counted the evidence of every contact a contact contains once for each contact that contains it. On a chain of nested contacts
with exponents of one the terms telescope to the deepest contact's own ratio; with the exponents the step learns, each contact
weighs what it adds. On the card a lane takes its reference's ratios from the lane that holds them. The CPU and the card agree bit
for bit with it and without it; the writer's kernel was bounded to the section's 768 threads, where its registers had run out.

**The arms** (guess: held rows at least 0.01 under the controls seed for seed, the face's mass on octets that are no text at plain
places at least 30 percent lower, its exponents by reach nearer one). L0M's structure by command, from empty stores to lap 275:

| | seed 1: held | diet | seed 2: held | diet | plain places, mass on no text (seed 1) |
|---|---|---|---|---|---|
| each contact whole | 1.437 | 1.125 | 1.430 | 1.123 | 0.95 to 1.35 percent |
| by what it adds | 1.386 | 1.110 | 1.382 | 1.108 | 0.47 to 0.75 percent |

The held rows fall by 0.052 and 0.048, every slice by 0.026 (wikidata) to 0.061 (`GAN_*.tsv`), and both runs read at lap 275
under what the structure by command read at lap 10000 without it (1.392). The mass on octets that are no text at
plain places halves in every slice (`tail_GAN_C1.txt`, `tail_GAN_G1.txt`). The face's mass on the residues its deepest contact has
not met now matches their arrivals (8.0 against 8.4 percent on the first ring; whole, 9.2). Two guesses held; the third missed, since
the exponents by reach still settle at 0.2 to 0.4. It is the law (`by_gain=0` reads each contact whole). A state saved before it
says nothing of it and is read whole.

## 28. The law from nothing, each contact by what it adds (L0J)

**Her writes at lap 2750** (seed 2, the persistence panel). The text rows run 164 to 256 characters before their first octet that is
no text, and four of the eight reach 256 (seed 1: 0 to 256, four at 256). They are runs of words and code mixed across the slices,
with Lean's own syntax among them: the books row writes `(G : Matrix n n ℂ) (ω : ℂ)` and `{p : ℝ[X]} (hp : 0 ≤ n)`, the wikidata
row `∑ i, c i • (1 : Matrix (Fin 2) ℝ)`, the logic row the module path `Holonics.Foundation…`, and the web row a DOI and then a
block of Python. The sound row now leaves its own kind after 74 and 114 characters and writes text, and the raster row once after 152
(the other run keeps it to 256), which no earlier panel showed: the leak now also runs the other way.

**The held rows** (guess: each run at least 0.02 under its seed's L0K2 run, 1.399 and 1.392): 1.3385 and 1.3541 at lap 2750
(`L0J_J1.tsv`, `L0J_J2.tsv`), held; founding at the capacity of 40 contacts (87 and 80 founded, 48 and 41 rested). By slice (seed 1)
against line L's step 74: books 1.594 (1.603), code 1.267 (1.191), logic 1.078 (0.986), science 1.486 (1.499), theory 1.457
(1.351), web 1.429 (1.435), wikidata 1.091 (1.141). Level 0 alone, from nothing on 2.7 G octets of her diet, reads under line L on
books, science, web and wikidata; what is left (0.025 on the whole) is code, logic and theory, the slices whose places draw on
context further back than a particle or two.

## 29. The law to 9.8 G octets stops founding at its capacity (L0L)

**Her writes at lap 10000** (seed 1, the persistence panel). Six of the eight text rows run 100 to 256 characters before their first
octet that is no text (books and theory reach 256; web 21, code 70). The wikidata row writes a typed Lean binder
`(q : ContDiff ℝ 1 (f : ℝ → ℝ → …` and repeats `ℝ →` to the end of its window, a loop the face does not leave; the acts row writes
`(nu : ℝ) :` among code; the logic row `noncomputable section` and a doc comment's close `-/`. The sound and raster rows write their
own kind for 182 and 230 characters and then text.

**The held rows** (guess: at most 1.32 at lap 10000, still falling past lap 5000): 1.3448 at lap 2750, 1.3389 at 5000, 1.3367 at
10000 (`L0L.tsv`): missed. The curve falls 0.006 from lap 2750 to 5000 and 0.002 from 5000 to 10000, inside its read-to-read
scatter. Founding stands at its capacity of 40 contacts from lap 11 on and founds six contacts after lap 5000, each in place of a
weaker one (84 in all, 45 rested). At capacity a trial must out-mean the weakest standing contact's balance. The 40 is not a law:
with the trials' 24 it fills the card section's 64 contacts. The structure given by command, with 20 contacts and no upkeep, kept falling to lap 10000 (§11). What
binds the level past 3 G octets is the number of contacts it can hold, set by the section's width, not by the room's charge, which
the theory's founding asks for (a part kept by its saving over its upkeep). The next construction widens the section so that the
charge alone bounds the structure.

## 30. More standing room does not lower the code (L0CA)

The law as merged with 8 places for trials in a lap's pool in place of 24, so the standing contacts may fill 56 of the section's 64
(`trials=8`, an arm's switch, taken out after it), from nothing to lap 2750, seeds 1 and 2. Guess: more than 40 standing by lap 1000,
and each run at least 0.01 under its seed's L0J run. The level stood at 53 to 56 contacts from lap 1000 on (107 and 111 founded);
the held rows read 1.3700 and 1.3517 against L0J's 1.3385 and 1.3541 (`L0CA_*.tsv`). The first guess held and the second missed:
seed 1 is 0.031 worse and seed 2 0.002 better. More contacts share the same stores, each charged for the room it takes, and a third
as many trials explore a third as fast. The contacts' number is not what flattens the long curve. The reading (`agent-inferred`, its fill not yet read lap by lap) is
that the room is: once the stores of `2^27` slots a ring are full, a site is kept only as long as no newcomer displaces it. What the level keeps when
its room is full, the stores' own upkeep, is the open law (THE_LEVEL, "upkeep is displacement, and the room binds").

## 31. The stores are as full as they get by lap 300 (FIL)

Each lap now prints the share of the stores' slots the living contacts hold (`fill`). The law as merged ran from nothing to lap 4000,
seed 1 (`FIL.tsv`). Guess: the fill passes 0.9 before lap 2000, and the held rows' fall slows where it does. The fill rose to 0.26
at lap 50, 0.60 at lap 150 and 0.78 at lap 300, and stood between 0.77 and 0.80 from then to lap 4000. The rest of the slots are,
by reading (`agent-inferred`, not counted), the sites emptied when trials die and contacts rest, before newcomers reach them. Meanwhile the held rows fell from 1.448 at lap 250 to
1.362 at lap 1000 and 1.334 at lap 4000. Missed: the stores fill by lap 300, and the level learns ten times as long after on full
stores, by the counts of the sites it keeps and by the newcomers that displace the sites of least charge. That §30 named the room
as what flattens the curve past lap 4000 is not borne out by when it fills. What the level keeps on full stores is still the open
law, read now by its effect over laps, not by its fill.

## 32. On the worlds level 0 composes nothing: a move has no first place (WLD)

Sections 18 to 31 judged level 0 by its code on her held rows and by its text writes; none read whether it composes. The terrain's
panel (96 held rows, the six kinds of November 21) written from L0L's state at lap 10000 reads 0 of 96: its diet held no worlds.

**The worlds as a slice of her store** (`tools/world_store.py`, a terrain: its truth is the authored routines of
`tools/terrain_panel.py` and `tools/unfold_world.py`). Its documents are runs of records of one kind: the terrain's six kinds, and the
unfolded product, quotient, sum and difference and the worked product, with no held expression. Its panel (`panel`) holds 16 held
questions of each unfolded kind after three unheld records. Its score (`score`) reads whole chains and the line at which a chain
first differs. `hnn live … world=8` reads the slice as 8 of the diet's 100. `hnn write` read with 32 warps and failed at every
launch since the section's kernels were bounded; it reads with 24 now.

**Her writes at lap 2750** (the law as merged, the worlds at 8, from nothing, seed 1, `WLD.tsv`, `scores_WLD.txt`): 1 of the 176
held rows is whole (a product). Every other terrain kind reads 0 of 16, and every unfolded kind 0 of 16 with each chain wrong at its
first line. The items that stand at the reference's place: close 47 of 83, reverse 13 of 84, copy 4 of 71. For example,
`copy 0 6 9 = ` is answered `594`, `reverse 0 1 9 4 = ` by a new line and `83 * 8 = 24`, `{ [ [ [ [ = ` by `] ] ] ]`, and
`64049 * 4 = ` by `36` and `36 + 0 + 0 354`, the head's first product without its state line. Lap 1000 reads the same. Guess
(copy at least 8 of 16, reverse at most 2, sum, product and close at most 4, each unfolded kind at most 2 with the chains breaking
at the first line whose new digit is the head's meeting): the bounds held and copy missed; the chains break before the first line.

She writes each world's surface, its lines, its ` = `, its carries' places and its brackets, and makes no move with it. A copy
needs the delay ring of the record's period, which holds no charge until one symbol has matched, so its first place is drawn from
the context's habit. The head's operands stand 10 to 18 places back, past the eight units the contacts read. Line L met the same
first place (the record of December 2, §11.11 and §11.12: a move begins at a boundary).

**Nested evidence, read against the formal thread's theorems** (`HNN.NestedEvidence`, PR 1524; `hnn observe STATE HELD tail=1`,
`JOINTS`, `joints_L0L.txt`). At every place of her held rows the face's coefficients under `by_gain` differ from the counting
numbers, which count each region's evidence once. They differ by 19.7 summed over the contacts holding the place, and the most
contacts holding the place on one reference average 2.8. One reference a contact is far from counting the level's 40 contacts once.

## 33. The medium's first reads: which rings her stream answers, and how often a contact's evidence is counted

Two of the four reads the medium's page names ("Level 0's medium", Claude Doc of December 5; the formal thread's record "A ring's
medium read locally", PR 1527). Receipts: `receipts/2026-12-05_medium_reads/`.

**Which rings her stream answers** (`ring_answers.py`, `ring_answers.txt`; 1 M octets a slice of passages cut as the live run cuts
them). A ring of `n` sites carried one site a tick presents what arrived `n` ticks before. Its match with the stream is its gain on
the modes `n` shares with the stream's periods. Beside each slice's floor, the match its octets' frequencies give with no period:

| slice | floor | rings answering most (sites: match) |
|---|---|---|
| raster | 0.612 | 29: 0.821, 58: 0.767, 87: 0.720 (a row of 29 octets and its multiples) |
| wave | 0.077 | 1: 0.624, 2: 0.522, 3: 0.471, falling smoothly (a slow signal, no period up to 128) |
| world | 0.144 | 2: 0.291, 4: 0.251, 12: 0.232, 14: 0.229 (the space between tokens, the records' lengths) |
| code | 0.067 | 1: 0.177 to 8: 0.114, falling (runs of one octet: indentation) |
| wikidata | 0.034 | 6: 0.070, then 41 to 58 at 0.065 (a line that repeats a name) |
| books, science, theory, web, logic | 0.053 to 0.066 | 4 and 9 at most 0.016 above the floor |

The structured kinds answer fixed rings, and prose answers none. Its units have no fixed length, so no ring carried one site a tick
shares a mode with it. A ring that answers prose must be moved by the units themselves, which is the medium's located drive.

**How often a contact's evidence is counted** (`Level::multiplicity`, `observe tail=1`, `MULTIPLICITY`, `joints_L0L.txt`; L0L's state
at lap 10000, every place of her held rows). A place is held by 35.4 contacts on average. Each one's evidence is counted 2.17 times:
once, plus once for every contact above it whose reference does not contain it. It has 0.49 siblings on its reference. The
calibrating exponent of the formal thread's theorem is 1/2.17 = 0.46. The learned exponents are softer than that: the face's
exponent by reach stands near 0.36 at the reaches most places take, and the standing contacts' exponents average 0.52, a product
near 0.19. The multiplicity accounts for half the softness and leaves the rest unread.

## 34. Transport in place of loss double counts: a child's halving loses resolution, not charge (TRN)

The formal thread's `HNN/CrossingsAndFolds` (PR 1531) holds that nothing leaks to nothing: a site that gives up `l` of its charge `c`
keeps `c - l` and its parent gains `l`. `transport=1` puts that in place of the fill's loss (`Level::transport`, `Sites::deposit_released`,
`add_capped`, `take`; the card's `deposit_released`, `add_capped`, `take_counts`, `make_slot_open`, bit for bit with the CPU by
`hnn check transport=1`; `transport_keeps_the_charge`). A fill's release (each count's `c - c/2`) passes to the site of the contact it
extends at the same place, held under that site's fill, and a site founded where its extended contact holds the place is seeded with
an eighth of that site's counts, taken from it. Each lap prints its flow (`TRACE … flow=`: deposited, passed up, released with no
site above, refused by a full site above, seeded down).

**The arms** (`TRN_*`, `TRN.GUESS`): transport against the law, from nothing to lap 2750, diet seeds 1 and 2, the persistence panel
every 250 laps. Guess: the face's mass on octets that are no text after plain text at least 30 percent lower than the control's, seed
for seed; the text writes' runs before their first such octet no shorter; the held rows within 0.01.

**Her writes at lap 2750.** Both arms write surface patterns, and transport's cross genres more often. After the Solomon passage
of the books row, transport (seed 1) wrote `Modeling in 2int law. The uninstall():⏎ text: 'ResourceUtils.addressStrange]` and the
law `The dust owner, in decay, oral extent, Structures is much collapse.` After the wikidata row's place name, transport wrote
`.m_Ptolet arith⏎ this.name=20⏎ this.code) const {g : R) :=` followed by indentation, and the law
`metringUVectGE5Sitec orer kód ulice podle RÚ`. The text rows' runs before their first octet that is no text, laps 2000 to 2750, 32
writes an arm (`runs_before.py`, `runs_before_TRN.txt`): 182 against 166 in seed 1 and 166 against 137 in seed 2. The control moves
between 87 and 196 from one checkpoint to the next.

**The reads** (the card's probe below, `probe_TRN.txt`). Held rows at lap 2750: 1.4179 against 1.3531 (seed 1), 1.4060 against
1.3512 (seed 2). The control's step from one checkpoint to the next is near 0.003. Transport's held rows stand at 1.41 from lap 750,
while the law's fall from 1.38 at lap 1000 to 1.35. The mass at plain places is 0.00477 against 0.00491 (3 percent lower) in seed 1
and 0.00381 against 0.00507 (25 percent lower) in seed 2. The runs held and the other two parts of the guess missed. The change
leaves the line.

**Why.** Level 0 deposits each arrival at every contact that reaches the place, so the site of the contact a child extends already
holds what the child holds, folded with its siblings. A child's halving loses its resolution, not the arrivals. Passing its release
up counts them again. At lap 2750 (seed 1), 105 M a lap passed up on top of 186 M deposited, 29 M was refused by parent sites already
at their fill, 27 M was released with no site above, and 62 M was seeded down. The stores' fill stood at 0.87, against the law's 0.78.
A charge that is conserved by passing up needs each arrival held once along the nest: deposited at the deepest site that holds the
place, and passed up to coarser sites as that site fills, so the nest becomes a cascade of time constants and the face counts each
contact's evidence once. The probe reads that evidence counted 2.32 times at the control's state (`tail_TRN_C1.txt`, `MULTIPLICITY`).

**The card's probe of her rows** (`hnn observe STATE HELD probe=1`, the kernel `level_probe`). It reads every place's code at the
writer's face and the face's mass on the octets that are no text, by slice and by the reach of the deepest contact on the first ring.
At SC1 its code matches the live run's `HELD` to the fourth place. Its mass at plain places matches the CPU ruler (`tail=1`) slice for
slice, to the fourth place, and by reach exactly. It reads the 108,105 places in 146 ms, against 23 s on the host's 24 threads.

**Where a lap's time goes** (`CYC.tsv`; the section kernel's clock counters by phase, summed over its warps, printed on every `TRACE`
line as `cycles_m`, beside the host's CPU time `host_cpu_ms`). The law from nothing, 120 laps, seed 1. At lap 100: the contacts' keys
26 G warp cycles a lap, the sites' lookups 685 G, the face and its steps 668 G, the deposits 118 G, and the rest of a place 74 G. That
is 44, 43, 8 and 5 percent, with the keys under 2. The lookups grow from 251 G at lap 1 to 685 G at lap 100 as the stores fill, and
the face from 531 G to 668 G. The host's CPU time equals the lap's wall time (370 ms against 361 ms at lap 100), because its thread
spins on the card for the whole lap.

## 35. A lap in 173 ms, and the worlds in every panel

**Where the card waits** (`tools/card_stalls.py`, CUPTI's continuous PC sampling of `level_section`, four laps from SC1). Of the
warps' sampled cycles, 87 percent waited on a load. Of those, 43 percent waited on the kernel's own spilled arrays (`LDL`: a place's
log ratios, counts and face, held in local memory because every loop over a ring's sites ran to a count read at run time), 27 percent
on the stores, and 15 percent on the tables and the contacts.

**What changed** (each step bit for bit with the CPU by `hnn check`, with and without `transport=1` and `by_gain=0`; the law from
nothing, the worlds at 8, 120 laps, laps 100 to 120, `CYC_*.tsv`):

| step | lap (median ms) | card ms |
|---|---|---|
| as merged in PR 1537 (`CYC_base0`) | 342 | 306 |
| the later rings' sites asked of the L2 at a place's start (`CYC_pf`, reverted) | 380 | 361 |
| the face's quotients by one reciprocal, its root without division (`CYC_ar`) | 341 | 306 |
| each ring's body compiled for its own count of sites (`CYC_tk`) | 201 | 175 |
| log ratios in 32 bits, the tables and the contacts in shared memory (`CYC_sh`) | 192 | 164 |
| rare paths called rather than inlined, one face for leave-one-out and trial (`CYC_ni2`, `CYC_h`) | 170 to 173 | 141 |
| one body for every ring, its sites' count read at run time (`CYC_A`, reverted) | 205 | 168 |
| a window's first slot read whole with its head (`CYC_sp`) | 175 | 144 |

The sampler then reads 42 percent of the samples waiting on instructions (`no_instructions`): the section's code is 470 KB, past what
the card's instruction caches hold. Of the waits on loads, half are the stores' own (`LDG`) and 16 percent spills. Between laps the
host takes 30 ms: the slots' census is a sweep of the stores on the card (12 ms), the purge another (15 ms, run in every lap read
here), the decision under 1 ms (`held_ms`, `decide_ms`, `purge_ms` on each `TRACE` line). The lap's code is summed by slice index,
where it formed a string at each of 983,040 places (50 ms between laps before, 29 after).

The card's seeding under `transport=1` races where several siblings found at one place whose parent just filled: the CPU takes
from the parent in contact order and the card in the lanes' arrival. With the transport's helpers called rather than inlined, the
check reads 9 contacts apart; inlined, it agrees.

**The worlds in every panel.** The panel every run writes is the persistence rows (160) and the worlds' (176: the terrain's six
kinds and the unfolded chains). Each checkpoint prints `SCORE LAP KIND whole=…/16 lines=… units=…`: the rows written whole by the
worlds' own rule (every line of the reference as it wrote it), each row's lines right before its first wrong one, and its units
right. On WLD's state at lap 2750 it reads what `tools/world_store.py score` reads row for row, and 1 of 176 whole (a product), as
§32 read. The card's probe runs at every checkpoint beside the held rows.

## 36. The joints counted once at the face read far worse than one reference a contact (a premise read)

The medium page's fifth step puts the counting numbers in place of one reference a contact (`HNN.NestedEvidence`,
`counting_face_counts_each_once`). Before any build, its consumer was read on the saved states (`hnn observe STATE HELD joints=1`,
`Level::code_with`, `jointcode_TRN.txt`): the held rows' code at the face as the state reads it, and with each holding contact's
whole ratio at its counting number over the contacts holding the place, each with the learned exponents and with every exponent one.

| state | as read | as read, exponents one | counting numbers | counting numbers, exponents one |
|---|---|---|---|---|
| SC1 (the law, lap 2750, seed 1) | 1.3531 | 2.0494 | 8.8972 | 4.2778 |
| SC2 (seed 2) | 1.3512 | 2.0682 | 18.9986 | 3.7673 |

The first column is the live run's `HELD` to the fourth place. At every exponent one the counting numbers read 2.1 and 1.7 nats a place
worse than one reference a contact; with the exponents learned under the reference they read 7.5 and 17.6 worse. Over whole ratios
the counting numbers are alternating sums whose terms are log ratios of contexts of different depth, so each place's face takes the
differences of many noisy terms at once; one reference a contact takes one difference. The step does not go on the line as a face
over whole ratios. The double count the transport arm met (§34) and the multiplicity of §33 stand, and the learned exponents carry
them.

## 37. Level 1 reaches no further on the worlds than level 0 (TWR), and the census moves with the foundings

**The arms** (`TWR_*`, `TWR.GUESS`). Level 1 by futures (`upper=3 futures=1`) with the particles, its names behind and its released
name in the founding's pool (`particles=1`; `NAME1` and `INTENT` one draw in sixteen each where level 1 names by futures), against the
law, both from nothing to lap 2750 with the worlds at 8 of the diet's 100, seeds 1 and 2, the panel (160 persistence rows and the
worlds' 176) written and scored every 250 laps. Guess: the worlds' rows whole within 2 of the law's seed for seed, every unfolded
chain still wrong at its first line, the held rows within 0.01.

**Her writes.** Both write the worlds' surface: chains of ` * `, ` + `, ` = ` and their lines, bracket runs, `copy` and `reverse`
records with digits that are not the prompt's. After `copy 1 5 2 0 4 7 7 = ` level 1 (seed 1) wrote `6 4 9 8⏎copy 3 3 9 = 2 4 4 6`,
the law `9 4 0 3 = 1 9 4 2 5 9 2`. The worlds' rows whole at each checkpoint from lap 250 to 2750: level 1 3 1 3 1 0 4 1 3 1 2 3 and
1 0 2 2 2 3 1 1 1 1 2, the law 3 1 2 1 1 1 1 1 2 1 2 and 1 1 1 2 1 1 0 2 0 1 2. At lap 2750 every whole row is a terrain product or
sum, and every unfolded chain is wrong at its first line. The units right before the first wrong one, laps 2000 to 2750: close 4.2
and 4.3 against 3.9 and 4.2, copy 0.3 against 0.2. Held rows at lap 2750: 1.4295 and 1.4108 against 1.3967 and 1.3643. The first two
parts of the guess held; the held rows missed by 0.03 and 0.05. Level 1's orders reach two particles behind, and the worlds'
operands stand ten to eighteen places back.

**The census kept by the foundings.** Each founding of a level-0 site moves the census (`census_moved`): its contact gains a slot
and the displaced site's contact loses one. `held` reads the census so moved, and a purge's sweep counts the slots that stay. A lap
sweeps the stores only where a contact dies. Against a sweep every lap (`census=check`, 150 laps from nothing,
`census_check.txt`) it differs at no contact in any lap. The lap from nothing at laps 100 to 120 reads 152 ms (`CYC_cen`), of which
the census takes none and the purge 13 to 17.

## 38. Navigators set at landmarks: founding locates the column above, and the chains' first lines copy their operands (NAV)

**Two premise reads** (held out, train on three quarters of 4 M octets a slice, read the rest; rulers that pick their sources by
hand). A turn summing the arriving units' residues since a space or newline (`turn_read.py`, `turn_read.txt`) takes 0.48 bits an
octet off the last two units on books, against the open particle's name's 0.58, and 0.002 on the worlds: a commutative sum is a
coarser receiver of the particle. A navigator (`nav_read.py`, `nav_read.txt`) is set when its trigger arrives, at the last anchor
before it (at the trigger's own place where the anchor is the trigger and it walks back), one place on in its direction, and
walks a place a tick; the unit it stands on is the source. On the worlds the column above (newline to newline, on) takes 0.26 off
every place, and set at `=` walking back 0.48 off the answer places.

**Built** (`Navigator`, `NAV`, `Contact::nav`; the card's `nav_push`, `nav_set`, `nav_unit`). On the CPU the navigator's unit is read
from the history by its definition. On the card each lane keeps its contacts' navigators place by place, set from the delay rings'
window at a section's start, with walking on the shift and walking back the dilation by -1 (the formal thread's `HNN/Navigators`,
PR 1541). The card agrees with the CPU bit for bit with navigators standing and on trial (`hnn check`, with `by_gain=0` and
`futures=1`; under `transport=1` the seeding race of §35 parts them at four contacts' slots). Founding draws a standing contact
times a navigator two draws in sixteen (`navigators=1`). The trigger is a unit drawn by the tension it left behind in the last
lap, the news in whole bits of the four places after it (the trace's `marks`), and the anchor is the trigger itself or a second
such unit, the direction either. No unit is named by command.

**The arms** (`NAV_*`, `NAV.GUESS`; the controls are TWR's law arms, the same diet, seeds, panel and held rows). Founding located the
column above in both seeds, `navigator[0a:0a on]` (three foundings in seed 1, four in seed 2), and with it `+` to `+` and `*` to `*`
on, newline back from the space, and in seed 2 a raster octet walked back (eleven foundings). Her writes at lap 2750, seed 1: after
`7642 + 319 = ` she wrote `⏎764 + 0 + 0 1`, the first operand without its last place and the line's digit right where the law wrote
`37 + 1 64`; after `581 + 6 = ` she wrote `⏎581 + 3 + 0 52`; after `{ [ [ [ [ = ` she wrote `] ] ] ]` (the reference closes with
` }`). The units right before the first wrong one, laps 2000 to 2750: the unfolded sums 1.7 and 2.1 against 0.9 and 0.8, reverse
1.7 and 1.3 against 1.1 and 1.3, close 4.2 and 4.2 against 3.9 and 4.2. The worlds' rows whole over those laps: 1 and 5 against 6
and 5. Held rows at lap 2750: 1.3834 and 1.3866 against 1.3967 and 1.3643. Guess (reverse and close whole in at least 4 of 32,
their units at least twice the law's, the held rows within 0.01): missed. A navigator set at `=` was never drawn, since `=` leaves
less tension behind than the space and the letters. The formal thread's founding bound (PR 1541) draws the trigger by the news
its reach covers and the anchor and direction by the spread of what the walk lands on at those peaks. Here the anchor and the
direction were drawn blind.

## 39. Navigators drawn by what their walk names: level 0 closes brackets and writes its first chains whole (NAV2)

**The draw** (`navigator_spread`; the formal thread's third answer, PR 1541, made a reading of what a walk tells). After each lap the
host's threads read a quarter of the lap's streams while the card runs the next lap. For each candidate walk they table, at the
places it covers, the news by the unit it lands on against the unit that arrives. A walk weighs the news its table names right past
the best single unit: for each landed unit, the news of the unit that most often arrives there, summed, less the news of the unit that
most often arrives anywhere the walk covers. A walk that lands on one unit wherever it covers weighs nothing. Every unit is weighed as
a trigger anchored at itself, either way; the sixteen heaviest are then each anchored at every other, either way. A navigator is drawn
by that weight (`Level::nav_spread`), one lap behind, about nine host cores busy and the lap's wall time unchanged (`TRACE … navs=`).
An opening of 300 laps ranks the newline first, then the space, `*`, `t` and `=`. No unit is named by command.

**The arms** (`NAV2_*`, `NAV2.GUESS`; controls TWR's law arms). Founding located `navigator[=:= back]` in seed 1 and `*` walked back to
`=` and `=` on to the newline in seed 2, beside the column above and the space on to the newline in both. Her writes at lap 2750, seed
1: after `{ { [ [ = ` she wrote `] ] } }`, after `( ( { { = ` `} } ) )`, after `{ [ ( [ = ` `] ) ] }` and after `[ ( { [ { = ` `} ] } ) ]`,
each whole; after `8 * 7 = ` the chain `56` whole, after `0 / 7 = ` `0 r 0` whole. The worlds' rows whole at each checkpoint from lap
250: 1 3 0 2 3 3 6 9 3 6 8 and 1 2 4 3 1 3 6 4 2 6 7, against the law's 3 1 2 1 1 1 1 1 2 1 2 and 1 1 1 2 1 1 0 2 0 1 2. Over laps 2000
to 2750 that is 26 and 19 rows, against 6 and 5. Close made 15 and 3 of them, against 0 and 1. The units right before the first wrong
one over those laps, against the law's:

| kind | navigators | law |
|---|---|---|
| close | 5.6, 4.8 | 3.9, 4.2 |
| reverse | 2.6, 3.2 | 1.1, 1.3 |
| unfolded sum | 2.8, 2.9 | 0.9, 0.8 |
| unfolded difference | 3.7, 2.6 | 1.0, 0.9 |
| unfolded product | 2.5, 2.8 | 0.7, 0.7 |
| worked product | 3.5, 6.0 | 0.4, 0.4 |
| copy | 0.2, 0.0 | 0.2, 0.2 |

Held rows at lap 2750: 1.3915 and 1.4266, against 1.3967 and 1.3643. Seed 2 reads 0.06 worse from lap 250 on, and its standing
contacts hold seventeen navigators of forty. Guess: the unfolded sums at least 1.6 held; reverse at least 1.5 times the law's held;
close (1.44 and 1.14 times) missed. The worlds' rows whole came out well above the guess's "within 2". The held rows were within
0.015 in seed 1 and missed in seed 2. Copy stays at its first place: its operand starts at the record's first word, which no walk
anchored at a unit the draw weighs reaches.

## 40. Every unit as an anchor thins the draw, and copy's walk is not found (NAV3)

As §39, but the eight heaviest self-anchored triggers were also anchored at every unit, either way. That is 4,096 more candidates a
lap on the host's threads, with the lap's wall time unchanged (`NAV3_*`, `NAV3.GUESS`). The walk copy needs (set at its `=` from the
end of its first word) was not founded in either seed, and copy's units right stayed at 0.2 and 0.0. With many light candidates
sharing the draw, `=` walked back was founded in neither seed. The worlds' rows whole over laps 2000 to 2750 were 5 and 16, against
§39's 26 and 19 and the law's 6 and 5. Reverse and the unfolded chains held their gain: reverse 3.4 and 3.3, the unfolded sums 2.9 and
3.1 units right. Held rows at lap 2750 were 1.4060 and 1.3986. Guess (copy at least 1.0 in one seed, the rows whole at least 15 in
each, the held rows within 0.03): copy and the first seed's rows missed. The change leaves the line, and the draw stays as in §39.

## 41. The draw among the thirty-two heaviest walks founds `=` walked back in both seeds (NAV4)

As §39, but the draw is among the thirty-two candidate walks that weigh most, and the rest are never drawn (`NAV4_*`,
`NAV4.GUESS`). `navigator[=:= back]` was founded in both seeds. Beside it stood the column above, `*` walked on from `*`, the space on
to the newline, and in seed 1 `=` on from the space (four contacts). Her writes at lap 2750, seed 1, closed 24 of the 64 bracket rows
of laps 2000 to 2750 whole (6.8 units right, against the law's 3.9). The worlds' rows whole at each checkpoint from lap 250: 0 0 5 6 9
10 7 8 9 7 8 and 1 3 3 2 4 1 2 1 5 2 2. Over laps 2000 to 2750 that is 32 and 10, against the law's 6 and 5; close made 24 and 4 of
them. Units right over those laps: the unfolded sums 2.8 and 2.8, reverse 2.9 and 2.5, the worked products 4.8 and 4.4 (the law 0.9
and 0.8, 1.1 and 1.3, 0.4 and 0.4). Held rows at lap 2750: 1.4021 and 1.4019, against the law's 1.3967 and 1.3643; §39's seed 2 read
1.4266. Guess (`=` walked back in both seeds, at least 15 rows whole and 8 brackets closed in each, the held rows within 0.03): the
first held, and the rest held in seed 1 and missed in seed 2. The draw stays on the line in this form.

## 42. Two walkers at one contact: seed 1 closes 12 of 16 brackets and reads its held rows 0.03 under the law; seed 2 does not (NAV5)

**The junction** (the plan's eighth organ; `Contact::nav2`, `navigators_read`, `NAVS`). Two standing contacts that read different
navigators may join where their walkers number two at most, and the joined contact reads both units at one site. That is what the
formal thread's first answer asks of a sum written bottom place first. The card keeps the level's navigators as one bank of sixteen,
a lane each, so contacts that share a walker share its state and every contact reads the units the bank stands on (the card's
`nav_units`). It agrees with the CPU bit for bit with a junction standing (`hnn check`, with `by_gain=0` and `futures=1`).

**The arms** (`NAV5_*`, `NAV5.GUESS`; the draw as in §41). Junction contacts stood in both seeds: `*` on with the column above in
seed 1, and the space on from the space with the space on to the newline in seed 2 (three). `=` walked back was founded in seed 1 and
not in seed 2. Her writes at lap 2750, seed 1, closed 12 of the 16 bracket rows whole, six deep among them: after
`( ( ( ( ( { = ` she wrote `} ) ) ) ) )`, after `{ { { [ ( ( = ` `) ) ] } } }`, after `[ ( { [ { = ` `} ] } ) ]`. She also wrote
`42 + 5 = 47`. The quotients written whole are those whose dividend is 0 (`0 / 7 = 0 r 0`). The worlds' rows whole at each checkpoint
from lap 250: 2 6 6 11 14 12 16 16 18 17 20 in seed 1 and 2 1 4 4 2 4 4 2 2 3 3 in seed 2. Over laps 2000 to 2750 that is 71 (close
41 of 64, quotients 16) and 10, against the law's 6 and 5. Units right over those laps: close 8.2 and 4.2, reverse 3.9 and 3.2, the
unfolded sums 2.0 and 2.9, the unfolded products 3.2 and 4.0. Held rows at lap 2750: 1.3645 and 1.4354, against the law's 1.3967 and
1.3643. In seed 2 eighteen standing contacts read navigators, nine of them the column above. Guess (a junction standing in each
seed, the unfolded sums at least 3.5 in one, at least 15 rows whole in each, the held rows within 0.03): the junctions held. The
sums, seed 2's rows and its held rows missed. Seed 1's held rows came in under the law's. Which walks founding finds first decides
the rest: where the column above is taken nine times over, `=` walked back is never drawn.

## 43. A walk's weight shared among its readers evens the worlds across diet orders and costs the held rows (NAV6)

As §42, with a walk's weight in the draw divided among the contacts that already read it (`NAV6_*`, `NAV6.GUESS`). The worlds' rows
whole over laps 2000 to 2750 came out 45 and 43, against §42's 71 and 10 and the law's 6 and 5, with close 29 and 25 of them. The units
right on close were 6.7 and 7.0. Held rows at lap 2750: 1.4064 and 1.4461, against the law's 1.3967 and 1.3643. In the second diet
order thirteen standing contacts read the space walked on from the space, and five more read it beside the column above: dividing
the weight did not stop one walk from taking the places. Guess (no walk read by more than five, `=` walked back in both, at least 20
rows whole in each, the held rows within 0.02): the rows held, and the readers' count and the held rows missed. The change leaves the
line. A walk that takes many places is the navigators' limit itself: a head fixed to one site cannot slip. The participation of
October 28 (heads that lock where their pairing closes through the modes' transport and slip elsewhere, reach released by friction)
is the general form, and it is taken up next.

## 44. Line L's reader taken up at level 0: her held rows read 0.03 under both random orders (RDR)

Level 0 cut its diet by a seeded random draw: a slice drawn by its share, a document drawn in it, a window at a random place
(`store::Diet::next`). Line L had already derived how she reads (the engine's `StorePass`; the record of December 4, §6). There each
slice's documents are read on a golden walk, each to its end, and the slice read next is the one whose clock stands furthest behind,
the clocks moved by the places read over the slice's share of her news, `share_s T_s / Z`. On line L the reading order alone moved
the held rows from 1.50 to 1.34. The recomposition dropped it. It is taken up (`reader=1`, `Diet::read_by_tension`, the golden stride computed in whole numbers after the arms, within one of
the fixed-point form they read,
`golden_stride`): `T_s` is the news a place the slice delivered in the last lap the cutting thread saw, fed back from the lap's code
by slice, and there is no draw and no diet order. Each lap's `TRACE … read=` gives the places each slice gave.

**The arms** (`RDR_*`, `RDR.GUESS`; one run an arm, since the reader has no order to vary). R, the law with the reader; RN, the
reader with navigators (the draw of §42). The reader gave books 136 thousand places a lap and the worlds 60 thousand, against 100 and
79 by their shares, and acts 41 thousand. Held rows at lap 2750: R 1.3496, against the law's two random orders 1.3967 and 1.3643, under
both and 0.031 under their mean; RN 1.3769. The worlds' rows whole over laps 2000 to 2750: R 10 (products), RN 7, against the law's 6
and 5 and navigators' 71 and 10 under random orders. In RN no navigator walking back from `=` was founded: the reader's worlds stand
at the tension the worlds' news gives them. Guess (R at 1.3605 or under, RN at least 20 rows whole and 1.38 or under): R held, RN's
held rows held, and RN's rows missed. The reader stays on the line.

The lineage this reading belongs to: October 28's participation (heads that lock and slip on the passage, set aside October 31 at
3.1 to 7.9 times the lap with no gain on held text, its heads collapsing onto one site where the gradient that would teach them
where to look vanishes); November 1's field, whose crib failure a navigator's own clock met by hand; and today's navigators, a head
locked at one site with founding's balance locating the lock (§38 to §43).

## 45. Founding's sources drawn by what each names alone builds a worse structure (POOL), and what stands by hand on the path

An arm drew each trial's base source by the news its value-against-arrival table names past the best single unit, read on the last
lap's stream: each ring's site of each unit behind, the locked ring, and the navigators together. These weights replaced the fixed
odds (`POOL_P`, `POOL.GUESS`; with the walk over her store and navigators; the control is RDR's RN). The held rows read 1.7399 at lap
250 against RN's 1.5168, and 1.4448 at lap 2750 against 1.3769. The worlds' rows whole over laps 2000 to 2750 numbered 6, against
RN's 7. A source weighed alone is not what it adds to the part it joins, so the draw founds parts that repeat each other's evidence.
Guess (at least 20 rows whole, the held rows at or under RN's): missed. The change leaves the line and its code is removed.

On the machine's own path the following stand by hand, by number or by a mean. Each went to the formal thread for its law on
December 6 (Brandon, 8:30 PM: no word in place of a mechanic).
- The walkers' exponent steps are merged by their mean across the card's blocks.
- A site's counts take one an arrival and halve together at 255.
- Founding draws up to 24 trials a lap by fixed odds.
- The navigators' landmarks are the 16 heaviest self-anchored walks, their draw is among the 32 heaviest, and a unit's tension is the
  news of the 4 places after it.
- The walk over her store sets its rate by a lap's mean news a place and shares set by command.

## 46. The walk by the formal thread's law reads in bursts and loses what unread slices held (WLK)

The formal thread's record of December 6 (§1) gives the walk over her store: read next the slice with the largest `q_s e_s / N_s`,
`N_s` the places it has given, `e_s = T_s(N/2) − T_s(N)` the news a place still carries above its floor, `q_s` its share of the
admitted future. Built in place of line L's clock (`reader=1`): `e_s` was the drop of her news between the last two completed octaves
of the slice's measured places, handed back a lap late, a slice with fewer than two octaves read at the others' mean; within a slice the
documents on the golden walk as before (`WLK_W.tsv`, `WLK.GUESS`; control RDR's R). A 300-lap opening already read in bursts: whole
slices took a lap and others none, since a slice's pull changes only by a lap's share of its mass and its `e_s` only when an octave
completes. Held rows 1.5399, 1.4043, 1.3874, 1.3992, then 1.9607 at lap 1250, 1.4752, 1.4162, 1.8325, 2.0657 at lap 2250, 1.5187,
1.6323 at lap 2750, against R's 1.3496: the slices left unread for laps lose what they held, because the stores leak and halve at fill
whether or not a slice is read. Guess (above R by at least 0.01): held. The law has no term for that loss, nor an estimate of `e_s`
that moves every lap; both went to the formal thread. The walk is back on line L's clock (§44).

## 47. The step as a collision with the store's mass and charge equals the root square at one structure; from nothing its leak moves founding

**The law built** (the formal thread's record of December 6, §3 and §3a; `fuse=1`; `level::collide`, `level::open_store`,
`level.cu` `collide`, `CardLevel::section`). Each exponent's store holds a mass `M` (in `g2`) and a charge `P = M θ` (`wp`, `face_p`).
A reading of receipt `g` (the code's descent, in `2^-16` of a bit a unit) carries the mass `m = ln 2 g²` on `2^-32` and meets the store:
`P ← P + m θ + g`, `M ← M + m`, so the place `θ = P / M` moves by `g / (M + m)`, with no root square and no rate. Mass and charge leak
`λ = 1 − 2^-LEAK_BITS` a tick of the shared clock, a tick a place. Both are held leaked to the section's end, a reading at tick `t`
weighed by `λ^(T−t)` (`Leak::lambda`, the powers of `λ` squared from `λ`): the common factor leaves the place as it is, the leak
acts on the start and every reading alike, and a block's readings are integer sums, the same in any order (shared atomics, no lock).
At a section's start a store with no mass opens at one nat a unit squared (`2^32 / ln 2` on its grain; `ln 2` is the series word
`word::LN2`), its mass held between the opening and the bound `i64::MAX / 16`, its charge scaled with it, then leaked to `T`. After the
section the host fuses the blocks without a mean: `G = Σ_b G_b − (B − 1) G_0`, `P = Σ_b P_b − (B − 1) P_0`, the place `P / G`. The CPU
and the card agree bit for bit on the check's stream, with the step and without (`hnn check fuse=1`). The root square stays the line's
step; `fuse=1` and `leak=N` select the collision.

**On one stream** (`opening_read.rs`, `opening_read.txt`: the check's CPU stream, 16384 places, one walker, the structure fixed by
command, a section every 512 places): the collision at `2^-12` a tick reads 51746 bits against the root square's 51584, and at four
to sixty-four times the opening mass 51265 to 51180, under it. A faster leak reads worse there: 52409 bits at `2^-9`, 63277 at `2^-6`.
One walker gains by remembering long.

**On the card** (80 blocks of 24 streams, 512 ticks a section, from nothing; control RDR's R, held rows 1.4751, 1.4258, 1.3943, 1.3823,
1.3756 at laps 250 to 1250):
- At `2^-12` (`COL_C.tsv`, `COL.GUESS`): 1.7342, 1.5797, 1.5471, 1.5164, 1.5045; stopped at lap 1250 as a miss. At lap 60 its
  contacts' exponents stood smaller than the root square's (standing `|θ|` at the ninetieth percentile 0.48 against 0.83) and the
  face's deep-reach exponents higher (0.60 to 0.70 against 0.31 to 0.44). The mass taken as the exact curvature at her own law (the
  spread of the read logarithms under her face, the left side of the information identity, in place of the sampled `g²`) read worse
  at lap 60 (2.0607 against 1.9445), so the mass's estimate is not what holds it back; that form was removed.
- The first read of the leak (`LKS_*`, `LKS.GUESS`) set the opening's floor after the leak to the section's end, which put a store's
  mass at the section's start at the opening over `λ^T`; corrected, the leak was read again (`LKS2_*`, `LKS2.GUESS`).
- At `2^-9`: 1.6492, 1.5045, 1.4456, 1.4177, 1.4118. At `2^-6`: 1.4633, 1.4284, 1.3993, 1.3907, 1.3818, at R's rows within 0.012 at
  every stop and above it by 0.006 at lap 1250, R's own step-to-step spread being about 0.004. The worlds' and terrains' rows whole at
  lap 1250: 2 at `2^-6` and `2^-9`, 5 at `2^-12`, 1 for R. Guess (both above R; `2^-9` within 0.02 of the first read's 1.4389; `2^-6`
  under `2^-9`): two of three held.

**At one structure** (`FXS_*`, `FXS.GUESS`; the house rule for a change to the step, which the arms above did not keep: R's 40 standing
contacts at lap 2750 by command, each from nothing, founding off, 275 laps): the root square 1.4052 and 1.4053 (two runs), the
collision at `2^-12` 1.4063, at `2^-9` 1.4239, at `2^-6` 1.4262. At one structure the collision with the long leak equals the root
square within 0.001, with no rate, and a faster leak reads worse, as on one stream. Guess (the faster leak better; `2^-6` within 0.004
of the root square; `2^-12` above it by at least 0.02): all three missed.

**What the arms from nothing measured** was founding. The arm at `2^-12` run again from nothing (`HEAT`) read 1.5243 at lap 250
against COL's 1.7342, with 58 contacts founded by lap 50 against 40: trials are stepped beside the machine for one lap and founded on
what they save, so how fast a fresh exponent learns in its one lap decides which trials stand, and the faster leaks founded better.
The reading of §47's first draft (one store with one leak cannot hold both a shared law and each block's adaptation, merged as
PR 1553) is withdrawn.

**The excess heat** (`tools/excess_heat.py`, the formal record's §3b; `hnn live … heat=L` writes each block's adds of laps `L − 1`
and `L`; `heat_S.txt`, `heat_F.txt`). Pooled over the contacts' exponents, the excess `r = H_between/H_within − 1` reads 0.29 at lap
60 and 0.16 at lap 250 from nothing (a memory of 550 and 743 ticks, a leak near `2^-9`), and 0.019 and −0.07 at one structure (a memory
of 2162 ticks, then none to read): the law names a long memory where the structure stands, as the arms there read, and a short one
while founding moves the targets. What decides founding at the step is a trial's exponent in its one lap, a store with little mass,
and its opening; that went to the formal thread. The width `LEAK_BITS` is picked (`WIDTHS.tsv`; the picked ceiling 14 to 15) until then.

## 48. The leak is flat from 2^-10 to 2^-12 where the lag read puts it, and the walk with forgetting reads 0.007 under line L's clock (FXS2)

**The lag read** (the formal record's §3d; `tools/excess_heat.py` now reads lags one and eight, `heat=L` writing laps `L − 8`, `L − 1`
and `L`; `heat_G.txt`). On the fixed structure's arm at `2^-12`, pooled over contacts: at lap 60 `V₁` −0.027 and `V₈` 0.37, a drift
of 0.057 under a common lap noise of −0.065, a memory of 1463 ticks; at lap 250 `V₁` −0.033 and `V₈` 1.47, drift 0.215, a memory of 709
ticks; the face's rings 1474 and 288. The lag-one excess was the common noise; the drift names a leak between `2^-9.5` and `2^-10.5`.
At one structure (`FXS2_L11`, `FXS2_L10`; 275 laps) the leak reads 1.4061 at `2^-11` and 1.4063 at `2^-10`, beside 1.4063 at
`2^-12` and 1.4239 at `2^-9`: flat over the span the law names and the long leak, falling off below it. Guess (`2^-11` and `2^-10`
under `2^-12` by at least 0.002): missed; the root square reads 1.4052.

**The walk with forgetting** (the formal record's §1a; `reader=2`; `store::Estimate`, `store::leaked`, `Diet::value_next`). Each
slice keeps its retained mass `Ñ_s`, the opening's place plus every place read, leaked as `1 + (Ñ_s − 1)(1 − 1/τ_s)^Δt` over the
places cut; the walk reads the slice with the largest `q_s τ_s d_s / (2 Ñ_s²)`, compared as logarithms. The lap's loop reads each
slice's free directions `d_s` as the slope of her news a place against `1/(2Ñ_s)` (five running sums), and its lifetime from the rise
of its excess between two reads with laps unread between them; until a rise is read the lifetime is the stores' own,
`1/(δ + h ln 2)`, from the sites the lap displaced (`δ`) and halved at their fill (`h`) a held site and a tick, which the section
kernel now counts (`agent-inferred`: a slice's sites turn over as the stores do). The stores' lifetime read about 3·10⁷ places, some
thirty laps. Without it (a first form with no lifetime), a slice whose news fell to its floor in its first laps was never read again:
its mass never fell. At one structure (`FXS2_C500`, `FXS2_W500`; 500 laps): held rows 1.4005 and 1.3721 at laps 250 and 500 against
line L's clock's 1.4068 and 1.3792. By slice at lap 500 it reads logic 1.0922 against 1.1307, theory 1.3859 against 1.4092, wikidata
1.1463 against 1.2308, and books 1.6638 against 1.6136, science 1.5080 against 1.4803: it read books, code and logic less (134, 133 and
78 thousand places a lap against 163, 165 and 133) and raster, theory and wikidata more. The worlds' and terrains' rows whole at
lap 500: 2 and 2. Guess (under line L's clock by at least 0.003 at lap 500): held. The walk with forgetting is the line's reader.

## 49. A fresh exponent opened at its family's barycentre reads worse in two seeds of three, inside a founding scatter of 0.09 (OPN)

The formal record's §3e: a fresh exponent opens at its family's barycentre with mass `1/(σ_f² + 1/M)`, `σ_f²` its members' spread
about the barycentre at their own masses less their noise, `M` the barycentre's mass (`level::family`, `open=family`; the family is a
ring's contact exponents over every bucket, or a ring's face exponents). The learning cost §3e adds back to a trial's saving is not
built: the card measures a trial's saving on the second half of its lap, where at the family's mass the cost left is at most half a
nat an exponent, some 10⁻⁶ bits a measured place against founding's grain of 10⁻³ (the formal thread read it the same way). Founding
is on, so each arm is three runs from nothing; `seed=S` now seeds founding's draws, alike in both arms (`OPN_*`, `OPN.GUESS`; the
collision at `2^-12`, the walk with forgetting). Held rows at laps 250, 500 and 750:

| seed | plain opening | family's opening |
|---|---|---|
| 1 | 1.5930, 1.4761, 1.4487 | 1.4745, 1.4196, 1.4015 |
| 2 | 1.5024, 1.4330, 1.4180 | 1.6900, 1.5378, 1.5056 |
| 3 | 1.5258, 1.4455, 1.4277 | 1.6154, 1.5202, 1.5038 |
| mean | 1.5404, 1.4515, 1.4315 | 1.5933, 1.4925, 1.4703 |

Founded by lap 50: 56, 54, 50 against 63, 54, 46. Guess (under the plain opening by at least 0.01 at lap 250 and 0.003 at lap 750
in the mean): missed, by 0.04 the other way, with the seeds' differences −0.047, +0.088 and +0.076 at lap 750. The arm differs from
seed to seed by more than it differs from its control: founding from nothing scatters by about 0.09 at lap 750 under one law, so three
seeds do not settle a change of 0.04. The opening stays an option, off. A family taken over every bucket mixes the charge octaves a
bucket separates; a family a bucket is the next form to read, at more seeds.

## 50. Founding by the arena: less scatter and a faster opening, then each rest law fails a different way (ARN)

The formal record's §4 and §4a with the formal thread's answers of the night (`arena=1`; `Level::positions`, `Level::arena_lap`,
`switch_carry`; `ARN_*`, `ARN.GUESS`). Every standing contact extended by one source is a candidate (a few thousand positions, a new
one entering at the floor; the seeding by tension propagated through the standing contacts is not built). A trial's share is
multiplied by two to its saving's bits over the standing mixture on the whole lap (the card measures a trial's saving on the whole
section under the arena), renormalized and mixed toward the floor by fixed share (`a = 1/K`); the trials are the candidates above
the floor where the card has room (64 contacts less the standing), else drawn by share without replacement. Each arm three runs from
nothing (`seed=1,2,3` seeding founding's draws), the walk with forgetting, the root square step, held rows at laps 250, 500, 750,
against the line's founding (B: the fixed odds and each trial's balance; means 1.5000, 1.4196, 1.3917, spread at 750 0.019 and at
250 0.054):

| arm | founding | rest | mean 250 / 500 / 750 | spread 750 | founded / rested |
|---|---|---|---|---|---|
| A | cumulative saving past `2 log2 K` | the balance, begun afresh at founding | 1.4602, 1.4262, 1.4099 | 0.013 | ~116 / ~84 |
| K | as A | a bank of the candidate's saving and each lap's leave-one-out saving less upkeep | 1.4942, 1.4412, 1.4241 | 0.029 | ~65 / ~26 |
| L | log-odds opening at `-2 log2 K`, past zero (§4a) | log-odds with fixed share on the stand-rest switch | 1.4581, 1.4163, 1.4039 | 0.029 | ~42 / ~15 |
| M | L, the lap's expected site learning added back at every deposit (§4a) | as L, with the add-back | 1.8371, 1.8041, 1.8014 (seed 1) | | 153 / 114 |
| N | as M, the add-back on a site's first fill only | as M | 2.3818, 2.3628, 2.3471 (seed 1) | | 190 / 151 |

A's opening is faster and less scattered (0.013 against 0.054 at lap 250), and its churn costs 0.018 at lap 750: a founded part,
its balance begun afresh, rests two laps on. K's bank of the early laps' large savings entrenches the first parts. L stops churning,
but its standing stays at 26 to 29 under the capacity of 40 from lap 10: a trial's whole-lap saving carries its sites' learning, one
bad lap ends it, and its stores are emptied (seed 3 read 1.3858, under B's 1.3990). M and N add back the Laplace site's expected
learning, `((K − 1)/2) log2((N + 1 + K)/(N + K))` a deposit: past a site's first fill the counts saw between half and whole and
that increment never ends (M), and even on first fills alone it is some 16 bits a site, a million bits a lap for a trial against
standing parts' few hundred (N), so fresh trials displace standing parts each lap. The face does not pay a site's own code: it
reads a site through `ell` times its exponent, beside the other contacts, so the learning a trial carries is the face's, not the
site's. Guesses: A's spread held and its mean missed; K, L, M and N missed.

The formal thread then dropped the add-back (the face reads a site's youth to second order, through its exponent squared, and a
site's counts past the first fill sit at the halving's floor for good) and put a maturity mask in its place: a trial's saving and a
standing part's leave-one-out saving are read only at places where the contact's site holds half the fill or more (P, `ARN_P*`;
capped log-odds, undecided trials kept). Held rows 1.5226, 1.4522, 1.4427; 1.5662, 1.4589, 1.4358; 1.5501, 1.5079, 1.4945; mean at
lap 750 1.4577, spread 0.059. The standing parts thin as the laps pass (40, 40, 38, 30 at laps 20, 50, 200, 750 in seed 1; 34, 34,
28, 17 in seed 2): a deep contact whose sites rarely reach half the fill reads little evidence and pays its upkeep in full, so its
odds fall under zero. Missed. The arena stays off.

## 51. A deep site opened at its parent's law reads 0.008 under the line at lap 250 and 0.001 at lap 500, at one structure (POP)

The formal record's §4c (`open=parent`; `level::parent_opened`, `PARENT_MASS`, the kernels' `parent_open`). Where a contact extends
another that holds the place, its site reads `(n_r + G q_p(r))/(W + G)` with `q_p = (8 n_p + 1)/(8 W_p + K)` the parent site's own
law, in place of `(8 n_r + 1)/(8 W + K)`: a site with no counts reads its parent, and a fresh deep site leaves the face where the
parent left it. `G` is five, the formal receipt's best at an exponent of 0.6 beside the parent's 0.4 (`agent-inferred`); its read as
the family's spread on the face is owed. The section, the writer and the probe read it alike, and the CPU and the card agree bit for
bit (`hnn check open=parent`, 16547 bits on the check's stream against 16885; with the collision 16705 against 17284). At one
structure (R's 40 contacts by command, founding off, the walk with forgetting, 500 laps; `POP_Q`, `POP_C`): held rows 1.3925 and
1.3708 at laps 250 and 500 against the line's 1.4007 and 1.3720 (and 1.4005, 1.3721 in FXS2: runs agree to 0.0002). The worlds' and
terrains' rows whole at lap 500: 3 against 2. Guess (under the line by at least 0.005 at lap 500): missed in size; the gain is the
opening's, as the sites come of age, and stands above the spread at both stops. The parent's opening joins the line.

## 52. From nothing the parent's opening reads under the line in every seed; the arena with it, unmasked, does not (ARN V, W)

Three paired seeds from nothing, 750 laps, the walk with forgetting (`ARN_V*`, `ARN_W*`, `ARN.GUESS`). The line with the parent's
opening (W) against the line without it (B, §50, the same seeds): held rows at lap 750 1.3822, 1.3643, 1.3636 against 1.3962,
1.3798, 1.3990, under it in each seed by 0.014, 0.016 and 0.035 (mean 1.3700 against 1.3917). The arena as the formal record's §4c
orders it (V: no mask, a part's evidence read where it acts with its upkeep there, a trial leaving only when a candidate of higher
share takes its slot, the capped log-odds, the parent's opening): 1.3666, 1.4247, 1.3762 (mean 1.3892, spread 0.058), against W's
1.3700 and 0.019. Its first seed reads 0.016 under W's and its second 0.060 over it. Guess (V within 0.005 of W, its spread under
W's): missed. The arena stays off; the line is the balance founding with the walk with forgetting and the parent's opening.

## 53. The parent's mass read by descent on the face falls on every ring and loses the opening's gain (PGL)

The formal thread's step for `G` (§4c's answer; `parent=learn`; `Level::close_section`, `parent_shares`, the section kernel's row
of coefficients): `ln G` on each ring takes the collision step at each section's end, its covector at each place
`g = −Σ_i κ_i (π_i(y) − Σ_x face(x) π_i(x))` over the standing parent-opened sites, `π_i(x) = G q_x/(n_x + G q_x)`, the place's sum
squared for its mass, the mass leaked as an exponent's, opening at one nat. Under `by_gain` a site enters the face through its own
term and through each standing child's that holds the place, subtracted, so its coefficient `κ_i` is its exponent less its
children's; the first read took the exponent alone and `G` fell to 0.41, 0.025 and 0.000 on rings 5, 7, 9 by lap 50 (`PGL_G`,
stopped). With the children's terms (`PGL_H`): `G` 3.67, 2.08, 0.37 at lap 50; 2.92, 1.14, 0.10 at lap 100; 1.91, 0.73, 0.08 at lap
500. Held rows 1.3991 and 1.3759 at laps 250 and 500 against the opening at five's 1.3925 and 1.3708 and the line's 1.4007 and 1.3720
(one structure, `PGL.GUESS`). CPU and card agree bit for bit, `G` included. Guess (`G` settling between 3 and 10 by lap 100, held
rows within 0.002 of the opening at five): missed. The descent reads the face over every place, and almost every place the line's
stores read is held by a site long past its youth, where the parent's share only blurs counts that already know: it moves `G`
toward what grown sites want, which is nothing, and the fresh sites the opening is for pay. The exponent and `G` both pull toward the
parent (the formal thread's caution). `parent=learn` stays off; the line keeps `G` at five.

`G` read from the counts instead (the formal record's §4e; `parent=counts`; `level::spread_read`): on each ring, over its standing
parent-opened sites as each passes 16 and 64 counts, `X_s` their chi-square against the parent's law, `v_s = 1/W`, and
`G = (n − A)/(A − V)` at each section's end (`PGL_K`). `G` 8.37, 7.43, 71.1 on rings 5, 7, 9 at lap 50; 4.14, 4.10, 19.6 at lap 500.
Held rows 1.3960 and 1.3726 against `G = 5`'s 1.3925 and 1.3708: within 0.002 at lap 500, not under. On the diet's own news (the
mean of each lap's code, laps 251 to 500) the counts' `G` reads 1.0276 as five does, and the descent's 1.0228: the descent wins the
diet by 0.005 and loses the held rows by 0.005. The diet the walk reads and the held rows ask for different `G`, and neither read
passes five on the held rows. `G` stays at five.

## 54. Counts at 8 bits cost an exchange a deposit; a site's own balance releases almost nothing and its hold on slots loses; two masses lose the held rows (PAK, REL, MAS)

The formal record's §4f and §4g, at one fixed structure (R's 40 contacts by command, founding off, the walk with forgetting, the
parent's opening, 500 laps). The line's own repeats read 1.3922 to 1.3939 at lap 250 and 1.3692 to 1.3708 at lap 500, a spread of
0.0017 and 0.0016, not §51's 0.0002 (`PAK_O`, `REL_C`, `MAS_C`, §51's `POP_Q`; every arm's summary line in `S54_56.tsv`).

**Counts in a byte** (`PAK`). Four counts to a word read as today's store bit for bit: on the check's stream (16885, 16547, 17284,
16846 bits on its four paths, CPU and card) and in a unit test through every fill, capped add and take on rings 5 to 13. At the
fixed structure the held rows sit inside the line's spread (1.3913 and 1.3709). But a byte has no room above it: a plain atomic add
at a count of 255 carries into the next count, so every deposit becomes a compare-and-swap, and a lap costs 244 ms against 137. The
shallow contacts' few sites are written by 1,920 warps at once, so the exchanges retry. Opening the exchange at the word as the face
read it costs more (268 ms: the word has nearly always moved). A plain add with the filling thread decoding the wrapped byte runs at
137 ms but cannot tell a wrapped count from a halved one when two counts of a site fill together. Any count under a plain add needs a
sink bit above it (9 bits, or today's 16), so the packing is set aside: today's layout already leaves the high half of each site's
last count word free (every ring is odd), and the balance and the stamp go there. The formal thread's slow crystal then needs words
of its own (its receipt: 5-bit mantissas hold 60 to 173 arrivals' worth against today's counts' 298 to 333; 10-bit 2,325 to 10,947).

**A site's balance** (`release=read|1|2` at commit `ce0b30ef2`; `REL`). Each standing parent-opened site's saving against reading its parent at each
touch: the face with the site's own logarithms put back to the parent's law, its exponent as it stands, before the deposit; added
with stochastic rounding keyed on the site and the place. The exact form (the switch of `2^-8` a lap applied at each touch over the
laps since the stamp, an exchange a touch) is bit for bit on CPU and card and makes a lap 439 ms against 155. On the card each touch
then adds by a plain reduction at a half-bit grain, and a sweep at each lap's end carries every balance through the switch and
releases a site past -4 bits. That form is also bit for bit, releases included, at 244 ms; about 60 ms of it is the extra face read
per touch. About 100 million touches a lap (some 100 a place), a mean saving of 0.006 to 0.007 bits a touch, 8 to 17 percent leaving
a balance under zero; by lap 250 every slot of the stores holds a balanced site (402,653,143 of 402,653,184).

| arm | held rows 250 / 500 | the lap's end |
|---|---|---|
| the read, no release | 1.3941 / 1.3730, 1.3934 / 1.3713 | 2,600 to 6,000 sites past -4 bits |
| release past -4 bits, displacement by least charge | 1.3948 / 1.3730 | 5,700 released a lap |
| release and the slot held by the higher balance (§4g), carry rounded to nearest | 1.4265 / 1.4033 | 0.68 then 2.0 million claims denied a lap |
| the same, carry rounded by a draw | 1.4475 / 1.4339 | 0.33 million denied a lap |

Release acts on a few thousand of 402 million sites a lap and changes nothing beyond the read, which itself sits 0.002 over the line
at lap 500 in both runs (its lap is 1.6 times as long). The balances' hold on slots loses 0.03 to 0.06. A carry rounded to nearest
never moves a balance under `2^(j-1)` grains toward even (`(1 - 2^-7) b` rounds back to `b`), so every slightly positive site held
forever; rounded by a draw it fades, and the hold still loses. Least charge keeps the heavy sites and recycles the light ones; the
balance protects a site whose counts beat its parent by a sliver for hundreds of laps, and at zero hands a one-arrival claimant the
slot of a site holding hundreds of counts that agree with its parent. Under the parent's opening a site's counts are also its
children's opening, which its own term against its parent does not price (the formal thread's correction to §4g). Guesses (`REL.GUESS`):
the read within the spread, missed by 0.002 at lap 500; the lap within 20 percent, missed; release under the line by 0.003, missed.
The balance leaves the code (its two forms are commits `1cbd17fe5` and `ce0b30ef2`); contention stays with least charge.

**Two masses** (`masses=2`; `MAS`, `MAS.GUESS`): the descent's `G` (`parent=learn`) where a read deposits, five where it does not
(the held rows, the writer). The diet's own news (each lap's mean code, laps 251 to 500) keeps the descent's gain, 1.0230 against
the descent's 1.0224 and five's 1.0267; the held rows read 1.4170 / 1.3799 against the descent's 1.3988 / 1.3760 and five's 1.3934 /
1.3702. The exponents learned beside the descent's `G` (1.96, 0.73, 0.08 on rings 5, 7, 9 at lap 500) do not hold when the mass jumps
to five at read time. Missed; `masses=2` stays off.

## 55. Least charge faded by a site's idle laps is neutral on the line; under the arena, rest that keeps a part's sites ties the line (FAD, KEP)

The formal thread's correction to §4g: contention stays with least charge, a site's charge read through the switch's contraction
over the laps since its last deposit, `W (1 - 2^-7)^n` (`fade=1`; `Sites::make_at`, `site_fades`); each deposit stamps the lap in
the free byte of the site's last count word, a plain byte store on the card (every writer in a lap writes the same value). A heavy
site gone quiet keeps its slot against light claimants for about a hundred laps; its claim halves by about 90. Under the arena
(`keep=1`), a part that rests leaves the section with its exponents and keeps its sites, which fade and yield at contention; drawn
again within 256 laps it wakes as itself and finds them (`Level::dormant`). CPU and card agree bit for bit with the fade. The width
`SITE_SWITCH_BITS` (8) has a row as picked, which raises that ceiling to 16: its law is gap 3 (a rate as a store's own state), and the
formal thread's 2^-8 is agent-inferred there.

At one fixed structure (`FAD_F`, `FAD_C`, `FAD.GUESS`): 1.3936 / 1.3694 against the line's 1.3942 / 1.3706 on the same binary, 139
ms a lap against 138. Guess (within the line's spread, at the same speed): held. Neutral; it may join the line where rest keeps sites.

From nothing, three paired seeds, 750 laps (`KEP_*`, `KEP.GUESS`), the arena with keep and fade (K) against the line (W), on one binary:

| | lap 250 | lap 500 | lap 750 | spread at 750 |
|---|---|---|---|---|
| K | 1.4175, 1.4529, 1.4029 (1.4244) | 1.3899, 1.4208, 1.3774 (1.3960) | 1.3614, 1.4126, 1.3668 (1.3803) | 0.051 |
| W | 1.4654, 1.4544, 1.4485 (1.4561) | 1.4092, 1.4012, 1.3962 (1.4022) | 1.3889, 1.3802, 1.3679 (1.3790) | 0.021 |
| the arena without keep (§52) | | | 1.3666, 1.4247, 1.3762 (1.3892) | 0.058 |

Parts woke 90, 27 and 103 times (110, 38 and 128 rests). Keeping the sites takes 0.009 off the arena's mean at lap 750, each seed
gaining (0.005, 0.012, 0.009); it leads the line by 0.032 at lap 250 and 0.006 at lap 500 and ties it at lap 750, with the second
seed's loss still there. The line's own reruns from nothing on the same seeds differ by 0.007, 0.016 and 0.004 (§52 against here), so
one pair a seed resolves about 0.01. Guess (mean within 0.005 of W's, spread under 0.03, wakes in every seed): the mean and the wakes
held, the spread missed. The arena stays off; `keep` and `fade` stay as options.

## 56. A still read with its own exponents, learned on one section in sixteen read with no deposit, reads the held rows under the line and joins it (STL, STN)

The formal thread's answer to §54's two masses: a read form fit on one kind of read does not hold on another, so the held rows get a
read form of their own that learns. The still read (`still=N`; `Level::swap_forms`, `Exponents`, `FaceForm`, `CardLevel::nodep`):
every contact's exponents, the face's own and the opening's mass in a second form, opened at the deposit read's at the first swap;
every `N`-th section reads in it, stepping it, with no deposit (`Read::deposit`, the kernel's `nodep`); the held rows and the writer
read in it. CPU and card agree bit for bit on a section with no deposit (32761 bits on the check's stream on three paths).

At one fixed structure, 500 laps (`STL_*`, `STL.GUESS`), against the line's six runs (1.3922 to 1.3942 at lap 250, 1.3692 to 1.3708
at lap 500):

| arm | held rows 250 / 500 | the diet's own news, deposit laps 251-500 | ms a lap |
|---|---|---|---|
| still=16, the descent's `G` on the deposit read | 1.3873 / 1.3678, 1.3884 / 1.3678, 1.3884 / 1.3691 | 1.0284, 1.0291 | 168 |
| still=16, five on both forms | 1.3888 / 1.3677, 1.3886 / 1.3662 | 1.0304 | 135 |
| still=8, the descent's `G` | 1.3925 / 1.3706 | 1.0333 | 163 |
| the line | | 1.0266, 1.0267 | 138 to 152 |

The gain is the exponents', not the mass's: with five on both forms the still read reads as it does with the descent's `G` on the
deposit read. One section in sixteen reads the held rows 0.005 under the line at lap 250 and 0.002 at lap 500 (five runs within
0.003 of each other, about three of the line's standard deviations at lap 500); one in eight gains nothing. The diet's own news over
its deposit laps reads 0.002 to 0.004 worse; the line's diet falls 0.00011 a lap near lap 375, so the 23 laps of deposits the still
laps take by then cost about 0.0025, nearly all of it. The panel's whole rows stay at two or three. Guess (held rows within 0.002
of five's, the diet within 0.001 of the descent's): the held rows held and better, the diet missed.

The two forms side by side at lap 500 (`FORMS` lines, `STL_F16b`): the deposit read's exponents stand above the still read's at every
grown charge octave, by +0.25 at the last octave only on contacts of up to two sources, by +0.07 to +0.29 rising with charge on three
to six, and by +0.15 to +0.20 on every octave from the first on seven and more and on the locked ring's and the navigators'; the
face's own exponent by reach stands lower in the deposit read (0.25 to 0.36 against 0.37 to 0.63 past reach three). The deposit read
trusts its counts more, as counts that hold the current document's own earlier places should be trusted; the still read gives the
face's scale what it takes from the contacts. With the descent on both forms the still read's mass settles higher (3.25, 2.06, 0.42
on rings 5, 7, 9 at lap 500 against the deposit read's 2.00, 0.75, 0.08), as the formal thread's §4e said the held rows ask.

From nothing (`STN_*`, `STN.GUESS`; five on both forms, founding still taking the still laps' evidence), three paired seeds at lap
750: 1.3855, 1.4069, 1.3837 (mean 1.3920) against the line's 1.3760, 1.4296, 1.3853 (1.3970); under it in two seeds. The line's own
nine runs from nothing today (§52, §55 and here) pool to 1.3853 and span 0.065 on seed 2 alone, so from nothing this resolves only
harm larger than founding's scatter, and there is none. Again with founding skipping the still laps' evidence (`Level::pass_lap`;
founding prices a part by what it saves while depositing; `STO_*`, `STO.GUESS`): 1.4112, 1.3753, 1.4230 (mean 1.4032) against the
line's 1.4020, 1.4747, 1.4073 (1.4280), under it in two seeds. The line's runs from nothing worsened batch by batch through the day
(means 1.3700, 1.3790, 1.3970, 1.4280 at lap 750; seed 3 1.3636, 1.3679, 1.3853, 1.4073) while its data did not change and its code
reads the check's stream as main's does, bit for bit (16885, 17284, 16846 bits on the stream of main's `level.rs`); the cause is not
found. The still read joins the line on the fixed structure's reading: the line is the walk with forgetting, the parent's opening at
five, and `still=16` with founding skipping its laps.

**Founding's span** (`FOUNDING_SPAN.tsv`, `founding_span.py`). Over the line's nine runs from nothing, the held code at lap 750 correlates -0.64 with the standing contacts'
mean depth and -0.52 with the count of contacts of twelve or more sources. Seed 2's best run (1.3643) ended at a mean depth of 8.60
with eleven such contacts, its worst (1.4296) at 7.08 with five. The worst did not lose deep parts early: to lap 300 both founded
alike (58 and 65 parts to lap 100, all shallow; 10 and 11 to lap 300, the deep ones there). Past lap 300 the worst founded 15 parts
and rested 15 (nine of them of ten or more sources) where the best founded and rested 26; seed 3 alike (16 against 30). No contact of
ten or more sources rests before lap 100 in any run. Founding stalls late on some runs, and what it rests late is deep.

## 57. Founding's span: deep parts are not starved; the line from nothing moved with the card's state; the face's scale crossed zero, and stepped on its logarithm it cannot (SPN, DRF, UPF, LGF, LGU)

**Deep parts are not starved** (`SPN_*`, `SPN.GUESS`, `founding_hold.py`; `HOLD` lines, each standing contact's live sites every tenth
lap). The line from nothing, seeds 2, 1 and 3 twice each: contacts of ten or more sources hold 123 to 198 million of the stores'
402 million slots by lap 250 and 177 to 241 million by lap 750, and of 66 late rests of such contacts none followed a fall of its
live sites (at its rest a deep contact holds its peak, median 1.00). The formal thread's H1 (a full table starving deep sites) is
refuted. Within each seed the better run had founded more deep contacts by lap 150 (5, 7 and 5 against 3, 4 and 3) and held about
1.5 times their slots at lap 250. Deep trials are drawn plenty in laps 101 to 250 (some 600 trial-laps a run, 4 or 5 founded, 200
failed; `TRIALS` lines): judging decides, not the proposal. Guess (the worse run's deep contacts lose slots before they rest): missed.

**The line from nothing moved with the card's state, not its code** (`DRF_*`, `DRF.GUESS`). Its means at lap 750 over the day's
batches were 1.3700, 1.3790, 1.3970 and 1.4280 (seed 3: 1.3636, 1.3679, 1.3853, 1.4073). The morning's binary, run again in the
afternoon on seed 3, read 1.4208 and 1.4030 where it read 1.3636 at 09:00; today's read 1.3902 and 1.3970. The data did not change,
and the code reads main's check stream bit for bit. One coupling to the host was found and fixed: the diet is cut on a thread up to
two sections ahead, and with `reader=2` it read the walk's law as it stood, a lag that moved with the host's load; each section now
reads the law after the lap two before it, from a lap-by-lap history (`store::Laws`, `Diet::begin`). The diet's slice shares over
750 laps were the same to a tenth of a percent in every run, so the rest of the drift is taken to be the card's own: 1,920 warps
racing on shared stores, whose interleavings decide which deposits a read sees. From nothing, arms compare only within one batch.

**A slot's price scaled by the stores' fill** (`upfill=1`; `UPF_*`, `UPF.GUESS`; the formal thread: a free slot displaces nothing, so it
costs nothing until the stores are full, and the per-slot charge taxed deep trials in exactly the laps where runs split). One batch,
three paired seeds: 1.3699, 1.3905, 1.3710 (mean 1.3771) against the line's 1.3992, 1.4032, 1.3757 (1.3927), under it in every seed,
with more contacts of ten or more sources at lap 250 (7, 9, 9 against 5, 6, 8). With the face's new step below, the same change read
1.3944, 1.4145, 1.3656 against that step alone's 1.3875, 1.3820, 1.3887: worse in two seeds, and its early deep contacts no more. Held
as an option.

**The face's scale crossed zero.** `z = F sum w ell` is even in the pair `(F, w)`, and the root square's steps carried it across: of
the 24 runs without the new step that printed their two forms, ring 0's face exponent by reach ended negative at every reach in four,
and one such run read its held rows at 7.5229 bits an octet at lap 500 (the still form stood flipped against the deposit
form mid-crossing). The formal thread: a scale's coordinate is its logarithm (`logface=1`; `step_ratio`): the covector `F g`, the
root square's move on `ln F`, applied as the Cayley ratio `F (2 + dphi)/(2 - dphi)`, which is `e^dphi` to second order, keeps `F`'s
sign for `|dphi| < 2` (the root square keeps it under a quarter here), and has no drift in `ln F` because `ln((2 + x)/(2 - x))` is odd.
Three faults on the way, each read: the linear form `F + F dphi` summed the block's 24 warps' moves against one stale `F` and crossed
anyway, and its `ln(1 + x) = x - x²/2` drift pulled every deep reach's `F` to 0.03 to 0.06 (`LGF_G1`); with one compare-and-swap a
move the ratio composes exactly; then `F` and the contacts' `w` slid along the gauge `(aF, w/a)` (`F` past reach three at 0.005 to
0.1, `w` to its bound of 16), so once a section, after the walkers merge, each ring's standing `w` are divided by their mean size
and every reach's `F` multiplied by it (`Level::fix_gauge`), a reach not yet reached opening at the nearest reached one. CPU and card
agree bit for bit on every path.

| arm (`LGU_*`, `LGU.GUESS`) | fixed structure 250 / 500 | from nothing, lap 750, seeds 1-3 | mean | spread |
|---|---|---|---|---|
| the line | 1.3879-1.3890 / 1.3647-1.3653 | 1.3859, 1.4254, 1.3842 | 1.3985 | 0.041 |
| `logface=1` | 1.3869 / 1.3629 | 1.3875, 1.3820, 1.3887 | 1.3861 | 0.0067 |
| `logface=1 upfill=1` | | 1.3944, 1.4145, 1.3656 | 1.3915 | 0.049 |

No run of the batch ended with a negative face. The face on its logarithm reads the fixed structure alike, and from nothing it takes
the line's bad seed (0.043 under it on seed 2) and closes the span across seeds from 0.041 to 0.0067. Guess (`LGF.GUESS`: alike at
the fixed structure, no negative face, no held read over 1.55 at lap 250): the first two held, the third missed (seed 2 read 1.5272 at
lap 250). `logface=1` joins the line: the walk with forgetting, the parent's opening at five, the still read at sixteen, the face's
scale on its logarithm.

## 58. On the new line one seed's runs vary as much as six seeds do: from nothing the span is the card's races, about 0.015 (WID, DET)

The line (`still=16 open=parent logface=1`) from nothing, one binary, interleaved, 750 laps (`WID_*`, `WID.GUESS`, `S58.tsv`): seeds 1
to 6 read 1.3863, 1.4040, 1.3704, 1.3910, 1.3678, 1.3665 (mean 1.3810, standard deviation 0.0152), and seed 1 twice more 1.3700 and
1.4004, three runs of one seed with a deviation of 0.0152 as well. No run ended with a negative face (0 of 14). The seed adds nothing
measurable: the span is the card's interleavings, which founding amplifies to about 0.015 by lap 750. Two runs differ by about 0.021,
so six paired runs resolve about 0.018 at two deviations and twelve about 0.012; a change smaller than that is read at the fixed
structure, a founding change by batches of twelve. With the fill-scaled upkeep (`upfill=1`) six seeds read 1.3674, 1.3716, 1.3783,
1.3904, 1.3913, 1.3930 (mean 1.3820, paired differences averaging +0.001): it stays off. Guesses (the span across six seeds under
0.02, seed 1's runs within 0.01, upfill within 0.005): the third held, the first two missed.

Where two runs of one seed part (`DET`, the states after laps 1, 2 and 3): at lap 1 already the stores differ in a fifth of their
live words, 25 contacts' exponents and the face differ. Every part the formal thread named (the counts' halving between deposits,
the founding of sites in a full window, the block's shared steps) moves at the first lap. A schedule that makes the lap the grain
(each stream reading the settled stores and its own deposits, the rest merged at the lap's end, the block's steps fused) would make
runs repeat; it is not built: it costs cross-stream recency within a lap and a trial's first-lap evidence, and its build is a day
(its design and price are the formal record's §4j). Founding's verdicts take batches of twelve meanwhile.
Level 1's stores and future stores now take a token room where level 1 holds no contact and names no futures: at rooms of 2^27 they
took about 6 GB of the card for nothing.

## 59. Rings 7 and 9 at twice the room read the held rows 0.013 under the line at one fixed structure (ROOM)

The room binds (December 5: stores a quarter the size read the held rows 0.07 worse), and §58 freed the card's memory for it. Rings 7
and 9 at 2^28 slots, ring 5 at 2^27 (`rooms=27,28,28`; 1.3 GB of the card left free), at one fixed structure (the line, 500 laps; `ROOM_*`,
`ROOM.GUESS`), against today's rooms, each twice: 1.3750 / 1.3569 and 1.3742 / 1.3490 at laps 250 and 500 against 1.3893 / 1.3658 and
1.3877 / 1.3653, 0.014 and 0.013 under on the means, at the same lap time (150 ms against 152). The panel's whole rows 2 and 3 against 2
and 2. Guess (under by at least 0.004 in both pairs, the lap within 10%): held. The formal thread's number for an evenly spread bind,
about 0.02 for doubling two rings of three, is not reached: part of the bind sits on ring 5 or elsewhere. The line's rooms are now
27, 28, 28.

## 60. News, flow and power sit on the outline and the sound's turns; lap by lap the stores' tension moves onto the boundaries; the lock's turn misses (FNX, FNW, LTH, FLE)

**The field.** Surprise is one face of what crosses a place. `field=1` now writes, by ring at every place of the held rows and the
panel, three more words beside the code and the face's expected code (`kernels/level.cu`, `probe_face`), and the ruler reads five
measures from them:
- **news**, the code past the face's own expected code, signed: the comparison's effort;
- **tension**, `Σ_c |v_c|² − |Σ_c v_c|²` over the contacts' pushes `v_c = w_c ℓ_c` on the open units, centred at the meet: positive
  where her stores pull against each other at the place, negative where they cohere; each contact's share is `⟨v_c, v_c − V⟩`, and
  the two contacts of largest share over the three rings are written with their shares;
- **flow**, the code the arrived unit sheds when every holder takes one deposit of it, read through the same face;
- **power**, news times flow: in where the news falls in and is taken, out where the unit was easier than the face expected and the
  deposit still moves her; news no mode carries has none;
- **loudness**, the deepest holder's count, and temperature, loudness over code (the count a bit costs).

Each is summed over a part in its kind's own geometry (`plate.py`, which draws the images by measure, the sounds with their
spectrograms and the field in strips, and the text with arcs from a letter to the sources its most opposed contact adds). Two runs of
the line from nothing (FNX, FNW), at lap 750:
- **Images** (the panel past its prompts). The edge across where the row above differs is 879 places of 4,096 (21%) and holds 1,648
  and 1,641 bits of news (82% and 82%), 58% and 53% of the tension, 80% and 83% of the flow and 86% and 89% of the power in. The
  background, 2,579 places (63%), holds 74% and 69% of the coherence; its temperature is 1,419 and 1,404 counts a bit against 62 and
  52 on that edge.
- **Sound.** Turning samples, 1,343 places (33%), hold 69% and 69% of the news, 57% and 57% of the tension, 65% and 67% of the flow and
  73% and 79% of the power in; their deepest holders' counts have medians 20 and 11 against 208 and 171 on held samples. Over the
  sixteen wave clips the field's spectrum (news, tension, flow) is flat to 8 kHz within about 7 dB where the sound's falls 20 dB.
- **Text.** In the books, words' first letters (17% of the letters) hold 22% of the news and 26% and 25% of the tension; symbols (4%)
  hold 27% and 25% of the power in. Every text kind repeats the shape.

**Lap by lap** (the checkpoints 250, 500, 750): the news on each part holds (the image edge 1,808, 1,739, 1,648 bits; turning samples
1,751, 1,741, 1,745; the books' first letters 2,171, 2,147, 2,142) while its flow falls (719, 616, 526; 1,307, 990, 882; 1,832,
1,659, 1,570). The tension moves onto the boundaries: on the image edge 33,483 to 44,911 bits² and 32,915 to 47,267; on turning samples
32,691 to 63,362 and 40,768 to 61,995; on words' first letters it rises in every text kind of both runs (books 64,242 to 89,501 and
55,730 to 77,598; logic 79,493 to 96,164 and 85,247 to 102,169), and their share of the kind's tension rises in every text kind of
both runs (books 20% to 26% and 19% to 25%). Inside words (the second letter on) it falls in every text kind of both runs but the acts
of the first (books 160,076 to 140,151 and 142,996 to 131,064; wikidata 311,358 to 295,801 and 266,333 to 234,913). The field does
not settle: the stores' opposition gathers where a part begins while the news stays. This tension is the operand founding's law
names (gap 1: a part is founded where the tension at its locus cannot be bridged by the parts that stand); it is now read on the card,
by place and by contact.

**Which edges carry it** differ by run, since each run founds its own contacts; in both the root (the unit's own frequency) carries 8%
to 25% of a kind's tension, and in the first the locked ring 11% of the images'.

**The lock's turn (LTH).** `lockturn=1` gave a contact that reads the locked ring the units one lag nearer and one farther beside it
(an image's row above at the column's two neighbours, a wave's period at its two). Guess (`LTH.GUESS`): the image edge under the line by
at least 250 bits in both pairs, the rest within the line's spread. Held code by part at lap 750 (`PARTS_750.txt`, `parts.py`): the
image edge 3,439 and 3,473 bits against 3,719 and 3,489, under all four line runs, but pair 2 only 16 under; theory 24,017 and 23,637
and wikidata 27,560 and 26,987 dearer than all four line runs (22,898 to 23,579; 25,978 to 26,870); turning samples 24 under and 19
over. It missed and leaves the line (the code is in the commit before this record's).

**The day's three changes taken out one at a time (FLE).** Still read out (`S`), rooms back at 27, 27, 27 (`R`), the face's scale
stepped on itself (`G`), and all three out (`C`), two runs each, against the four line runs part by part (`PARTS_750.txt`): each sits
in the line's spread on most parts. The second run without the still read is dearer in every text kind (books 39,707 against at most
39,143); the linear face scale is dearer on the image edge in both runs (3,783 and 3,747 against at most 3,736); without all three,
wikidata is dearer in both (27,728 and 27,333 against at most 26,870). The line keeps all three.

The CPU reference and the card agree on every place of `hnn check` with the probe built in.

## 61. Group credit raises the long products standing in every run of the line; tension as read does not locate a trial; nothing in a run is drawn (GRP, NXT, DRW)

**Group credit.** `group=1` gives each trial, in place of its saving left out, the two-point Shapley share of what a place's reading
tips save together (the formal record's §4k, `level::group_shares`, on the CPU and the card: `hnn check` with it reads 17,392 bits on
both). Four arms ran from nothing to lap 750, judged by the long octet products standing at lap 750 (the standing contacts that read both the unit two behind and the unit three
behind, `receipts/2026-12-06_motion/longprod.py`):
- X, the particles;
- GX, X with group credit (guess before it ran: at least 20);
- L, the line;
- GL, L with group credit (guess before its second and third runs: at least 24 in each).

| arm | first run | second | third | held code at lap 750, nats a place |
|---|---|---|---|---|
| X | 21 | 3 | | 1.3468, 1.3681 |
| GX | 9 | | | 1.3977 |
| L | 27 | 24 | 29 | 1.3763, 1.3914, 1.3818 |
| GL | 33 | 29 | 30 | 1.3744, 1.3732, 1.3675 |

GX missed and leaves. GL held its guess and stands above L in every pair, and its held code is under L's at lap 750 in every pair;
group credit joins the line.

**The motion ruler** (`receipts/2026-12-06_motion/motion.py`). The card's probe writes, at every place of the panel's rows, each
holder's ring-0 slot and its own flow (`Probe.motion`); a contact whose slot at this place it last held at an earlier place of the row
read that place back, and the ruler draws it as an arc from there, coloured by the frame that carries it (the locked ring, lag 1 to
8, the particles, a navigator; the root, whose one site joins every place to the one before, is left out). Units are the true rows
cut where her news peaks, the rule her particles close by. Each kind of the panel is drawn in its own lattice: arithmetic, copy and
close, code and Lean as text with her answer beside the true one; images on the 28-place row with her write as she wrote it and laid
at 28; sound as the wave, its slopes, its running sum and its spectrogram. The page (artifact "Her writes and her field by part,
lap 750") reads GD's second run (below) at lap 750:
- **Arithmetic**: she answers 2 of the 176 panel items right, a terrain product and an unfolded product.
- **Images**: her rows run 19, 21, 16, 20, 28, 28 and 28, 28, 32, 26, 60, 77 where every true row runs 28 (on L's line with the draw,
  GL's second run, they ran 123, 58, 29, 28, 1 and 76, 39, 11, 42, 39: two states, so this does not say which change did it). On the
  true read the background (57 to 69% of places) holds none of the news and none of the power and 53 to 61% of the loudness: the full
  background stores shed little, which is why loudness reads as power's inverse; the edges (27 to 37%) hold 90 to 96% of the news.
- **Sound**: the true clips repeat every 47, 96 and 75 samples (correlation 0.94, 0.93, 0.96, each lag read over its own overlap);
  hers repeat at 127 (0.33) and nowhere. On the first clip her cycles run 39, 32, 31, 31, 32, 51 samples against the true 48, 47,
  and her reader reads back most at spans 1, 46, 44, 45 and 47: the motion holds the true period her writes shorten.
- **Her units** on her own writes are mostly a character with the space beside it (`␣+`, `␣0`, `␣␣`); 24% (her acts) to 62%
  (language) of them are units of the true rows.

**Two premises read before a build.**
- *A gradient frame* (a ring reading a difference of the units behind in place of the units): on the held rows its counts code worse
  than the absolute keys on both kinds that ask for it (wave 1.72 against 1.62 bits a unit, raster 0.854 against 0.757; `premise/gradient_frame.py`). Not built.
- *Founding by tension* (gap 1: a trial placed where the stores' tension cannot be bridged). On L's first run at lap 250, the
  probe's tension (the two contacts of largest share at a place, summed over the held rows) against what a trial saves, by an
  adaptive count of the held rows: over 31 lag contacts the best one-source extension's saving ranks against the parent's tension at
  −0.34 (Spearman), and the quarter of least tension saves in 7 of 7 where the most tense saves in 4 of 7 (the most tense contacts
  are the deep ones, which one more source does not help); over 183 joins the rank agreement is −0.01, and none of the most tense fifth
  saves. The trials L founded between laps 250 and 500 sit at the extension of contacts of tension rank 2 to 18 of 37 and at joins of
  pairs of rank 83 and 401 of 547 or of no tension. Tension as the probe reads it does not locate a trial; a located founding needs a
  tension that names the source, not only the contact (`premise/extension_by_tension.py`, `join_by_tension.py`,
  `founded_at_tension.py`). Not built.

**Nothing in a run is drawn.** A run now depends only on its data and the card:
- *Founding* (`Level::propose`, `owed_take`): each position it could try (a standing contact times one base source, or two joined)
  holds a balance owed to it; each slot of the pool adds every open position's share (the density the draw gave it: the contact by
  its saving's rank, the locked ring an eighth of the sources, a near lag more often, `skew_share` on the face's grain) and takes the
  position owed most, which pays the slot's whole share. Each position is tried in its share's proportion and the same state takes
  the same trials (`balances_take_each_position_in_its_share_with_no_draw`). The arena takes its trials the same way.
- *Her writer* (`Clocks`, `level_release`): each ring's digit is released where its own clock's phase falls on the face's mass, the
  three clocks turned by the inverse powers of the root of `x^4 = x + 1`, so over a thousand turns they reach all 315 words
  (`the_writers_clocks_reach_every_word`).
- *The diet* reads only on its walk; the runs of this record already did (`reader=2`). `seed=` is gone.

`hnn check` on the three option sets: every place, contact and write agrees (17,922, 17,922 and 17,529 bits on both). What still
tells two runs apart is the card's races, sites claimed first come.

Two runs each from nothing to lap 750, the line (D) and the line with group credit (GD), in one batch (DRW):

| arm | first run | second | held code at lap 750, nats a place |
|---|---|---|---|
| D | 26 | 28 | 1.3609, 1.3696 |
| GD | 29 | 30 | 1.3578, 1.3581 |

No guess was fixed before these ran: the change removes the draws because a run must depend only on its data and the card, not for a
gain. Read against the drawn runs of the batch before it (§58: the card's state moves runs between batches, so this is not an arm
against its control), the long products sit in the drawn runs' range (L 24 to 29, GL 29 to 33) and the held code under every drawn
run of the same arm. The two GD runs, which differ only by the card's races, are 0.0003 apart at lap 750; the two D runs 0.0087.

The line is now `reader=2 open=parent still=16 logface=1 group=1 rooms=27,28,28`, with nothing drawn.

## 62. A row's reads charge its own sites: the oscillators read their cycles back and she writes the period-8 saw whole; text, images, sound and arithmetic barely move (OSC, OSC2)

**The premise.** A read that deposits nothing (the held rows, the field's probe, a prompt, her writes) reads the stores as training
left them, so nothing a row shows her before a place reaches that place's face. Fifteen oscillators (sine, square and saw, periods
8, 12, 23, 47 and 95, each a prompt of 180 to 190 samples and 256 to continue; `receipts/2026-12-06_motion/oscillators.py`) were put
beside the panel of a run of the line from nothing to lap 750 (OSC). At lap 750 the period-8 sine costs her 1.84 bits a sample in every
quarter of its continuation, as in its prompt's last quarter, and her writes meet the true level at 18, 1, 25, 26 and 3 of 256
places on the five sines (table below): she never reads a cycle the row has just shown her.

**The change** (`cycle=R`, THE_LEVEL's law): each stream holds its own sites, `2^R` slots a ring, emptied at the row's start; where a
read deposits nothing, each standing contact that holds the place charges its row site by the unit that arrived (the writer by the
digit it released), and a read adds those counts to the store's; a contact the stores do not hold reads its row site alone
(`a_row_charges_its_own_sites_and_releases_them`). A read that learns never touches them, so training is the control's. OSC2 ran the
same line with `cycle=11` from nothing to lap 750 beside OSC. Guess fixed before it ran: on the period-8 sine her bits a sample under
0.5 by the continuation's second quarter, and the held code at lap 750 at least 0.02 nats a place under OSC's 1.3571 (the guess's
note gave OSC's sine as 2.65 by a slip of unit; the control is 1.84 bits).

Bits a sample over the continuation's four quarters, and her write's samples equal to the true one of 256 (first departure in brackets):

| oscillator | OSC bits | OSC right | OSC2 bits | OSC2 right |
|---|---|---|---|---|
| sine 8 | 1.84 1.84 1.84 1.84 | 18 | 0.01 0.00 0.00 0.00 | 136 (121) |
| sine 12 | 1.53 1.56 1.56 1.53 | 1 | 0.02 0.01 0.01 0.00 | 41 (41) |
| sine 23 | 1.33 1.33 1.31 1.37 | 25 | 0.07 0.05 0.03 0.03 | 2 (2) |
| sine 47 | 1.10 1.18 1.01 1.04 | 26 | 0.24 0.21 0.20 0.20 | 41 (5) |
| sine 95 | 0.87 0.61 0.72 0.86 | 3 | 0.80 0.56 0.60 0.66 | 15 (0) |
| square 8 | 1.47 1.47 1.47 1.47 | 1 | 0.01 0.00 0.00 0.00 | 120 (116) |
| square 12 | 1.03 0.95 0.91 1.03 | 0 | 0.02 0.01 0.01 0.01 | 36 (36) |
| square 23 | 0.91 0.90 0.82 0.91 | 0 | 0.07 0.07 0.05 0.05 | 73 (31) |
| square 47 | 0.55 0.50 0.55 0.40 | 0 | 0.12 0.10 0.09 0.08 | 71 (13) |
| square 95 | 0.39 0.30 0.38 0.25 | 0 | 0.27 0.13 0.15 0.13 | 26 (0) |
| saw 8 | 1.99 1.99 1.99 1.99 | 24 | 0.01 0.00 0.00 0.00 | 256 (none) |
| saw 12 | 1.90 1.89 1.87 1.90 | 18 | 0.02 0.01 0.01 0.00 | 107 (107) |
| saw 23 | 1.54 1.39 1.51 1.56 | 20 | 0.06 0.04 0.03 0.02 | 21 (4) |
| saw 47 | 0.84 0.99 0.84 0.81 | 20 | 0.48 0.52 0.39 0.41 | 33 (9) |
| saw 95 | 0.66 0.53 0.80 0.66 | 28 | 0.68 0.63 0.88 0.62 | 21 (12) |

The reads of periods up to 23 fall to hundredths of a bit; at 95 the row's charge does not reach (the prompt shows a cycle of 95 samples
about twice). Her writes hold the cycle for 36 to 121 samples at periods 8 and 12, then leave it and seldom come back; past
period 12 they leave within a cycle or two, while her reads of the same rows cost under a tenth of a bit: the writer, not the read,
loses the cycle.

Her held code (nats a place) at the three checkpoints, the two runs differing in training only by the card's races (§61: two runs of
one arm 0.0003 to 0.0087 apart at lap 750):

| lap | OSC | OSC2 |
|---|---|---|
| 250 | 1.4247 | 1.3981 |
| 500 | 1.3734 | 1.3507 |
| 750 | 1.3571 | 1.3308 |

Both guesses held; the row's charge joins the line.

**By closed part** (the formal record's §4l, `parts.py`: a part is written whole in `2^-B` of writes, `B` her bits over it on the true
row), at lap 750:

| kind | parts | median B, OSC | OSC2 | B < 1, OSC | OSC2 | written whole, OSC | OSC2 |
|---|---|---|---|---|---|---|---|
| oscillators (a cycle) | 213 | 15.9 | 0.1 | 0 | 172 | 0 | 76 |
| arithmetic (an answer) | 176 | 12.8 | 13.3 | 2 | 2 | 3 | 3 |
| sound (a cycle of the clip) | 441 | 9.6 | 9.5 | 0 | 0 | 3 | 1 |
| images (a row) | 134 | 31.6 | 33.2 | 0 | 0 | 1 | 0 |
| Lean (a line) | 88 | 26.6 | 27.7 | 16 | 15 | 1 | 3 |
| code (a line) | 133 | 27.8 | 27.6 | 8 | 10 | 2 | 2 |
| wikidata (a line) | 80 | 40.7 | 30.2 | 2 | 2 | 1 | 2 |

Where a row repeats itself exactly, her reads take it; text, images, sound and arithmetic do not repeat exactly within a row, and
their parts barely move.

**CPU against the card.** `hnn check ... cycle=R` reads the check's stream again from no history with no deposit, on the CPU and on the
card. Each warp's row sites are charged by its lanes in any order: at `R = 16`, where the row's tables do not fill, the card's section
and the CPU agree at every place on both option sets (8,885 and 8,281 bits); at `R = 11` they differ at 235 and 232 of 4,096 places,
which sites claim a slot first. The card's probe reads the face by the section's own law, the parent's opening and the log face
included (an earlier draft of this paragraph said otherwise); the places where its code parts from the section's (2,830 of 4,096 at
`R = 0`) are not yet located, so it is printed beside the section's and not matched.

**Her walk on her rings** (`rings.py`, `rings.html`; the artifact of that name). Every octet is one word of rings 5, 7 and 9, drawn on
one torus: around the big circle rings 5 and 9 as their one residue of 45, around the tube ring 7, so octets one apart are neighbours
on one strand. A row is a walk on it; at each place every frame whose contact reads a site charged earlier in the row stands its loop
(the walk from the place that charged the site to here) on its own shell above the walk, with its winding about the two circles; the
row's time shows by frame how deep the closing contacts go. On the copy terrain's last line (OSC2, lap 750) the true row's contacts of
lags 3 to 8 close loops 16 places back, the copy's distance, while on her own write they close 108 places back at the row's first
line: she copies the line's shape (`copy 2`), not its digits. The saw of period 12 closes one loop, winding twice round ring 7.

The line is now `reader=2 open=parent still=16 logface=1 group=1 cycle=11 rooms=27,28,28`.

## 63. Her writer's face is her read's; the clock released tails it held at 2^-11, and the balance owed at the row's site writes every oscillator whole but loops on prose (WRT, OWD)

**The writer's face** (`field=1` now writes `written_picks.tsv`: at every released place and ring the code of her release and of the
digit her face held most, at the writer's own face). WRT ran the line to lap 250. At every oscillator's first departure the writer's
face priced its own pick at 10.4 to 13.4 bits on ring 5 and held the true digit at 0.00 bits; the sum of its three rings' codes equals
her read of the same write to 0.01 to 0.15 bits. The writer and the read are one face, and the departures were not a face that differs:
the clock's phase fell in a tail of `2^-10` to `2^-13` of a face that was sure. The clock (`level::Clocks`) walks its phase evenly
through the face's mass, so it takes a tail of mass `2^-b` once in about `2^b` places wherever the tail stands, and at the same places
every lap, since the clock is a fixed sequence: a draw in all but name. Over the panel her picks cost 1.17 bits a place on the
oscillators and 1.37 to 2.08 on the other kinds, against 0.63 and 0.73 to 1.18 for the digit her face held most; 26 to 42% of her
places released a digit other than the most held on some ring.

**The balance owed** (`release=owed`, `Level::owed_pick`, the card's `level_release`; THE_LEVEL's `release` line). At each ring the
writer finds the deepest standing contact holding the place, reads the row's own counts at its site (`n_r` over `N` visits; the row's
charge of §62), and releases the open residue most owed, `(N + 1) e_r / s - n_r`, the lowest among equals. It is her own state alone.
At a first visit it releases the digit her face holds most; a residue held at `2^-b` is released at a site only past about `2^(b-1)`
visits there. `agent-inferred`: the deepest holder's site as the site. The CPU against the card: writes equal at `cycle=0` and at
`cycle=16` with the line's options.

**Both writers from one state** (OWD, the line with `release=both`: at lap 250 the clock's writes and then the balance's, from the same
state; held 1.4172 here against WRT's 1.4027, the two runs' spread under the card's claim races). Closed parts written whole (§62's
ruler, the 2^-B sum the face's own expectation):

| kind | parts | sum 2^-B | the clock | the balance |
|---|---|---|---|---|
| oscillators | 213 | 157.66 | 114 | 138 |
| sound | 441 | 6.63 | 1 | 4 |
| Lean | 88 | 13.29 | 0 | 1 |
| theory | 42 | 1.10 | 0 | 1 |
| web | 76 | 6.95 | 1 | 0 |
| code, wikidata, image, arithmetic | 133, 80, 134, 176 | 8.47, 2.55, 0.94, 1.54 | 2, 1, 1, 2 | 2, 1, 1, 2 |

Oscillator rows whole: 5 of 15 against 3; the sine of period 12 and the square of period 8 are written whole on every ring (the clock
10 of 21 and 14 of 32 periods). Code holds its licence: `// you may not use the Apache License as a constant and the Apache
License.` where the clock wrote `void folda Hong as shown here.` Prose loops: `Consequence of the same construction of Solomon sequences
of the poem by the poem is construction of Solomon sequences of the poem by the poem is construction ...`. The loop is read in the
frequencies of frequencies of her contacts' sites over the row (how many sites the row reaches once, twice, ...): on the books row
the true row reaches 9,190 sites once, 59 four times and 38 five times; the clock's write 7,952, 86 and 52; the balance's 3,752, 517
and 431. Where her face is sure at a context she has already written, the row's charge adds her release back at its site, and the
balance owes the held digit again until about half the inverse of the tail's share has passed. `release=owed` joins the line; the
loop is the next construction.

**Her walk as helices** (`helices.py`, `helices.html`; the artifact "Her walk on her rings", rebuilt). Each ring stands as a cylinder,
the place as its height and the digit as its angle, a step taken the shorter way round; the true row and hers are strands on the same
cylinders, one strand where their digits agree on that ring and two where they part; returns are chords back to the place where the
contact's site was last reached; one row of each domain stands side by side, and only the places within 40 of the head are drawn.
Every reading is a count, for each writer: agreement per ring; her winding against the true strand's in turns of the ring; a step's
hand as the product of two rings' turn signs (a ring alone has none: the November 22 record); each closed part as a cycle, its class
its winding on rings 5, 7 and 9 in whole turns where its walk returns to the digit it left (a sine's period bounds, class (0, 0, 0);
the code row's lines carry (0, 2, 1), (2, 2, 1), (5, 2, -1)); each frame (a ring read at a delay) as the plane of pairs (digit `d`
back, digit here) with the pairs the row reaches and its keys, the digits back followed by one digit only; and the frequencies of
frequencies.

The line is now `reader=2 open=parent still=16 logface=1 group=1 cycle=11 release=owed rooms=27,28,28`.
