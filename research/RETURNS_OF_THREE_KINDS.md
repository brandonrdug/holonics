# Returns of three kinds

A reading of the December 31, 2026 release of [github.com/openai/math](https://github.com/openai/math/blob/main/history.md#december-31-2026)
for the machine: the arithmetic tensor curve, robust blowup in Navier–Stokes, Newtonian explosions and vacuum
collapse. None of those papers' long proofs was verified here. The series' Riemann hypotheses run through its
Paper I, which imports the Riemann hypothesis for Dedekind zeta functions and Artin holomorphy from earlier papers
of the same repository; the repository marks its own formalization as partial and unchecked. What enters this
collection is therefore elementary and proved here
([IndependentLegs](../lean/HolonicsResearch/HNN/IndependentLegs.lean),
[CascadeKernels](../lean/HolonicsResearch/HNN/CascadeKernels.lean)), or measured by exterior instruments
([placements.py](placements.py), [returning_profiles.py](returning_profiles.py)).

## 1. The frame

A state is read by when and how it comes back. The four families differ in what the period of the return does.

| Period | Family | What it gives |
|---|---|---|
| fixed: a prime returns every `log q` | the arithmetic tensor curve, a flow with first returns `z_v = (log q_v, h_v)` | a unitary flow whose harmonic forms carry the zeros |
| shrinking by a fixed ratio | Navier–Stokes (`T − s_q ≍ ℓ_q²`), Newtonian escape, vacuum collapse | a cascade; in log time an ordinary return, and a returning profile is a cycle of the renormalization map up to a symmetry |
| never certain | Newtonian IV, V: a survival probability equal to a halting probability | a mass approached from below with no bound set in advance |

In Navier–Stokes V the only directions that do not decay about a returning profile are its symmetries (time, place,
pose, phase): the class is the pattern and those are its address.

## 2. Laws read from the tensor curve

**A share has a temperature and the temperature is a width.** A tensor price adds under tensor product and cannot
rise under separate maps; a matrix at distance `d` costs `d log rank`. A share among prices `h_j` read at width `w`
costs `w log Σ exp(h_j / w)`, the Gibbs mean plus `w` times the entropy of the shares, and between two alternatives
the share is the logistic function of `(h₁ − h₂) / w` (`share_price_gibbs`, `share_two`). A choice one place reads
is sharp; a choice a long stretch must read is soft in proportion to its span. The price is a choice only from
tensors of order three: pairwise readings are canonical.

**What independent placements share is the law.** Two placements of one form pair to `‖h‖²`; their difference holds
only their excesses; the average of `n` keeps `h` and divides the excess by `n` (`pair_of_placements`,
`difference_of_placements`, `average_of_placements`). On counts `x_1 … x_K` of an element on `K` placements,
`shared = mean_{i≠j} x_i x_j`, `own = mean_i x_i (x_i − 1)`, `law = shared / own`.

| Stream (1 MiB, 8 placements), words | mass with law ≥ 1/2 | mass with law < 1/8 |
|---|---:|---:|
| speech transcripts | 0.974 | 0.009 |
| word problems | 0.971 | 0.001 |
| the guides' prose | 0.847 | 0.007 |
| Python | 0.551 | 0.121 |

Cells the economy of [periodic_table.py](periodic_table.py) leaves alive have mean law 0.854, 0.687 and 0.581 on
speech, prose and Python; dissolved cells have 0.639, 0.553 and 0.333. A guess that pools of interchangeable
morphemes would be made of law elements failed: pooled and unpooled have the same mean law on speech (0.918, 0.917).
For the machine: two places are two placements, and a structure all places share is weighed by `x_i x_j`, never by
the square of one place.

**The crossed response is a two-leg volume.** With the rows of `A` as `n` placements and a motion `Z` acting on a
row, moving one row and summing multiplies `det A` by `tr Z`; moving all rows multiplies it by `det(1 + uZ)`
(`sum_det_moveLeg`, `det_allLegs`). These are the series' simultaneous Hecke equations in finite form. The crossed
response of a history with an arrangement (the mixed second difference `a − b − c + d`) is the case of two legs; a
law of rank `n` needs `n`.

**A multiplicity is a count.** `m (m − 1) ⋯ (m − k + 1) ≥ 0` for every `k` exactly when `m` is a natural number
(`falling_nonneg_all_iff`): every alternating power must have a rank.

**Returns are blind to extensions and to the inside of a run.** `tr [[A, C], [0, B]]ⁿ = tr Aⁿ + tr Bⁿ` for every `C`
(`trace_extension_pow`); in rank two, return traces `r` and `r²` are the traces of no single motion of determinant
one (`no_single_return`). A binding between two laws is such a `C`: it is read on open paths.

**Elements are located by pairing.** Two laws share a part exactly when their product keeps a mean over the returns
(`dim Hom`); a group is reconstructed from its positive semiring of combinations. A fixed splitting of the group of
motions agrees with the first returns on a set of primes of density zero.

## 3. Cascades

Each scale makes the next scale's source, and a field passed straight down loses a fixed factor a stage. Feedback
is two-delay and exact: `x_{i+2} = A f_{i+1} + f_{i+2}` (`deadbeat`). Digits are restored by a map with
superattracting fixed points, `f(1 + δ) − 1 = −δ²(3 + δ)/2` (`restore_error`, `restore_halves`). Viscosity does not
stop the cascade; the amplification of errors would.

The machine's own cut (a unit ends where certainty halves) applied to its own output, 1 MiB a stream:

| Level | speech: tokens | of a kind heard once | Python: tokens | of a kind heard once |
|---:|---:|---:|---:|---:|
| 1 | 198,427 | 0.131 | 108,359 | 0.252 |
| 2 | 69,076 | 0.656 | 30,243 | 0.608 |
| 3 | 16,694 | 0.912 | 5,149 | 0.878 |
| 4 | 1,295 | 0.979 | 287 | 0.976 |

The profiles of different streams converge (largest difference 0.47 at level 0, 0.02 at level 4), on the profile in
which every kind is new. Spelling a unit by the pools of its parts, or hearing only what has paid its price, does
not change this. The relay has no source of its own at each scale.

## 4. Steering and halting

A controller inside a volume-preserving system can only permute: it matches conditional laws and cannot send every
arrival to one departure. A stored sequence of choices costs its length in volume at every use; a finite rule on
measured data pays only summable leaks (`survival`). A rounded shear `(x, y) ↦ (x, y + g x)` is a bijection of the
whole numbers (`shear_bijective`): the remainder rides beside the value.

The probability that six equal masses with Gaussian launches survive to time one equals the halting probability of a
universal prefix-free machine. The probabilities of staying inside a radius are computable and rise to it; any
function saying how large the radius must be computes the halting problem. A width is widened on demand and none
fixed in advance suffices; a structure is founded against mass already certified; never paying is not a finite
event.

## 5. A product is an interaction

`4ab = (a + b)² − (a − b)²` (`product_from_squares`); the commutator of a stretch and a shear is a shear, and the
identity when either is absent (`commutator_and`, `commutator_absent`); the trace of a motion is read by moving one
leg at a time. In each the product is a mixed second difference. On two sites the price is the rank, a tilt
multiplies ranks and a share adds them: sum and product are operations on laws, with the whole numbers as their
ranks. On log odds a pure product is additive, so a test for a learned product must say whether it reads masses or
odds.

## 6. A return carries a transport, and a level is a section

A return map `f` of a finite set of occurrences, carrying a transport `ρ x` across each step, has a transfer operator
whose powers are read on holonomies: the trace of its n-th power is the sum, over the returns of n steps, of the
trace of what each carried round (`ReturnHolonomy.trace_twisted_pow`). A step out and a step back are one return at
twice the period (`det_two_step`); return counts multiply under a tilt (`trace_pow_kronecker`) and add under a share
(`CascadeKernels.trace_extension_pow`); the lengths of runs are a second difference (`blocks_of_length`).

A level of units is the first-return map of the stream to its unit boundaries. The first return times to a section
that every orbit meets add up to the whole (`sum_returnTime`, Kac's lemma in finite form), so the clock of a level is
the reciprocal of its section's measure. A primitive cycle that meets the section stays primitive on the level, and
the count of its returns is kept when each unit carries its duration; a unit without one loses them.

The column that says which filler a frame took does not enter any return count (`trace_extension_pow`): a binding is
an extension class, read on open paths from the frame to the filler, and two of them add.

## 7. Three measurements

[`founding_tests.py`](founding_tests.py) and [`level_ports.py`](level_ports.py), on six streams of one mebibyte,
instruments beside Athena.

**Founding on what placements share.** A stream is dealt into eight placements; pairs of adjacent octets are founded
on seven by the present law; each has a law fraction `shared / own` of its seven counts. Return on the eighth, law
fraction at least one half against less, in the middle third by pooled count: Python 0.472 against 0.263, C 0.527
against 0.263, Lean 0.500 against 0.254, prose 0.196 against 0.200; speech and mathematics have almost no pairs below
one half. The eighth continues the seventh, so an episodic pair can return there.

**The temperature of a choice held over a span.** Two streams are two classes; a stretch of `L` octets is scored by
the difference of its code lengths under the two pair laws, and dealt by the logistic function of that over `T`. The
`T` under which held-out labels are likeliest grows as `L^0.38` (prose, mathematics), `L^0.55` (Python, C) and
`L^0.68` (prose, Lean), and stays near one for speech against mathematics. The variance of the evidence between
stretches of one class grows as `L^1.33` to `L^1.63` on all four, where independent octets give `L`. At `T = 1` and
`L = 256` the mean log share of the true class is −6.40 bits for prose against Lean; at the calibrating `T` it is
−0.37. The variance over twice the mean, the Gaussian form, is the right order on the three and wrong on the fourth.

**A unit known by its ports.** In the stack of section 3 a unit that has paid its level's price keeps its name, and
one that has not is named by the names of its first and last parts, read further down while that pair has not paid.
The share of units heard once at level two falls from 0.54–0.74 to 0.001–0.015, and at level three from 0.83–0.95
to 0.03–0.06. Founded pairs of adjacent names: 393 to 1000 at level one, 8 to 76 at level two. The names return,
and the neighbours of a name at level two carry almost no law. About seven units in ten at level two are named two
steps down, so part of the return is coarseness, and whether such a name predicts as well as a spelling is not
tested.

Read together: below the word the law is in neighbours; above it the law is in what is held across a span.

## 8. A hold over episodes, as an instrument

[`hold_episodes.py`](hold_episodes.py). Each stream is heard once and in order and each octet is priced before it is
learned. The law is counts of pairs over everything heard. The hold is the same counts since its episode began,
speaking over the law; its evidence is what it saves against the law alone, and when that sum has fallen from its
peak by more than the price of naming a cut (the binary places of the octets heard) it is released and the next
begins from what was heard since the peak. The twin is the same counts over the last `W` octets.

Bits an octet, one mebibyte:

| Stream | The law | Hold, in the law's own way | Hold, heard by count | Best window, heard by count | xz | bzip2 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| speech | 3.370 | 3.716 | 3.349 | 3.345 (4096) | 2.436 | 2.253 |
| prose | 3.986 | 4.174 | 3.860 | 3.848 (4096) | 2.611 | 2.449 |
| mathematics | 3.528 | 3.378 | 3.390 | 3.241 (256) | 2.193 | 2.072 |
| Python | 4.009 | 3.813 | 3.610 | 3.665 (256) | 1.554 | 1.650 |
| C | 3.653 | 3.271 | 3.280 | 3.207 (256) | 1.632 | 1.667 |
| Lean | 3.893 | 3.673 | 3.513 | 3.552 (256) | 1.635 | 1.662 |

The law is pairs of octets and no compressor; the comparison is along a row.

In the law's own way (an unseen successor keeps the share of the kinds seen) a hold's first count is heard at one
half; its say at one count came true at 0.11 to 0.31, and it is overconfident by 0.44 to 0.97 bits an octet. Heard
by count (for each binary place of the count it speaks from, the credit its say has earned over the times it spoke)
it is calibrated to within 0.12 bits and shorter than the law on all six. Against a window heard the same way it
wins on two streams, is within 0.4% on two and loses on two: the gain is in the hearing, not yet in the cut.

**Centred surprise.** `z` = the code length of the octet heard, less the entropy of the share dealt before it. For
a knower whose shares come true at their rates, `z` has mean nought given the past, so its sums over spans of `L`
have variance `L var z`. The inflation above that is law left to learn at that span; it needs no labels. At 4096
octets, the law against the law with its hold: speech 6.3 and 3.9, prose 58.5 and 28.1, mathematics 4.4 and 4.3,
Python 35.0 and 33.9, C 40.8 and 17.7, Lean 23.3 and 19.7. The variance grows as `L^1.22` to `L^1.55` under the law
and `L^1.16` to `L^1.45` with the hold. One level of hold over pairs carries part of the long memory and not all;
holds inside holds, and a class kept at release that returns with its material, are not tested.

## 9. Holds inside holds, classes that return, and turnover at every place

[`hold_nested.py`](hold_nested.py), one mebibyte, heard once and in order. (The prose stream is this repository's
own documents, this note among them, so its figures move in the third place between runs.)

**A chain of holds.** The second hold speaks over the first and the third over the second, each heard by count,
each released when its saving against the chain below has fallen from its peak by the price of naming a cut inside
its parent's episode. **The fair twin** is a chain of three fixed windows (65536, 4096 and 256 octets) heard the
same way. Bits an octet, over the pair law:

| Stream | The law | One hold | Three holds | Three windows | Every place, at one door |
| --- | ---: | ---: | ---: | ---: | ---: |
| speech | 3.370 | 3.349 | 3.348 | 3.345 | 3.344 |
| prose | 3.985 | 3.859 | 3.809 | 3.802 | 3.806 |
| mathematics | 3.528 | 3.390 | 3.291 | 3.254 | 3.255 |
| Python | 4.009 | 3.610 | 3.553 | 3.555 | 3.541 |
| C | 3.653 | 3.280 | 3.141 | 3.119 | 3.093 |
| Lean | 3.893 | 3.513 | 3.448 | 3.436 | 3.440 |

and over the law of triples (the successors of the last two octets, speaking over the pair law):

| Stream | The law | Three holds | Three windows | Every second place, at one door | xz | bzip2 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| speech | 2.763 | 2.782 | 2.755 | 2.743 | 2.436 | 2.253 |
| prose | 3.159 | 3.041 | 3.014 | 3.013 | 2.611 | 2.449 |
| mathematics | 2.772 | 2.394 | 2.424 | 2.402 | 2.193 | 2.072 |
| Python | 2.931 | 2.407 | 2.378 | 2.380 | 1.554 | 1.650 |
| C | 2.547 | 2.032 | 1.982 | 1.992 | 1.632 | 1.667 |
| Lean | 2.853 | 2.387 | 2.301 | 2.329 | 1.635 | 1.662 |

Each added hold shortens the code. Three fixed windows match or beat three holds on five streams of six, over pairs
and over triples: where a hold's cut falls earns nothing over a fixed period of turnover.

**Classes that return.** A hold whose peak saving passed the price keeps its counts as a class, and the next episode
takes the best kept class up again when it saves more on what was heard since the peak than the price of naming it.
One hold with such classes is longer than one hold without on all six (Python 3.714 against 3.610, C 3.454 against
3.280), with six to eight octets in ten heard under a class taken up again; inside a second hold it is within 0.7%
of two holds without.

**Tempered decisions.** Dividing a hold's fall, its peak saving and a class's score by the inflation of the hold's
own summed evidence at that span (the temperature of section 7) leaves 3 to 15 episodes in a mebibyte and a code
length equal to the law's (Python 4.008, prose 3.985): a hold that is not released is a second copy of the law. The
saving was in the turning over.

**Every binary place.** The counts of the last `2^j` octets for every `j`, no span chosen. One over another they are
overconfident by 0.20 to 0.48 bits of mean centred surprise and longer than three windows on all six. At one door
(each say heard in proportion to the rate its credit has earned, by the binary place of the count it speaks from,
the law's by how many others speak) they are shorter than three chosen windows on three streams and no more than
0.12% longer on the other three, and shorter than three holds on all six, with mean centred surprise from −0.14 to
+0.02.

**The long memory stays.** The variance of summed centred surprise grows as the span to the 1.22 to 1.55 under the
pair law, 1.31 to 1.53 under the law of triples, and 1.15 to 1.43 under turnover at every place. A stronger law
below raises the inflation at 4096 octets on five streams of six (Lean 23 to 48): what is left is not structure
inside words.

## 10. The long memory is two things

[`width_hold.py`](width_hold.py); the kernels are in `lean/HolonicsResearch/HNN/WidthSlope.lean`.

**The slope.** A share `p` heard at a width `β` is `p^β` over its sum. The code length of the octet heard has, at
`β = 1`, the slope (code length) − (entropy of `p`), which is the centred surprise `z` (`slope_at_one`), and the
curvature `ln 2 · V` with `V` the variance under `p` of `log2 p`. So `z` has mean nought given the past exactly when
the knower's width is right to first order; then its sums over a span have the variance of independent terms
(`centred_adds`). A variance that grows faster than the span is a width left wrong over that span, and a region of
mean slope `m` is worth about `m² / (2 ln 2 · V)` bits an octet.

**Tested.** Seven widths (`β = 2^(k/2)`, `k = −3..3`), each heard in proportion to the share it dealt over the last
`W` octets. One mebibyte; the power of the span that the variance of summed `z` grows as, and bits an octet:

| Stream | The pair law: power | with a width turning over 256 | over 64 | bits | with 256 | Every place at one door: power | with 256 | bits | with 256 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| speech | 1.23 | 1.11 | 0.52 | 3.370 | 3.370 | 1.15 | 1.07 | 3.344 | 3.345 |
| prose | 1.55 | 1.12 | 0.72 | 3.984 | 3.977 | 1.43 | 1.12 | 3.803 | 3.803 |
| mathematics | 1.22 | 1.07 | 0.63 | 3.528 | 3.529 | 1.15 | 0.99 | 3.255 | 3.257 |
| Python | 1.46 | 1.16 | 0.75 | 4.009 | 4.009 | 1.38 | 1.11 | 3.541 | 3.541 |
| C | 1.45 | 1.12 | 0.70 | 3.653 | 3.650 | 1.34 | 1.13 | 3.093 | 3.092 |
| Lean | 1.42 | 1.16 | 0.71 | 3.893 | 3.892 | 1.42 | 1.09 | 3.440 | 3.436 |

The summed slope of one block of 1024 octets is correlated with the next at +0.47 to +0.63 on five streams under the
pair law. A width that turns over every 256 octets takes the inflation at 4096 octets from 4–60 to 2–5 and the
power to within 0.16 of one; turning over every 64 it overshoots, and the sums grow slower than the span. The door's
mean centred surprise goes from as low as −0.14 bits to within 0.05. The code length moves by at most 0.35%: the
best single width of each block of 256, chosen knowing the block, is worth at most 0.017 bits an octet. The long
memory of centred surprise is a width wrong by region, and it is worth almost nothing in code length.

**Not the temperature of a held choice.** With each class's law heard at a width that turns over, the calibrating
temperature of section 7 is unchanged: prose against Lean, 2.0, 4.0, 9.5, 32 and 108 at spans of 4, 16, 64, 256 and
1024 octets, with or without, and a mean log share of −6.4 bits at 256 when the evidence is added as it stands. The
stretches that point the wrong way are what they say they are: 379 of the 2047 stretches of 256 octets of the Lean
stream point at prose, 89% of those hold a backtick (41% of all do), and 62% lie in runs of four or more, the
longest eighteen; they are documentation written inside the source. The evidence is right about the stretch and
wrong about the label. That temperature is the class's own composition, episodes of another kind inside it, and no
width of a knower removes it.

## 11. Where the code length is: the price of founding

[`cell_depth.py`](cell_depth.py), one mebibyte, heard once and in order. A cell is a context, the last `d` octets;
the cell one octet deeper is a candidate of its parent and is founded when it pays the price; every founded cell on
the path of the present context speaks at one door with the law of single octets. Cells are not dissolved. This is
an instrument for finding where code length lies; it is a context model of the classical kind and not a design.

**Depth.** Bits an octet with the depth capped, at the price (the binary places of the octets heard, paid in
hearings):

| Stream | Depth 1 | 2 | 3 | 4 | 6 | 8 | Uncapped | Deepest cell |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| speech | 3.393 | 2.830 | 2.485 | 2.393 | 2.374 | 2.372 | 2.372 | 12 |
| prose | 4.017 | 3.310 | 2.948 | 2.884 | 2.873 | 2.872 | 2.872 | 17 |
| mathematics | 3.556 | 2.855 | 2.545 | 2.457 | 2.434 | 2.432 | 2.432 | 19 |
| Python | 4.032 | 3.020 | 2.459 | 2.316 | 2.273 | 2.266 | 2.258 | 28 |
| C | 3.678 | 2.624 | 2.288 | 2.208 | 2.173 | 2.165 | 2.155 | 54 |
| Lean | 3.917 | 2.954 | 2.422 | 2.312 | 2.273 | 2.269 | 2.267 | 33 |

Past six octets a cap changes the code length by less than one part in a hundred.

**The price.** Depth capped at 16; cells founded ; bits an octet.

| Stream | The price, in hearings | A quarter | Heard twice | Heard twice, founded with the counts kept as a candidate | One bit of saved code length, with its counts |
| --- | --- | --- | --- | --- | --- |
| speech | 25866 ; 2.372 | 103881 ; 2.214 | 370190 ; 2.148 | 370190 ; 2.110 | 95141 ; 2.209 |
| prose | 13842 ; 2.872 | 59859 ; 2.620 | 195598 ; 2.517 | 195598 ; 2.453 | 61306 ; 2.530 |
| mathematics | 17350 ; 2.432 | 73664 ; 2.212 | 256392 ; 2.114 | 256392 ; 2.059 | 75864 ; 2.153 |
| Python | 27716 ; 2.259 | 112930 ; 1.940 | 366908 ; 1.780 | 366908 ; 1.697 | 132739 ; 1.804 |
| C | 25431 ; 2.156 | 105995 ; 1.916 | 368162 ; 1.789 | 368162 ; 1.724 | 118416 ; 1.811 |
| Lean | 26791 ; 2.267 | 114211 ; 1.960 | 391821 ; 1.803 | 391821 ; 1.721 | 132107 ; 1.821 |

The code shortens at every lowering of the price, by 9% to 21% from the price to the second hearing and by 11% to
25% when the cell is founded with the counts it kept. A price paid in saved code length (a candidate is founded
when what it would have saved, speaking over the share actually dealt, passes the price in bits) is shorter than a
price paid in hearings at an equal number of cells on five streams of six, by 1.5% to 5%, and 0.6% longer on
speech.

**Founding by shared count** (section 7) founds fewer cells and is longer at the price on all six (Python 10845
cells and 2.483 against 28011 and 2.258); founded at the second hearing and heard one over another it is longer
than a cheaper price at an equal number of cells on five of six. What returns on a fresh placement is not what
shortens the code: a clumped cell earns while its clump lasts.

**Hearing.** At the price, one cell over another (an unseen successor keeping the share of the kinds seen) is
shorter than one door by 1.9% to 5.0%; at the second hearing, where counts are thin, one door by earned credit is
shorter by 5.8% to 10.1%.

**The whole stack.** Cells founded at the second hearing with their counts, and the counts of the last `2^j` octets
for every `j`, at one door:

| Stream | Bits an octet | xz | bzip2 | Against the better |
| --- | ---: | ---: | ---: | ---: |
| speech | 2.118 | 2.436 | 2.253 | −6.0% |
| prose | 2.424 | 2.606 | 2.443 | −0.8% |
| mathematics | 2.029 | 2.193 | 2.072 | −2.1% |
| Python | 1.685 | 1.554 | 1.650 | +8.4% |
| C | 1.676 | 1.632 | 1.667 | +2.8% |
| Lean | 1.686 | 1.635 | 1.662 | +3.1% |

Turnover adds 1% to 3% over these cells on five streams, where over the pair law it added up to 15%: cheap deep
cells do most of what the windows did. Not tested: dissolving cells, so the count of cells here only grows, to one
for every three octets.

## 12. Dissolution

[`cell_depth.py`](cell_depth.py) `--dissolve` and `--horizon`, one mebibyte. Cells are founded at one bit of saved
code length, with their counts; a cell with a founded cell beneath it is never dissolved. Mean cells alive over the
stream ; bits an octet.

| Stream | Founded dear and kept (a quarter of the price) | Weighed against the price as its age doubles | Its own clock | One ratio, an eighth | A budget of 16384: longest unheard | least saving |
| --- | --- | --- | --- | --- | --- | --- |
| speech | 18464 ; 2.287 | 16 ; 3.601 | 16458 ; 2.429 | 18314 ; 2.342 | 16059 ; 2.309 | 16065 ; 2.341 |
| prose | 14135 ; 2.619 | 31 ; 4.342 | 16469 ; 2.646 | 10671 ; 2.716 | 15261 ; 2.604 | 15252 ; 2.640 |
| mathematics | 15873 ; 2.254 | 32 ; 3.916 | 18530 ; 2.316 | 13438 ; 2.329 | 15798 ; 2.244 | 15803 ; 2.283 |
| Python | 16531 ; 2.064 | 46 ; 4.044 | 20785 ; 2.022 | 18874 ; 2.024 | 16504 ; 1.994 | 16502 ; 2.082 |
| C | 13689 ; 2.028 | 71 ; 3.592 | 14869 ; 1.975 | 17098 ; 1.906 | 16326 ; 1.866 | 16332 ; 1.912 |
| Lean | 15684 ; 2.068 | 58 ; 4.047 | 19847 ; 1.978 | 20105 ; 1.959 | 16384 ; 1.917 | 16389 ; 2.015 |

**Weighed against the price.** A cell is weighed each time its age doubles and dissolved when the last half of
its life saved less than the price at that age. Nearly every cell is dissolved (16 to 71 alive on the mean) and the
code is as long as the pair law's or longer. The saving of the economy is in very many cells that each save little; a
price asked of each cell dissolves all of it.

**Its own clock.** A cell's clock is its mean return time. A silence of `k` return times is `k log2 e` bits of
evidence that it no longer returns as it did; the cell is dissolved when that passes the price. At an equal number
of cells it is shorter than cells founded dear and kept on the three code streams, by 1% to 2.6%, and longer on
speech, prose and mathematics.

**One ratio.** A cell is dissolved when it has not been heard for more than `2^-k` of the octets heard so far.
Shorter than dear-and-kept on the code streams by 1% to 7%, longer on the other three by 1% to 4%. At an eighth,
between 27 and 59 thousand cells are founded again after being dissolved.

**A budget, as a probe.** Dissolving the longest unheard is shorter than dissolving the least saving on all six,
by 1.4% to 4.9% at 16384 cells, and at that budget it equals dear-and-kept on speech and is shorter on the other
five, by 0.2% to 7%. Neither rule without a cap reaches it.

Read together: what should decide a cell's dissolution is how long it has gone unheard, not what it has saved;
founding cheap and dissolving freely pays on the streams that are episodic and costs a little on those that are law.

What a founded cell saves at a hearing is, here and below, the share dealt to the octet heard with the cell at the
door over the share that would have been dealt without it. (A first reading of this section used a poorer measure,
what the cell's counts would add over the share already dealt; the two columns that depend on it, weighed and least
saving, are from the corrected run.)

## 13. Why dissolution costs where it costs, and what no rule without a cap can match

`cell_depth.py --why`, one mebibyte, cells founded at one bit saved.

**Where the saving is earned.** Each hearing of a founded cell, placed by the silence before it as a share of the
octets heard; and what a cell remembers: from its first return after a silence of more than an eighth, what its
whole counts saved beside what the counts heard since its last return would have saved alone.

| Stream | Hearings after a silence of more than an eighth | Share of all saving earned at them | Whole counts over fresh counts, as a share of all saving |
| --- | ---: | ---: | ---: |
| speech | 3.1% | 24.7% | +27.4% |
| prose | 3.6% | 11.2% | +8.4% |
| mathematics | 3.7% | 12.0% | −0.6% |
| Python | 3.1% | 11.5% | −6.5% |
| C | 1.9% | 5.0% | −25.6% |
| Lean | 2.5% | 7.0% | −16.9% |

A hearing after a long silence is worth three to eight times a common one. On speech a quarter of the saving is
earned there and what a cell remembers is worth another quarter; a rule that dissolves for silence gives up both.
On C and Lean little is earned there, and a cell speaking only from the counts since its last return would have
saved more: what it remembered had gone stale. That is why dissolution pays on code and costs on speech.

**The rule of one ratio is the probe with an allowance that grows.** The probe with a budget of the octets heard
over `2^c`, dissolving the longest unheard, lies on the curve of the rule of one ratio (speech 17417 cells and
2.346 against 18314 and 2.342; Python 17420 and 2.047 against 18874 and 2.024; C 17414 and 1.913 against 17098 and
1.906). The flat probe is shorter than the growing one at an equal mean number of cells by 1.6% to 3.8%: it holds
more cells early, when the stream is short and each cell is worth most. That is the whole of the gap. A rule whose
cells grow with the stream cannot close it at an equal mean, whatever it selects.

**Selecting better than the longest unheard** was tried two ways and did not succeed. Sparing a cell whose whole
counts have saved more than its fresh counts is shorter than the plain ratio by at most 0.7% on speech and
mathematics, level on prose and longer on the code streams. A dearer founding with the gentlest ratio returns to
the curve of cells founded dear and kept on speech and does not pass it.

## 14. A rate read on turnover and on what is written

`cell_depth.py --rate`, one mebibyte. Code length cannot set how freely cells are dissolved: more cells always
shorten the code. Two other readings.

**Is a silent cell heard again before the stream doubles?** Cells founded at one bit saved and kept. At half the
stream each cell's silence is noted as a share of the octets heard; the share of those cells heard again in the
second half, and (in brackets) the bits each saved there on the mean.

| Stream | Silent more than a half | A quarter to a half | An eighth to a quarter | A 16th to an eighth | Cells founded in the second half |
| --- | ---: | ---: | ---: | ---: | ---: |
| speech | 0.58 (0.7) | 0.82 (1.0) | 0.91 (1.2) | 0.94 (1.5) | (0.5) |
| prose | 0.43 (0.8) | 0.55 (1.0) | 0.80 (1.6) | 0.75 (2.8) | (1.2) |
| mathematics | 0.57 (0.9) | 0.75 (1.2) | 0.85 (1.2) | 0.90 (1.5) | (0.8) |
| Python | 0.44 (0.8) | 0.65 (1.3) | 0.72 (1.3) | 0.82 (1.5) | (1.3) |
| C | 0.41 (0.6) | 0.46 (0.8) | 0.70 (1.1) | 0.85 (1.5) | (1.4) |
| Lean | 0.30 (0.5) | 0.43 (0.7) | 0.59 (0.9) | 0.57 (0.8) | (1.7) |

The rule this gives needs no number beyond a half and a doubling: a cell is dissolved at the silence past which
cells have been less likely than not to be heard again before the stream doubled. On these streams that is never
for speech and mathematics, a half of the stream for prose and Python, and a quarter for C and Lean. The second
reading in the table agrees in order and is stricter on code: a silent cell is worth keeping while cells of its
silence have saved at least what a newly founded cell saves (C past an eighth, Lean past a 16th).

**What it writes.** 8192 octets written from the economy as it stands at the end, after the last 64 octets heard,
nothing learned while writing; the octet written is the one at the point `((i + 1)^2 × 0.618…) mod 1` of the share
dealt, a fixed sequence with no draw and no seed. Share of written words that were heard:

| Stream | Kept, at one bit | Kept, at the price | Ratio a half | A quarter | An eighth | A 16th | A 64th |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| speech | 0.56 | 0.48 | 0.55 | 0.53 | 0.53 | 0.51 | 0.45 |
| prose | 0.40 | 0.35 | 0.43 | 0.35 | 0.35 | 0.32 | 0.27 |
| mathematics | 0.60 | 0.47 | 0.57 | 0.56 | 0.54 | 0.47 | 0.42 |
| Python | 0.50 | 0.43 | 0.51 | 0.48 | 0.46 | 0.40 | 0.37 |
| C | 0.66 | 0.59 | 0.64 | 0.63 | 0.60 | 0.57 | 0.58 |
| Lean | 0.68 | 0.59 | 0.66 | 0.64 | 0.62 | 0.58 | 0.47 |

No more than 6% of any write lies inside a verbatim copy of 24 octets or more, and 1% inside a repeat. What is
written agrees with the code length: more cells write more words, a ratio of a half is within 0.03 of keeping
everything, and cells founded dear and kept (five to nine thousand of them) write about as the ratio of a 32nd
does with as many. It does not set a rate of its own. Speech, kept at one bit, begins: `PLERE GO TOWHE DID HE WOOF OTHIS I WAS TREMBLINKS THAN BY HOUSTACHER
HER HER BEDROOPETT I WASSIS OF PASSING THE RUN DOWN`.

## 15. Units named by their ports, beside the cells

[`unit_contexts.py`](unit_contexts.py), one mebibyte. The base is the cell economy of section 11, cells founded the
second time they are heard with their counts. A unit is a run of octets between separators, and the separators are
read from the first `2^18` octets as the octets whose neighbours are most diverse and least tied (space and newline
for speech; space, newline and hyphen for prose; space for mathematics and C; space and hyphen for Python; space and
backtick for Lean). Three knowers over units join the door: *begun*, the octets of the unit so far; *spelt*, the
unit before by its spelling with the octets so far; *ported*, the unit before by its name with the octets so far,
where a unit heard more often than the price has its spelling for a name and any other is named by its first octet
and its last.

| Stream | The cells alone | With begun | Begun and spelt | Begun and ported | All three | xz | bzip2 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| speech | 2.110 | 2.048 | 2.036 | 2.031 | 2.027 | 2.436 | 2.253 |
| prose | 2.449 | 2.379 | 2.374 | 2.369 | 2.368 | 2.599 | 2.440 |
| mathematics | 2.059 | 2.035 | 2.028 | 2.019 | 2.018 | 2.193 | 2.072 |
| Python | 1.697 | 1.683 | 1.672 | 1.667 | 1.665 | 1.554 | 1.650 |
| C | 1.724 | 1.714 | 1.709 | 1.694 | 1.694 | 1.632 | 1.667 |
| Lean | 1.721 | 1.707 | 1.699 | 1.691 | 1.690 | 1.635 | 1.662 |

Units shorten the code by 1.7% to 3.9% over the cells. Most of it on speech and prose is the unit begun (2.9%);
the unit before adds 0.2% to 1.2%. Named by its ports the unit before does better than by its spelling on all six
streams, by 0.2% to 0.9% of the code length, and with it at the door the spelling adds at most 0.2% more. A unit too rare
to have a name of its own still says something through its first and last octets, and its spelling says nothing
until it has been heard again.

**The rule run as it would run** (`cell_depth.py --self`). At each doubling of the octets heard the economy notes
every cell's silence; at the next it reads which silences were less likely than not to end (a cell dissolved and
founded again counts as heard), and dissolves at the shortest such silence until the doubling after. Mean cells
alive ; bits an octet, beside everything kept:

| Stream | Ratios it chose, from 2048 octets on | Setting its own ratio | Everything kept |
| --- | --- | --- | --- |
| speech | none at every doubling | 49569 ; 2.209 | 49569 ; 2.209 |
| prose | none ×3, a half ×2, none ×3, a half | 31580 ; 2.533 | 32878 ; 2.526 |
| mathematics | none, a half, a quarter, none ×3, a half ×3 | 34567 ; 2.177 | 39985 ; 2.153 |
| Python | none ×3, an eighth, a half, none ×3, a half | 60111 ; 1.836 | 69747 ; 1.804 |
| C | a half ×2, none ×4, a quarter, an eighth, none | 29818 ; 1.854 | 60938 ; 1.811 |
| Lean | none, a half, none ×5, a half, a quarter | 41918 ; 1.837 | 67361 ; 1.821 |

It dissolves nothing on speech. On C and Lean it frees a half and two fifths of the cells for 2.4% and 0.9% of the
code length, and at that number of cells it is shorter than cells founded dear and kept by 2.7% and 2.8%; on Lean
it is about level with the flat probe. The ratio it chooses moves from one doubling to the next.

## 16. Binding as counts on open paths

[`binding_paths.py`](binding_paths.py), on the two arms of the crossed-convention stream: the same 512 KiB, except
that in 56 lines of the form `Mara gave the ring to Toma. … holder(ring)=` one arm is taught to answer with the giver
and the other with the receiver. The base is the cell economy with the unit knowers of section 15. That a line ends at
a newline is told to the instrument; the separator rule finds the space on these streams and not the line's end.

A frame is the last one, two or three octets; a place is the first, second, … unit of the present line. For each
frame and place two counts are kept: how often the model stood at that frame with that place filled, and how often
the octet then heard was the first octet of the unit at that place. A path whose second count is not nought says
that octet, heard at the door at the rate paths of its standing have earned; a unit of the line once begun again
says each next octet of itself. Nothing says which frame goes with which place.

After each stream is heard, with nothing more learned, the probes are read: the share dealt to the giver's name and
to the receiver's after the question. The odds are the binary logarithm of the ratio of those shares, and the
crossed effect on odds is half the difference of the two arms' odds, in which what both arms remember of a line
cancels.

| Probes | Count | Paths | Odds of the giver, giver-arm | receiver-arm | Crossed effect on odds | Probes crossed the right way |
| --- | ---: | --- | ---: | ---: | ---: | ---: |
| the taught lines | 56 | without | +0.47 | −0.53 | +0.50 | 44 |
| the taught lines | 56 | with | +0.75 | −0.53 | +0.64 | 52 |
| new pairs, one word between | 16 | without | 0.00 | 0.00 | 0.00 | 8 |
| new pairs, one word between | 16 | with | +1.65 | −1.06 | +1.36 | 16 |
| new pairs, 63 words between | 16 | without | 0.00 | 0.00 | 0.00 | 8 |
| new pairs, 63 words between | 16 | with | +1.65 | −1.06 | +1.36 | 16 |

A knower that counts what follows a context deals the two names of a new pair the same share exactly. With counts
on paths from the frame to a place, the taught name has the larger odds in every new pair, by the same amount with
one word between or 63: the place is counted from the line's start, so the distance to the question does not enter.
The code length rises from 0.331 to 0.339 bits an octet, since most paths counted say nothing of use. Where the
thing asked about was answered in a taught line, that remembered answer still takes the largest share in both arms.
Not tested: two bindings in one line, and finding the line's end.

## 17. Binding with nothing told, in lines, code and the senses

[`binding_marks.py`](binding_marks.py). The instrument of section 16 was told where a line ends. This one is told
nothing. An echo is a run of three or more octets that repeats an earlier run, and its source is where that earlier
run began. When an echo begins, the model looks back at where it came from and counts, for the frame it began at (the
last one to three octets), each way it could have been pointed to: by a landmark (the source is where the last
occurrence of a context of one to three octets ended), or by an anchor (the source lies a fixed number of octets
from the source of one of the last two echoes, among those echoed since the frame was last stood at). A way counted
twice or more, and at an eighth of its standings, says the octet it points to when the model stands at that frame
again, heard at its own rate there times what the door has learned to give pointing of that rate.

Five crossed tests, each two streams alike but for what one kind of line is taught to answer, the first of two
things or the last; each heard once, then read with nothing more learned. The crossed effect is half the difference
of the two arms' odds (the binary logarithm of the share of the first answer over the last), on probes never heard.

| Test | Probes | Without pointing: crossed effect | crossed the right way | With pointing: crossed effect | crossed the right way | Bits an octet, without and with |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| lines: new pairs, one word between | 16 | 0.00 | 8 | +2.77 | 16 | 0.331, 0.351 |
| lines: new pairs, 63 words between | 16 | 0.00 | 8 | +2.75 | 16 | |
| two gifts in a line, asked of the first | 32 | −0.21 | 15 | +2.50 | 32 | 0.415, 0.434 |
| two gifts in a line, asked of the second | 32 | +0.32 | 17 | +2.82 | 32 | |
| code: variables named in the other order | 18 | +0.59 | 13 | +13.79 | 18 | 0.483, 0.492 |
| code: named in the order set | 14 | +0.40 | 8 | +7.64 | 14 | |
| sight: rows of drawings never heard | 32 | −0.68 | 11 | +24.28 | 32 | 2.741, 2.597 |
| sound: samples of voices never heard | 32 | −0.01 | 16 | +38.66 | 32 | 3.773, 3.426 |

What she counted where the question ends: in the lines, taught the giver, "what followed the last newline" (8 of 8
standings); taught the receiver, "what followed the last `to `" (8 of 8). She found the start of a line, and the
word that marks the receiver, from the counts. With two gifts, taught the giver, "what stood fourteen octets before
the source of the thing just named" (224 of 285 at `)=`, 78 of 78 at `p)=`); taught the receiver, "four octets after
its end" (224 of 285, 78 of 78). In sound, "what followed the last mark before the two runs" (66 of 68) against "what
followed the mark between them" (68 of 68).

Every probe of every test is crossed the right way, on names, variables, drawings and voices never heard, and the
instrument is the same in all of them. Two bindings in one line do not interfere: each question gets the answer of
its own gift. A first reading of this section had two gifts half holding and code showing an effect without
pointing; both were faults of the test makers, which tied each thing to one name, and made each variable's letters
follow from another's, in the lines taught. With the names, things and letters drawn apart the knower without
pointing is at chance on both. Keying the door's hearing of pointing by how sure the deepest cell is of what
follows was tried and adds nothing (two gifts 32 and 32 either way, lines +1.94 against +2.78), so it is left out.
The figures are of the instrument as it stands after section 18, which changed which runs begun again are kept.


## 18. Returns that come back changed

`binding_marks.py --gap --near`. The sight and sound tests again, with the run returning changed: every third octet
moved one step, a point of the drawing turned or a sample one level up or down, in the lines taught and (at another
phase) in the probes. An exact echo then never forms in a return, and binding falls to chance. Three repairs, each
run alone:

* **by pools**: an echo may be three octets of the periodic table's pools (`periodic_table.py`, learned from the
  stream), and a pointing or a run begun again also says, apart, any octet of the pool of the octet it points to;
* **passing over**: an echo may be three of the last four octets as heard before at the same spacing, one place
  passed over; its ways are counted, and heard, apart;
* **held**: a run begun again is followed through misses while they are fewer than half, and a run held through a
  miss is heard at the door by the two octets before the place it began.

Crossed effect on odds ; probes crossed the right way, of 32:

| Test | Without pointing | Exact | By pools | Passing over | Passing over, runs held |
| --- | --- | --- | --- | --- | --- |
| sight, returned changed | +0.32 ; 16 | +0.31 ; 16 | +0.26 ; 17 | +0.48 ; 18 | +2.60 ; 19 |
| sound, returned changed | +0.11 ; 16 | +0.14 ; 18 | +1.69 ; 18 | +3.23 ; 24 | +14.85 ; 26 |
| sight, returned as heard | −0.68 ; 11 | +24.28 ; 32 | +17.56 ; 30 | +23.54 ; 32 | +22.95 ; 32 |
| sound, returned as heard | −0.01 ; 16 | +38.66 ; 32 | +31.74 ; 32 | +38.45 ; 32 | +37.55 ; 32 |

With runs held, on the tests of section 17: lines 15 and 15 of 16, two gifts 31 and 32 of 32, code 18 of 18 and 14
of 14; code length 0.351 to 0.362 bits an octet on the lines, 0.492 to 0.500 in code, and 3.917 to 3.768 in sound
returned changed.

A first run of this section had held runs costing code (13 of 18 and 7 of 14): old runs held through misses filled
the four places kept for runs begun again, and the run pointing had just begun was dropped. Runs pointing has just
begun are now kept first, then those missed least, then the longest.

Read together. What restores binding under change is holding a run through misses, not finding octets alike: the
pools join octets that stand in each other's place in context, and a changed return does not put one pooled octet
in another's place; they cost 0.07 to 0.33 bits an octet on the returns as heard. Holding is a tolerance, and it
costs 3% of code length on text, where a run that misses is usually another run. Sight returned changed stays near
chance (19 of 32): the rows of drawings share many octets, so the places where the two runs differ and are not
changed are few.

**Agreement over a span.** Why sight stayed near chance: an echo that passes over a place finds its source as the
last place the same octets stood, and drawings use few octets, so that place is usually another drawing. At the
mark where the answer begins the way of pointing was counted 6 times in 86 standings and never spoke (in sound, 22
in 68). So an echo is founded instead by agreement over a span (`--span`): every recent place the last two octets
stood (the last eight) is a source on trial, followed for eight octets, and founded if it agreed in more places
than it missed by two or more, the one that agreed most where several began at one place; runs are held through
misses, and a pointing begins a run even where its first octet misses.

| Test | Probes | Passing over, runs held | By agreement over a span | Bits an octet, exact pointing and by agreement |
| --- | ---: | --- | --- | --- |
| sight, returned changed | 32 | +2.60 ; 19 | +13.71 ; 32 | 3.006, 2.932 |
| sound, returned changed | 32 | +14.85 ; 26 | +19.75 ; 32 | 3.897, 3.713 |
| sight, returned as heard | 32 | +22.95 ; 32 | +19.67 ; 30 | 2.587, 2.657 |
| sound, returned as heard | 32 | +37.55 ; 32 | +37.06 ; 32 | 3.423, 3.472 |
| lines, new pairs (both lags) | 32 | +3.29 ; 30 | +3.03 ; 32 | 0.351, 0.372 |
| two gifts (both questions) | 64 | +2.82 ; 63 | +2.71 ; 64 | 0.434, 0.453 |
| code (both orders) | 32 | +8.73 ; 32 | +9.09 ; 31 | 0.492, 0.512 |

(Crossed effect on odds, meaned over the probes ; probes crossed the right way. Bits an octet are meaned over the
two arms.) With agreement
over a span every test is crossed the right way in 30 to 32 probes of 32 and 64 of 64, and code in 31 of 32; the
returns that come back changed have the shortest code of any hearing tried. It costs 4% to 6% of code length on text
and code, and 2% on the returns as heard.

## 19. Founding by saving, and tolerance by count

`binding_marks.py --modes`. Two rules of section 18 were fixed numbers: a source on trial founded when it agreed in
more places than it missed by two, and a run held through misses while they are fewer than half.

**Founding by saving.** A source on trial is founded when what it would have saved, said at an even share with the
door (`log2((p + 1)/2p)` where it agrees, `−1` where it misses, `p` the share the door dealt), passes the price of
naming it among the sources tried at that place, `log2` of their number and at least one bit; it is dropped when it
has lost as much. **Keeping by saving**, written two ways (a run kept while what it has saved since it began has not
fallen a bit below nought; released when it falls from its peak by the price of naming one run among those kept), is
worse than the rule of misses: 0.398 bits an octet on the lines against 0.368. What a run saves on common octets keeps
wrong runs alive in text.

**Where the cost on text comes from**, with founding by saving (bits an octet on the lines; exact pointing alone
0.351):

| Runs held through misses | Runs begun on a miss | Lines | Sight returned changed, right way of 32 | Sound returned changed |
| --- | --- | ---: | ---: | ---: |
| yes | yes | 0.368 | 32 | 32 |
| yes | no | 0.365 | 31 | 27 |
| no | yes | 0.356 | 25 | 29 |
| no | no | 0.349 | 22 | 25 |

Founding by saving costs nothing on text; holding is the cost and is what the changed returns need.

**Tolerance by count.** A run is held through a miss only where, in what was heard, runs begun at the same place (the
two octets before it) and held through as many misses have agreed again at the next octet at least as often as not
(one agreeing and one not before anything is heard, so that the count can begin); a run is begun on a miss by the same
count. Crossed effect ; right way round ; bits an octet, beside exact pointing and unconditional holding:

| Test | Exact pointing | Held, misses fewer than half | Held where holding has come true |
| --- | --- | --- | --- |
| lines, new pairs (32) | +2.79 ; 32 ; 0.351 | +3.07 ; 32 ; 0.368 | +3.02 ; 32 ; 0.349 |
| two gifts (64) | +2.70 ; 64 ; 0.434 | +2.65 ; 64 ; 0.449 | +2.69 ; 64 ; 0.430 |
| code (32) | +11.09 ; 32 ; 0.492 | +9.54 ; 32 ; 0.506 | +11.24 ; 32 ; 0.489 |
| sight, as heard (32) | +24.28 ; 32 ; 2.588 | +20.63 ; 30 ; 2.645 | +23.10 ; 32 ; 2.598 |
| sound, as heard (32) | +38.66 ; 32 ; 3.423 | +36.26 ; 32 ; 3.474 | +38.70 ; 32 ; 3.437 |
| sight, returned changed (32) | +0.31 ; 16 ; 3.006 | +12.86 ; 32 ; 2.961 | +5.74 ; 30 ; 2.966 |
| sound, returned changed (32) | +0.14 ; 18 ; 3.897 | +19.00 ; 32 ; 3.718 | +10.64 ; 32 ; 3.773 |

With founding by saving and tolerance by count every test is crossed the right way (sight returned changed in 30 of
32) and the code length on text, two gifts and code is at or below that of exact pointing alone: the cost of section
18 is recovered. What is given up is part of the crossed effect on the changed returns, where holding is learned
from fewer records than unconditional holding assumes.

**The lost half, tried three ways.** With tolerance by count the changed returns keep about half the crossed effect
that holding everywhere gives. Three ways of reading the record were tried (crossed effect ; right way round, of 32):

| Record of holding | Sight returned changed | Sound returned changed | Lines: bits an octet |
| --- | --- | --- | ---: |
| kept by the two octets before the run began (as above) | +5.74 ; 30 | +10.64 ; 32 | 0.349 |
| the same, backing off to one octet or none where fewer than four | +1.51 ; 22 | +6.85 ; 26 | 0.349 |
| kept by the eighths of the pointing that began the run | +1.51 ; 22 | +3.32 ; 25 | 0.349 |
| kept by the two octets before, of runs that have agreed at least once | +7.99 ; 31 | +10.85 ; 31 | 0.351 |
| (held everywhere while misses are fewer than half) | +12.86 ; 32 | +19.00 ; 32 | 0.368 |

Pooling the record, by shorter places or by pointing, brings in the runs held through misses elsewhere in the
stream, which seldom agree again, and holding is switched off where it is wanted. Counting only runs that have agreed
once keeps out runs begun on a miss by poor pointing and recovers a little. The rest is not recovered: where the
answer begins the record is thin, and a learner that cannot yet tell whether a return will be changed pays either on
text or on the changed returns.

## 20. One learner for every kind

`binding_marks.py --mixed`: each arm's streams of the seven tests (lines, two gifts, code, sight and sound as heard and
returned changed) cut into 64 pieces at their own ends and laid in turn into one stream of 1,437,672 octets, so that
one learner hears text, code, drawings and voices together and is asked every test's probes. Probes crossed the right
way round ; crossed effect:

| Probes | Without pointing | Exact pointing | Held, misses fewer than half | Held where holding has come true |
| --- | --- | --- | --- | --- |
| lines, new pairs (32) | 16 ; 0.00 | 31 ; +1.89 | 30 ; +1.95 | 30 ; +1.94 |
| two gifts (64) | 29 ; −0.06 | 62 ; +1.69 | 61 ; +1.74 | 62 ; +1.74 |
| code (32) | 19 ; +0.74 | 18 ; +0.64 | 18 ; +0.53 | 18 ; +0.59 |
| sight, as heard (32) | 11 ; −0.93 | 32 ; +18.46 | 30 ; +15.93 | 32 ; +17.98 |
| sound, as heard (32) | 17 ; +1.00 | 32 ; +36.73 | 32 ; +29.64 | 32 ; +35.36 |
| sight, returned changed (32) | 17 ; +1.07 | 21 ; +2.88 | 31 ; +21.67 | 25 ; +6.81 |
| sound, returned changed (32) | 20 ; +0.69 | 23 ; +4.33 | 32 ; +30.67 | 26 ; +5.56 |
| bits an octet | 0.364 | 0.378 | 0.389 | 0.376 |

Lines, two gifts and the senses as heard hold in the one learner. Code does not: the question ends `-> `, as many lines
of the other streams do, and a way of pointing counted there is drowned in their standings and falls below an eighth
of them. With frames up to six octets the variables named in the other order come back (17 of 18, +6.50) and those
named in the order set do not (10 of 14), at 0.393 bits an octet. In the one stream holding everywhere is what the
changed returns need (31 and 32 of 32, against 25 and 26 with tolerance by count), at 3% of code length: the records
of holding are now kept among the runs of every kind, and the runs held through misses in text, which seldom agree
again, switch holding off where the returns are changed.

Read together: each fixed length and fraction that held in a stream of one kind is wrong in a stream of many. The
frame a way of pointing is counted at should deepen where its count pays, as a cell does, and the record of holding
should be kept where the run began at a depth that separates the kinds. Neither is tried yet.

## 21. Frames and records that deepen

`binding_marks.py --frames F`, modes 16 to 19. Why code fails in the one learner: not for want of its way. The way
that answers it (the value nine octets before where the second name was set) still speaks at the question's frame,
655 of 1,783 standings against 220 of 743 alone. Three ways of letting frames and records deepen where their counts
pay were tried. Probes crossed the right way round (crossed effect), and bits an octet:

| | Frames | Lines (32) | Two gifts (64) | Code (32) | Sight returned changed (32) | Sound returned changed (32) | Bits an octet |
| --- | ---: | --- | --- | --- | --- | --- | ---: |
| one learner, tolerance by count | 3 | 30 (+1.9) | 62 (+1.7) | 18 (+0.6) | 25 (+7.5) | 26 (+5.6) | 0.376 |
| the same, frames to eight, all speaking | 8 | 32 (+2.4) | 61 (+2.1) | 26 (+4.2) | 25 (+6.8) | 26 (+4.7) | 0.395 |
| only the deepest frame with a speaking way speaks | 8 | 28 (+1.5) | 49 (+1.1) | 26 (+2.2) | 30 (+19.4) | 31 (+15.8) | 0.430 |
| all frames speak, the record of holding at the longest frame stood at twice | 3 | 30 (+2.1) | 60 (+1.9) | 19 (+0.5) | 29 (+22.0) | 31 (+16.1) | 0.400 |
| the same | 8 | 32 (+3.2) | 62 (+2.7) | 19 (+0.5) | 30 (+19.4) | 31 (+14.7) | 0.437 |
| each test alone, tolerance by count | 3 | 32 (+3.1) | 64 (+2.7) | 32 (+11.2) | 31 (+8.0) | 31 (+10.8) | 0.351 on lines |
| each test alone, the record at the longest frame | 3 | 32 (+3.2) | 64 (+2.8) | 31 (+9.8) | 32 (+11.6) | 31 (+12.1) | 0.380 on lines |

The ways that speak at a frame were first kept as a set, whose order follows the hashing of its members and so
changed from run to run, and with it a probe or two; they are now kept in the order they were founded, and two runs
under different hash seeds agree exactly. The table above is from after the fix; figures of sections 17 to 20 are
from before it and may differ from a rerun by a probe or two.

Frames up to eight octets bring code back in the one learner (26 of 32) at 5% of code length. Letting only the
deepest frame speak is worse: ways founded at deep frames on two counts point wrongly. Keeping the record of holding
at the longest frame stood at twice brings the changed returns back (29 to 32 of 32) and, because it holds more often,
brings back the cost on text (0.380 against 0.351 alone) and loses code in the one learner again. Where the record is
kept does not remove the trade: every rule that holds more often pays on text and code, and every rule that holds
less loses the changed returns. What the learner lacks is word, before a run returns, of whether things of this kind
return changed; a count that separates the kinds by their frames is not enough when the kinds share frames.

## 22. Kind as a founded, held class

Mode 20. A kind is a class of stretches founded from the stream by the octets they use. Each kind speaks its share of
the octet (its counts, half an octet's count added to each), and a new kind would speak as the last 64 octets do. The
evidence for every other kind, and for a new one, against the kind held is summed since the last change and never
taken below nought. Another kind is taken up when its evidence passes the price of naming one kind among those
founded; a new one is founded from the last 64 octets when its evidence passes the price of founding, the binary
places of the octets heard. Only the kind held learns. The record of holding (section 19) is kept within the kind held.

On the one stream of section 20 it founds ten kinds. The drawings get one of their own (93% of their octets); text
splits among six; the voices are spread over six, two of them text's, since their octets overlap letters.

| | Frames | Lines (32) | Two gifts (64) | Code (32) | Sight returned changed (32) | Sound returned changed (32) | Bits an octet |
| --- | ---: | --- | --- | --- | --- | --- | ---: |
| one learner, tolerance by count | 3 | 30 (+1.9) | 62 (+1.7) | 18 (+0.6) | 25 (+7.5) | 26 (+5.6) | 0.376 |
| the same, within the kind held | 3 | 30 (+2.0) | 62 (+1.8) | 18 (+0.6) | 23 (+5.7) | 30 (+22.6) | 0.379 |
| one learner, tolerance by count | 8 | 32 (+2.4) | 61 (+2.1) | 26 (+4.2) | 25 (+6.8) | 26 (+4.7) | 0.395 |
| the same, within the kind held | 8 | 32 (+2.5) | 61 (+2.1) | 21 (+3.4) | 25 (+6.8) | 29 (+21.6) | 0.398 |

Each test alone, the kind changes nothing beyond 1% of code length (lines 0.355 against 0.351; sound returned changed
31 of 32 either way).

Keeping the record of holding within the kind held brings sound returned changed back in the one learner (30 of 32,
+22.6 against +5.6) at under 1% of code length: held runs of text no longer switch holding off for the voices. It does
nothing for the two others. Drawings that return as heard and drawings that return changed use the same octets, so
they are one kind, and in that kind a miss at the start of an answer means a wrong run in the one and a changed
return in the other: the record holds both and decides neither. And code's question is drowned among lines of its
own kind. A kind founded by the octets a stretch uses separates what differs in its octets, and nothing else; what a
return does (come back as heard or changed) is not in the octets of the stretch.

## 23. Holding by what it has saved

Modes 21 and 22. Nothing in a question says whether its answer will come back as heard or changed, so no kind of
return decided before the answer can be right for both; what differs between kinds is what holding costs and saves.
The record of holding (sections 19 and 22) now sums what held runs saved where they are heard (the share dealt with
the run over the share without it), kept where the run began (the two octets before it, with or without the kind
held), and a run is held through a miss where that sum is at least nought (held where there is no record).

Each test alone (probes crossed the right way round, crossed effect):

| | Lines (32) | Two gifts (64) | Code (32) | Sight returned changed (32) | Sound returned changed (32) | Bits an octet on lines |
| --- | --- | --- | --- | --- | --- | ---: |
| tolerance by count (section 19) | 32 (+3.1) | 64 (+2.7) | 32 (+11.2) | 31 (+8.0) | 31 (+10.8) | 0.351 |
| held where holding has saved | 32 (+3.0) | 64 (+2.7) | 32 (+10.9) | 32 (+11.8) | 32 (+20.1) | 0.348 |

The one stream of section 20:

| | Lines (32) | Two gifts (64) | Code (32) | Sight returned changed (32) | Sound returned changed (32) | Bits an octet |
| --- | --- | --- | --- | --- | --- | ---: |
| held while misses are fewer than half | 30 (+1.9) | 61 (+1.7) | 18 (+0.5) | 31 (+22.1) | 32 (+30.4) | 0.389 |
| tolerance by count, within the kind held | 30 (+2.0) | 62 (+1.8) | 18 (+0.6) | 23 (+5.7) | 30 (+22.6) | 0.379 |
| held where holding has saved, within the kind held | 30 (+1.9) | 62 (+1.7) | 19 (+0.6) | 24 (+6.7) | 31 (+25.4) | 0.378 |
| held where holding has saved | 30 (+1.9) | 62 (+1.7) | 18 (+0.6) | 26 (+6.9) | 25 (+5.3) | 0.376 |

Each test alone, holding where it has saved brings back the half of section 19: both changed returns 32 of 32, sound
with twice the effect, at a code length on text, two gifts and code below that of exact pointing alone (lines 0.348,
two gifts 0.429, code 0.488). In the one stream it brings sound back within the kind held (31 of 32) at a code length
below every other rule; drawings returned changed and code still do not come back, for the reasons of sections 21 and
22, and only holding everywhere brings the drawings back there, at 3% of code length.

## 24. Telling apart in the one learner

Modes 23 to 25, and `--primed`. **Code.** Traced octet by octet, the answer's first octet is what the pointing
decides: in six questions alone, the taught value's first octet costs 1.5 to 2.7 bits and the other's 2.9 to 7.8; in
the one learner 2.0 to 8.6 and 3.1 to 9.1 (in the arm taught the first), the taught one dearer in one of the six and
in three of six in the other arm, though the way that points at it still speaks. So the door hears pointing too quietly there. Two
ways of letting the door learn its rate for pointing apart were tried: within the kind held, and at each frame.

| One learner, frames of three octets | Lines (32) | Two gifts (64) | Code (32) | Sight returned changed (32) | Sound returned changed (32) | Bits an octet |
| --- | --- | --- | --- | --- | --- | ---: |
| held where holding has saved, within the kind held | 30 (+1.9) | 62 (+1.7) | 19 (+0.6) | 24 (+6.7) | 31 (+25.4) | 0.378 |
| the same, the door's rate for pointing within the kind held | 32 (+3.1) | 63 (+2.8) | 20 (+0.6) | 24 (+7.3) | 32 (+27.1) | 0.371 |
| the same, the door's rate for pointing at each frame | 32 (+4.1) | 64 (+3.8) | 20 (+0.8) | 29 (+8.9) | 32 (+28.0) | 0.374 |

The door's rate learned at each frame brings lines and two gifts back to every probe in the one learner, drawings
returned changed to 29 of 32, at a lower code length than before. Code stays at chance.

**Drawings returned as heard or changed.** Nothing in a question tells which follows, so each question was heard
after the last three lines taught of its own stream (in its own arm), as any question in a stream is, and a kind of
return was held: returns come back as heard, or changed, changed when what held runs save after a miss gives a bit of
evidence for the other, with the record of holding kept within the kind of return held.

| One learner, each question after the last three lines of its stream | Lines (32) | Two gifts (64) | Code (32) | Sight as heard (32) | Sight returned changed (32) | Sound returned changed (32) | Bits an octet |
| --- | --- | --- | --- | --- | --- | --- | ---: |
| held while misses are fewer than half | 30 (+1.9) | 61 (+1.7) | 18 (+0.5) | 28 (+9.8) | 27 (+10.8) | 32 (+17.5) | 0.389 |
| held where holding has saved, the door's rate at each frame | 32 (+4.1) | 64 (+3.8) | 20 (+0.8) | 29 (+10.5) | 26 (+6.0) | 31 (+16.9) | 0.374 |
| the same, within the kind of return held | 32 (+4.1) | 64 (+3.8) | 20 (+0.8) | 28 (+10.4) | 26 (+6.5) | 32 (+15.8) | 0.377 |

Hearing the lines before a question does not tell the drawings apart, and costs the drawings as heard (28 or 29 of
32, against 32 without): the primer's runs give the pointing places to go that are not the question's. The kind of
return held adds nothing. Both failures stand: code's question in the one learner, and drawings that return changed
among drawings that return as heard.

## 25. What tells code's question apart: returns that carry information

Modes 26 to 40. **The lines that share the question's frame.** Read whole, the code stream's background holds lines
that share the question's frame, five for each `pick` line, two of them calls, `add(3,2) -> 5`, `sub5(1,2) -> 4`. A way of
pointing counts its chances at a frame only where there is something to point from (an echo ended lately whose source
lies after the place the frame was last stood at); in those calls there always is (`add(` and a digit come back from
the line before), so the chances at ` ->` swell, and in the one learner, where the calls of three streams stand at the
frame, the way that points from the question's names falls below the eighth it needs to speak. Traced, the echoes
pointed from were also crowded: they were the last six heard, and three-octet coincidences with far places (a name's
letters heard in other names; in the one learner, sound heard as letters) took the places of the first argument's
return.

**What tells them apart.** The question's returns carry information: its names came back from its own lets a few
dozen octets before, and their octets cost the plain knowers (the cells and units, without pointing or runs) more than
naming their source among the places heard since, log2 of how far back it lies. The calls' returns carry almost none:
what comes back in them is what the knowers already say.

| One learner, frames of three octets | Lines (32) | Two gifts (64) | Code (32) | Sight (32) | Sound (32) | Sight returned changed (32) | Sound returned changed (32) | Bits an octet |
| --- | --- | --- | --- | --- | --- | --- | --- | ---: |
| the door's rate at each frame (section 24) | 32 (+4.1) | 64 (+3.8) | 20 (+0.8) | 32 (+20.2) | 32 (+35.8) | 29 (+8.9) | 32 (+28.0) | 0.374 |
| every echo priced by information | 16 (+0.0) | 30 (-0.1) | 32 (+15.1) | 32 (+25.6) | 32 (+41.4) | 29 (+8.9) | 31 (+27.8) | 0.344 |
| only the echoes pointed from priced by information | 28 (+1.2) | 45 (+0.5) | 31 (+12.0) | 32 (+23.1) | 32 (+36.6) | 29 (+7.6) | 32 (+26.4) | 0.366 |
| echoes priced by count (back twice as soon as their three octets come back on the whole) | 32 (+3.9) | 63 (+3.6) | 20 (+1.0) | 32 (+19.4) | 32 (+34.5) | 28 (+8.2) | 32 (+26.4) | 0.372 |
| every echo ended within reach pointed from, not the last six | 32 (+4.1) | 64 (+3.8) | 18 (+0.9) | 32 (+20.3) | 32 (+35.5) | 29 (+9.2) | 32 (+27.5) | 0.374 |
| both: every return, and the returns that carry information, each with its own chances | 32 (+4.1) | 63 (+3.8) | 31 (+9.5) | 31 (+19.0) | 32 (+34.8) | 29 (+7.6) | 31 (+25.5) | 0.376 |

Pricing every echo brings code back (32 of 32) and cuts code length by 8% on every kind, but lines and two gifts fall
to chance: their answers and their anchors are familiar words (a giver's name, the thing asked for), whose returns
cost the knowers less than naming where they were heard, so they stop teaching the ways. Pricing only what is pointed
from keeps lines nearly and loses two gifts in the one learner, whose anchor is the thing asked for. Pricing by count,
and clearing the crowding without a price, leave code at chance: the crowding was not the fault that mattered, the
swollen chances were. Naming an anchor by the octets before it ("the thing named after `(`") learned the right way
(90 of 91 standings) but began runs at both values, and code alone fell to 21 to 25 of 32; it is set aside.

Both lists at once, every return and the returns that carry information, each counting its own chances at each frame,
let the counts decide which speaks: the question's way speaks from the returns that carry information, two gifts'
from every return. In the one learner every test comes out the right way round in 29 to 32 of its probes, code 31 of
32, at a code length 0.5% above section 24's. Each test alone:

| Each test alone | Lines (32) | Two gifts (64) | Code (32) | Sight (32) | Sound (32) | Sight returned changed (32) | Sound returned changed (32) | Bits an octet on lines |
| --- | --- | --- | --- | --- | --- | --- | --- | ---: |
| held where holding has saved (section 23) | 32 (+3.0) | 64 (+2.7) | 32 (+10.9) | 32 (+23.1) | 32 (+39.0) | 32 (+11.8) | 32 (+20.1) | 0.348 |
| every echo priced by information | 16 (+0.0) | 31 (+0.1) | 32 (+15.8) | 32 (+25.5) | 32 (+38.5) | 32 (+6.7) | 32 (+21.1) | 0.319 |
| both, the door's rate at each frame | 32 (+5.3) | 64 (+4.4) | 32 (+10.6) | 31 (+22.6) | 32 (+37.9) | 32 (+12.3) | 32 (+19.4) | 0.356 |

Alone, both lists keep every test but one probe of sight, at 1 to 2% more code length on text and the senses than
section 23's rule. The price of a return is one more place where counting saves: a return is worth pointing from when
it says more than where it came from.

## 26. Wider kinds, and the rules still fixed

`--wide`, modes 41 to 43. **Three kinds that ask something, two that do not.** Naming: three made names with two
drawings set between them (`zaqo:`drawing` neni:`drawing` cile. which `drawing` -> `), one drawing asked again,
answered in one arm by the name set before it and in the other by the name after; the probes use names and drawings
never heard, and the rows are laid into the text background. Photographs: sixteen points of the middle row of a
CIFAR-10 picture, two bits of each of red, green and blue, read straight from the PNGs the parquet file holds; two
runs, a mark, one of them again, as heard and with every third octet moved one step of one colour. And, in the one
stream only, a quarter megabyte each of written Python (python-codes-25k) and of word problems with their worked
answers (GSM8K test), the same in both arms, with nothing asked of them. The sight and sound streams are unchanged
(checked by their digests).

| Each new kind alone | Naming (32) | Photographs (32) | Photographs returned changed (32) |
| --- | --- | --- | --- |
| the door's rate at each frame | 31 (+11.7) | 32 (+32.7) | 32 (+18.9) |
| both lists of anchors | 31 (+11.9) | 32 (+30.4) | 32 (+18.9) |

The wide stream, twelve kinds, about 2.4 MB an arm:

| | Lines (32) | Two gifts (64) | Code (32) | Sight (32) | Sound (32) | Sight changed (32) | Sound changed (32) | Naming (32) | Photographs (32) | Photographs changed (32) | Bits an octet |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | ---: |
| the door's rate at each frame | 32 (+3.7) | 60 (+3.2) | 12 (-0.4) | 29 (+12.4) | 31 (+19.9) | 24 (+4.7) | 28 (+12.6) | 17 (-0.8) | 32 (+18.1) | 25 (+9.9) | 0.812 |
| both lists of anchors | 32 (+3.7) | 60 (+3.1) | 22 (+3.0) | 30 (+12.5) | 30 (+18.3) | 27 (+5.3) | 27 (+11.4) | 28 (+7.8) | 32 (+17.2) | 27 (+9.6) | 0.815 |
| both, ways kept by saving | 30 (+3.7) | 60 (+3.1) | 23 (+4.8) | 30 (+12.5) | 31 (+19.2) | 27 (+5.3) | 27 (+11.7) | 28 (+8.7) | 31 (+17.1) | 27 (+9.7) | 0.810 |

Naming, a word bound to a drawing, works only with both lists of anchors in the wide stream (28 of 32, against 17
without): the drawing asked again is a return that carries information. Code falls from 31 to 22 or 23: written
Python shares its frames, the same fault as section 25's with the world in place of made calls. The senses keep their
sign but lose about half their effect.

**The rules still fixed.** The longest cell (16 octets), frame (3) and landmark (3); how far back an echo may have
ended to be pointed from (64) and how far from it (32); runs kept (4) and the span's trials (8 places, 8 octets); three
octets to an echo, six echoes kept, anchors from the last two; the door's keys in eighths, runs by length to 8 and
misses to 3; a run held while its misses are fewer than half; a new kind founded from the last 64 octets; and the gate
for a way to speak, counted twice and at an eighth of its standings. The gate decides which ways exist, so it was
derived first, three ways:

| Each test alone | Lines (32) | Two gifts (64) | Code (32) | Sight (32) | Sound (32) | Sight changed (32) | Sound changed (32) | Bits on lines | Bits on sound |
| --- | --- | --- | --- | --- | --- | --- | --- | ---: | ---: |
| counted twice and at an eighth (both lists, section 25) | 32 (+5.3) | 64 (+4.4) | 32 (+10.6) | 31 (+22.6) | 32 (+37.9) | 32 (+12.3) | 32 (+19.4) | 0.356 | 3.510 |
| speaks by saving, crediting the octet pointed to | 32 (+4.8) | 64 (+4.3) | 22 (+0.4) | 32 (+27.4) | 32 (+36.2) | 21 (+3.7) | 32 (+19.0) | 0.326 | 3.550 |
| speaks by saving, crediting three octets | 32 (+5.2) | 64 (+4.3) | 27 (+2.9) | 31 (+12.2) | 31 (+15.8) | 28 (+5.7) | 27 (+8.0) | 0.347 | 3.835 |
| founded by count, kept by saving | 32 (+5.3) | 64 (+4.4) | 32 (+12.9) | 31 (+22.6) | 32 (+37.9) | 32 (+12.3) | 32 (+19.4) | 0.349 | 3.510 |

By saving: a way speaks where what the octets it pointed to cost the plain knowers, less what saying them at its rate
costs on its right and wrong standings, passes the price of naming it among the ways counted at its frame. Crediting
the octet pointed to cuts code length on text by 5 to 8% (lines 0.326, two gifts 0.405, code 0.469), near the 8%
section 25 found spent on pointing that carries nothing, but loses code and drawings returned changed: their ways point at a
space or a mark the knowers already say, and are worth the run they begin. Crediting the run's first three octets
keeps code nearer and lets too many ways speak in sound. Kept by saving: a way founded by count is silenced for good
once what it saved while speaking, heard among the rest (the share with it over without), falls below minus the price
of naming it. It keeps every test, raises code's effect (+12.9), and takes 2% off text (lines 0.349); the senses are
untouched. What a way is worth is not the octet it points to but what it saves where it is heard, and that can only
be read while it speaks.

## 27. Code beside written Python: a reach that grows

Modes 44 to 49. **What hurts.** In the twelve-kind stream code fell to 22 or 23 of 32 (section 26). Written Python and
the word problems hold `->` four times in a quarter megabyte, so they do not share the question's frame. Taking kinds
out in turn (mode 42): without naming, code 23 (+5.2); with frames of four octets, 22 (+1.2); without the world (the
written Python and the word problems), 32 (+11.1), with every other kind strong again (sound +43.9, photographs +29.1,
naming 29) at 0.382 bits an octet. The world hurts every kind.

**The door's trust in runs.** A run begun again was trusted as runs of its length and misses have earned, one trust
for every kind; runs in written Python and word problems begin and fail in their own way. Trusted instead as runs
begun where it began have earned (the two octets before it, with the kind held), missed or not, the senses,
photographs and naming recover much of their effect in the wide stream, and alone code's effect rises from +12.9 to
+19.2 and text code length falls 3 to 5%. The kinds founded do not tell code from Python: tallied over the wide
stream, lines, two gifts, code, naming, Python and word problems all hold the same two kinds most of the time (and
sound a third of its time); trusting the cells and units within the kind held takes another 4 to 7% off text alone
(lines 0.313) but leaves code at 23 in the wide stream.

**Why code still missed.** Traced with and without the world, the way that points from the first argument points,
with the world, thousands of octets back. A question is read after a long stretch of other kinds, so the place its
frame was last stood at, which bounds the returns it may point from, lies far behind it; a letter run of the word
problems (`u, b` of "you, but") coming back inside the question (between `rafu` and `boqu` in `pick(rafu, boqu)`)
counts as one of the question's own returns and takes the second place. In training the frame was stood at a line
before, and nothing of the kind happens.

**A reach that grows.** Each frame records how far back (by the binary places of the distance) the anchors of its
ways lay when they pointed right, and points only from returns that came back from no more than one place beyond the
farthest recorded twice. The reach so grows a place each time the farthest place allowed has come true twice; at the
code's answer frame it settles at eight places (returns from under 512 octets). Counting anchors among returns of the
same binary places instead splits code's own two anchors (34 and 23 octets back) and loses code alone (22 of 32); a
reach fixed at what has come true never grows past it and loses code alone (20 of 32).

| Twelve kinds, one stream | Lines (32) | Two gifts (64) | Code (32) | Sight (32) | Sound (32) | Sight changed (32) | Sound changed (32) | Naming (32) | Photographs (32) | Photographs changed (32) | Bits an octet |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | ---: |
| ways kept by saving (section 26) | 30 (+3.7) | 60 (+3.1) | 23 (+4.8) | 30 (+12.5) | 31 (+19.2) | 27 (+5.3) | 27 (+11.7) | 28 (+8.7) | 31 (+17.1) | 27 (+9.7) | 0.810 |
| runs trusted by where they began | 32 (+3.8) | 61 (+3.3) | 24 (+8.1) | 31 (+19.3) | 32 (+29.7) | 27 (+4.9) | 27 (+11.6) | 30 (+14.4) | 32 (+24.7) | 27 (+10.2) | 0.789 |
| the same, knowers trusted within the kind held | 32 (+3.9) | 61 (+3.4) | 23 (+8.5) | 31 (+16.0) | 32 (+28.7) | 27 (+5.0) | 28 (+11.5) | 30 (+14.1) | 32 (+19.7) | 25 (+8.4) | 0.781 |
| runs trusted by where they began, a reach that grows | 32 (+4.2) | 64 (+3.9) | 32 (+16.6) | 30 (+16.9) | 32 (+29.9) | 26 (+5.7) | 28 (+11.5) | 30 (+14.4) | 32 (+26.2) | 25 (+9.6) | 0.788 |

| Each test alone | Lines (32) | Two gifts (64) | Code (32) | Sight (32) | Sound (32) | Sight changed (32) | Sound changed (32) | Naming (32) | Photographs (32) | Photographs changed (32) | Bits on lines | on code | on naming |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | ---: | ---: | ---: |
| ways kept by saving | 32 (+5.3) | 64 (+4.4) | 32 (+12.9) | 31 (+22.6) | 32 (+37.9) | 32 (+12.3) | 32 (+19.4) | 31 (+12.2) | 32 (+30.4) | 32 (+18.9) | 0.349 | 0.488 | 0.516 |
| runs trusted by where they began | 32 (+5.6) | 64 (+4.5) | 32 (+19.2) | 32 (+25.4) | 32 (+38.0) | 32 (+12.5) | 32 (+19.7) | 31 (+18.4) | 32 (+32.6) | 32 (+19.0) | 0.335 | 0.467 | 0.491 |
| the same, knowers trusted within the kind held | 32 (+5.9) | 64 (+4.5) | 32 (+16.5) | 32 (+25.4) | 32 (+38.0) | 32 (+12.5) | 32 (+19.9) | 31 (+17.9) | 32 (+32.1) | 32 (+19.1) | 0.313 | 0.450 | 0.462 |
| runs trusted by where they began, a reach that grows | 32 (+5.7) | 64 (+4.5) | 32 (+19.3) | 31 (+25.5) | 32 (+38.1) | 32 (+12.3) | 32 (+19.6) | 31 (+18.4) | 32 (+33.1) | 32 (+19.2) | 0.333 | 0.464 | 0.489 |

With the reach that grows, code is 32 of 32 in the twelve-kind stream (+16.6, against +11.1 in the stream without the
world), lines and two gifts every probe, naming 30 of 32 and photographs 32; each test alone holds as before. What
still falls in the wide stream is the changed returns of drawings and photographs (25 to 28 of 32), and the senses
keep two thirds to four fifths of the effect they have alone. Two fixed rules gave way to counts in this round: the door's trust in a run
(one for every kind, now one for every place a run begins) and how far back a frame may point from (the place it was
last stood at, now a reach that grows from what has come true).

## 28. Changed returns in the wide stream: holding kept by agreement

Modes 49 to 52. **The knowers and the reach together** (mode 49): the text savings stack, alone lines 0.311, two gifts
0.398, code 0.448, naming 0.460, and in the wide stream 0.780 bits an octet with code 32 of 32 (+17.4), at a small cost
to the senses' effect there (sight +14.4, photographs +21.4).

**Why changed returns fall.** Traced octet by octet (mode 48), a drawing returned changed is followed alone by one run
from its first octet to its last, held through every changed octet. In the wide stream the run is dropped at the first
changed octet, or never begun. Drawings returned as heard and returned changed hold the same kind and begin their runs
after the same octets; in the test where drawings return as heard, the only runs ever held through a miss are wrong
ones (the other drawing's run, begun by a way that is right half the time), so the record of holding where such runs
begin turns against holding, and the test where they return changed inherits it.

**Kept by agreement.** A held run's record is kept also by how often the run has agreed (by binary places): a run
that agreed twice and then missed is told from one that missed at once. Read only once such a record has been counted
twice, else the record of where the run began (backing off):

| Twelve kinds, one stream | Code (32) | Naming (32) | Sight changed (32) | Sound changed (32) | Photographs changed (32) | Bits an octet |
| --- | --- | --- | --- | --- | --- | ---: |
| runs trusted by where they began, a reach that grows (section 27) | 32 (+16.6) | 30 (+14.4) | 26 (+5.7) | 28 (+11.5) | 25 (+9.6) | 0.788 |
| the same, knowers trusted within the kind held | 32 (+17.4) | 30 (+14.1) | 28 (+5.4) | 27 (+11.7) | 24 (+8.2) | 0.780 |
| the same as section 27, held by agreement | 32 (+12.3) | 29 (+11.9) | 27 (+7.2) | 31 (+15.4) | 27 (+14.4) | 0.804 |
| the same, backing off until counted twice | 32 (+16.7) | 30 (+14.4) | 29 (+10.8) | 28 (+12.1) | 24 (+9.8) | 0.788 |

Lines and two gifts are every probe in each row; sight and sound as heard 30 to 32, photographs 32.

| Each test alone | Code (32) | Sight changed (32) | Sound changed (32) | Photographs changed (32) | Bits on lines |
| --- | --- | --- | --- | --- | ---: |
| section 27 | 32 (+19.3) | 32 (+12.3) | 32 (+19.6) | 32 (+19.2) | 0.333 |
| knowers trusted within the kind held | 32 (+16.5) | 32 (+12.3) | 32 (+19.7) | 32 (+20.1) | 0.311 |
| held by agreement | 32 (+18.0) | 32 (+12.1) | 31 (+16.1) | 32 (+18.8) | 0.343 |
| held by agreement, backing off | 32 (+19.3) | 32 (+12.0) | 32 (+18.7) | 32 (+18.4) | 0.334 |

Kept by agreement, changed sound and photographs come back most (31 and 27 of 32, their effects up a third to a half),
but code, naming and text lose: finer records leave more places with no record, where a run is held on no evidence.
Backing off keeps everything of section 27 and brings changed drawings to 29 of 32 (+10.8, nearly twice), but changed
sound and photographs only as before. The record of holding is where exact and changed returns of one kind meet, and
telling them apart there by the run's own agreement is half of it; what the rest needs is a record that is fine where
it has been counted and coarse where it has not, at every level, not only two.

## 29. Records at every level, and a run's own account

Modes 53 to 58. **Records fine where counted and coarse where not.** A held run's record kept at five levels, coarse
to fine: by its misses alone; with the kind held; with the octet before where it began; with the two (where it began,
as before); and with how often it has agreed (by binary places). A run is held or dropped by the finest record counted
twice, and held where there is none. Reordered, the run's own agreement is kept at every level and only where it
began backs off.

**A run's own account.** Beside the record of where it began, a run is also held through a miss while what it has
saved (the share dealt with it over the share without it, summed over its octets, this miss included) is above
nothing.

| Twelve kinds, one stream | Code (32) | Naming (32) | Sight (32) | Sound (32) | Sight changed (32) | Sound changed (32) | Photographs (32) | Photographs changed (32) | Bits an octet |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | ---: |
| a reach that grows (section 27) | 32 (+16.6) | 30 (+14.4) | 30 (+16.9) | 32 (+29.9) | 26 (+5.7) | 28 (+11.5) | 32 (+26.2) | 25 (+9.6) | 0.788 |
| records at every level | 32 (+16.7) | 30 (+14.4) | 30 (+18.2) | 32 (+31.8) | 22 (+3.4) | 25 (+5.5) | 32 (+27.1) | 23 (+5.2) | 0.778 |
| the same, knowers trusted within the kind held | 32 (+17.2) | 30 (+14.1) | 30 (+15.6) | 32 (+31.3) | 24 (+3.8) | 25 (+5.6) | 32 (+22.0) | 22 (+4.4) | 0.770 |
| records at every level, agreement kept at each | 32 (+12.2) | 29 (+12.0) | 30 (+15.6) | 32 (+27.7) | 23 (+5.5) | 30 (+8.4) | 32 (+23.7) | 22 (+8.5) | 0.802 |
| the run's own account | 32 (+15.6) | 30 (+14.0) | 31 (+17.5) | 32 (+29.5) | 30 (+12.9) | 29 (+14.0) | 32 (+26.3) | 28 (+12.4) | 0.797 |
| the same, with agreement backing off (section 28) | 32 (+15.5) | 30 (+14.2) | 31 (+17.1) | 32 (+30.0) | 28 (+12.5) | 30 (+15.3) | 32 (+26.1) | 28 (+13.2) | 0.798 |

Lines are 32 of 32 and two gifts 64 of 64 in every row.

| Each test alone | Code (32) | Sight (32) | Sight changed (32) | Sound changed (32) | Photographs (32) | Photographs changed (32) | Bits on lines | on sound |
| --- | --- | --- | --- | --- | --- | --- | ---: | ---: |
| a reach that grows (section 27) | 32 (+19.3) | 31 (+25.5) | 32 (+12.3) | 32 (+19.6) | 32 (+33.1) | 32 (+19.2) | 0.333 | 3.511 |
| records at every level | 32 (+19.5) | 32 (+26.4) | 25 (+2.7) | 32 (+10.5) | 32 (+33.4) | 24 (+3.1) | 0.329 | 3.466 |
| records at every level, agreement kept at each | 32 (+17.9) | 30 (+22.7) | 31 (+6.8) | 32 (+11.9) | 32 (+32.0) | 31 (+7.5) | 0.341 | 3.524 |
| the run's own account | 32 (+19.3) | 31 (+25.2) | 32 (+15.2) | 31 (+19.1) | 32 (+33.6) | 32 (+19.4) | 0.340 | 3.535 |

Records at every level lower code length everywhere (0.770 in the wide stream with the knowers by kind; sound alone
3.466) and strengthen returns as heard, but changed returns fall even alone. The records were not too thin: held runs
are mostly wrong ones (the other drawing's run, a coincidence begun again), so every coarse record is ruled by them,
and a changed return beginning somewhere new was better held on no evidence than judged by the wrong runs of every
kind. What tells a changed return is its own account: having agreed twice in three, it has saved more than one miss
costs. Held on its own account as well, every test in the twelve-kind stream comes out the right way round in 28 or
more of its probes (changed drawings 30, changed sound 29, changed photographs 28, each at one and a half to two
times the effect), at 1% more code length there and 1 to 2% more alone.

## 30. Far gifts, and the reach from an anchor

`--far`, modes 59 and 60. A way of pointing may point at most REACH (32) octets from its anchor, a fixed rule no kind
so far had needed more than. **Far gifts:** two gifts in one line as in section 17, each thing described at length
before the one it was given to (`Kira gave the bell, wrapped in old paper and tied with a long red string, to Lina.`),
so that the receiver lies 63 octets past the thing; answered by the giver in one arm and the receiver in the other.
**A reach that grows:** a way may point one binary place farther than the farthest at which ways at its frame have been
counted twice; from nothing, or from REACH.

| Far gifts alone (64) | Crossed the right way | Effect | First gift's receiver has the largest share, last arm (32) | Bits an octet |
| --- | --- | --- | --- | ---: |
| the run's own account (section 29), reach fixed at 32 | 62 | +3.1 | 15 | 0.402 |
| the same, the reach growing from nothing | 58 | +1.4 | 14 | 0.392 |
| the same, the reach growing from 32 | 64 | +4.8 | 32 | 0.409 |

| Thirteen kinds, one stream (the twelve and far gifts) | Lines (32) | Two gifts (64) | Code (32) | Sight changed (32) | Sound changed (32) | Naming (32) | Photographs changed (32) | Far gifts (64) | Bits an octet |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | ---: |
| reach fixed at 32 | 32 (+3.3) | 62 (+3.0) | 32 (+14.4) | 30 (+14.0) | 30 (+16.9) | 30 (+14.0) | 30 (+14.6) | 61 (+2.4) | 0.695 |
| reach growing from nothing | 32 (+2.7) | 55 (+1.2) | 32 (+16.1) | 29 (+13.0) | 31 (+18.1) | 30 (+11.1) | 30 (+14.1) | 56 (+1.2) | 0.688 |
| reach growing from 32 | 32 (+3.3) | 62 (+3.0) | 32 (+14.3) | 29 (+14.6) | 30 (+18.4) | 30 (+13.6) | 30 (+13.1) | 62 (+2.9) | 0.701 |

Sight, sound and photographs as heard are 31 or 32 of 32 in every row. Each test alone with the reach growing from 32
holds as before (two gifts 64, code 32 at +19.3, naming 31, every changed return 32) at 1 to 2% more code length.

With the reach fixed, far gifts already come out right in 62 of 64: the long description comes back in the second
gift, and the second receiver is pointed from it, a few octets on. The first gift's receiver, 63 octets past its
thing, is found in 15 of 32; growing from 32, in 32 of 32 alone and 28 of 32 in the thirteen-kind stream. Growing from
nothing loses two gifts and naming: a way at a middling offset must be counted before the reach can pass it, and until
it passes the ways beyond it cannot be counted at all. The fixed reach becomes a starting width that widens where the
ways at its edge come true, as a count's width widens on demand.

## 31. The reach from an anchor derived, and returns crossed backward

Modes 61 and 62, `--reversed`. **The reach derived.** A way may point no farther from its anchor than the anchor's own
return came from (the distance from the anchor's source to where it came back). No number is left: an anchor whose
name came back from a few dozen octets reaches a few dozen, one that came back from a line before reaches a line.

| Thirteen kinds, one stream | Two gifts (64) | Code (32) | Changed returns (three kinds, 32 each) | Far gifts (64) | First gift's receiver, last arm (32) | Bits an octet |
| --- | --- | --- | --- | --- | --- | ---: |
| reach fixed at 32 (section 30) | 62 (+3.0) | 32 (+14.4) | 30, 30, 30 | 61 (+2.4) | 16 | 0.695 |
| reach widening from 32 (section 30) | 62 (+3.0) | 32 (+14.3) | 29, 30, 30 | 62 (+2.9) | 28 | 0.701 |
| reach as far as the anchor came | 62 (+3.0) | 32 (+14.2) | 29, 29, 29 | 62 (+2.9) | 28 | 0.697 |

Alone it keeps every test (far gifts 64 of 64, the first gift's receiver 32 of 32) at the fixed reach's code length on
text (lines 0.342, two gifts 0.420, code 0.469, far gifts 0.403).

**Returns crossed backward.** A drawing row, or a sound, comes back back to front (a drawing turned end to end, a
sound played backward). Nothing could follow it: echoes were found only in the order heard, runs only moved forward,
and a landmark only said what followed a context. Added: a return crossed backward (the last three octets, read back
to front, as heard before, then followed down while they go on), a landmark that says what stood before the last
occurrence of a context, and runs begun by it that move backward, trusted and held apart (their own door, their own
records of holding, their own account).

| Each test alone | Sight (32) | Sound (32) | Sight reversed (32) | Sound reversed (32) | Bits on sight reversed | on sound reversed |
| --- | --- | --- | --- | --- | ---: | ---: |
| nothing crossed | 31 (+26.1) | 32 (+38.0) | 20 (+0.7) | 18 (+0.5) | 2.910 | 4.034 |
| returns crossed backward | 31 (+26.2) | 32 (+37.2) | 32 (+28.6) | 32 (+20.1) | 2.692 | 3.782 |

| Fifteen kinds, one stream (the thirteen and the two reversed) | Lines (32) | Two gifts (64) | Code (32) | Sight (32) | Sound (32) | Changed returns (32 each) | Naming (32) | Photographs (32) | Far gifts (64) | Sight reversed (32) | Sound reversed (32) | Bits an octet |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | ---: |
| nothing crossed | 32 (+3.3) | 62 (+3.0) | 32 (+14.4) | 32 (+32.4) | 32 (+49.3) | 32, 30, 30 | 30 (+14.7) | 32 (+44.9) | 62 (+2.9) | 21 (+1.4) | 19 (+1.6) | 0.700 |
| returns crossed backward | 32 (+3.4) | 62 (+3.0) | 32 (+14.2) | 32 (+34.5) | 32 (+48.3) | 32, 30, 30 | 30 (+14.7) | 32 (+45.1) | 62 (+3.0) | 32 (+44.1) | 31 (+31.2) | 0.710 |

Crossed backward, the reversed drawings and sounds come out the right way round in 32 and 31 of 32 in the fifteen-kind
stream, and every other test holds; code length is 1.4% higher there, and 1 to 2% alone. (The senses' effects are
larger in the fifteen-kind stream than in the thirteen: the reversed tests add drawings and sounds to what is heard.) A
direction, in the bounds of the machine, is which way a path is crossed; here the instrument learns to cross a return
either way, and learns where each way pays.

## 32. Nineteen kinds: names beside sounds and photographs, and returns changed in two octets of three

`--senses-named`, `--heavy`, mode 63. **Names beside sounds and photographs:** naming (section 26) with spoken digits
(sixteen samples, octets in the range of letters) or photographs in place of drawings. **Heavily changed returns:**
drawings and sounds returned with two octets of every three moved one step.

| Each test alone | Naming by sound (32) | Naming by photograph (32) | Sight changed in two of three (32) | Sound changed in two of three (32) |
| --- | --- | --- | --- | --- |
| the reach as far as the anchor came (mode 61) | 31 (+19.6) | 31 (+9.6) | | |
| the same, returns crossed backward (mode 62) | 31 (+19.5) | 31 (+9.6) | 17 (+0.6) | 14 (-0.3) |
| the same, a run kept past half misses on its own account (mode 63) | | | 18 (+0.3) | 14 (-0.4) |

Kept past half misses on its own account, the ordinary changed returns lose (sight 31 of 32 at +11.3 from +14.8, sound
30 at +13.6 from +18.9) and the heavily changed do not come back. The half rule is not what stops them: nothing in them
comes back three octets alike, and agreement over a span of one octet in three never pays, so no return is found to
learn a way from. Following what is near but not the same (one step of a point or a level) is a step the instrument
does not have; it is left open.

| Nineteen kinds, one stream (mode 62) | Lines (32) | Two gifts (64) | Code (32) | Sight (32) | Sound (32) | Sight changed (32) | Sound changed (32) | Naming (32) | Photographs (32) | Photographs changed (32) | Far gifts (64) | Naming by sound (32) | Naming by photograph (32) | Sight reversed (32) | Sound reversed (32) | Sight changed in two of three (32) | Sound changed in two of three (32) | Bits an octet |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | ---: |
| | 30 (+3.4) | 62 (+3.0) | 32 (+14.8) | 32 (+30.8) | 32 (+48.6) | 30 (+19.3) | 28 (+21.2) | 31 (+17.1) | 32 (+47.5) | 32 (+26.6) | 62 (+2.9) | 31 (+18.9) | 32 (+18.9) | 32 (+43.1) | 31 (+32.1) | 14 (+1.0) | 17 (+0.8) | 0.599 |

With nineteen kinds laid into one stream, every kind the instrument can follow alone comes out the right way round in
28 or more of its probes (62 of 64 for the two kinds of gifts), words bound to drawings, to voices and to photographs
among them; the two heavily changed kinds stay at chance, as alone.

## 33. Close but not the same: closeness learned from runs

Modes 64 to 66. **What close can mean, with nothing told.** Two octets are close where runs that had agreed at least
once met the one where they expected the other, twice or more and at least an eighth of the times the first was missed
(counts only; the same gate as a way's). A run follows through a close octet as through its own, and pointing begins a
run on a close octet. Closeness is learned from returns that were mostly alike (the lightly changed ones) and carried
to those that are not; a stream of heavily changed returns alone has nothing to learn it from, and there they stay at
chance, as they must. Spoken: a run also deals to each close octet its count out of the times runs expecting that octet
were heard. Within the kind: the counts kept within the kind held.

| Light and heavy changed returns, one stream | Sight changed (32) | Sound changed (32) | Sight changed in two of three (32) | Sound changed in two of three (32) | Bits an octet |
| --- | --- | --- | --- | --- | ---: |
| returns crossed backward (section 31) | 25 (+5.2) | 24 (+9.5) | 18 (+0.4) | 15 (-0.3) | 2.971 |
| close octets followed | 31 (+11.8) | 30 (+15.4) | 20 (+1.8) | 26 (+4.3) | 3.093 |
| close octets followed and spoken | 31 (+8.3) | 31 (+20.1) | 20 (+1.7) | 28 (+11.9) | 3.213 |

| Nineteen kinds, one stream | Sight changed (32) | Sound changed (32) | Sight changed in two of three (32) | Sound changed in two of three (32) | Every other kind | Bits an octet |
| --- | --- | --- | --- | --- | --- | ---: |
| returns crossed backward (section 32) | 30 (+19.3) | 28 (+21.2) | 14 (+1.0) | 17 (+0.8) | 30 to 32 (61 or 62 of 64) | 0.599 |
| close octets followed | 30 (+23.4) | 26 (+20.8) | 18 (+2.7) | 17 (+0.6) | 30 to 32 (61 of 64) | 0.615 |
| close octets followed, learned within the kind held | 31 (+22.8) | 27 (+23.8) | 20 (+4.6) | 20 (+3.1) | 30 to 32 (61 of 64) | 0.645 |

Each test alone, close octets keep every test but cost text (lines 0.371 followed, 0.398 within the kind, against
0.349).

Where the lightly changed returns are most of what is heard, closeness learned from them brings the heavily changed
sound back (26 of 32; 28 spoken) and lifts the light ones; drawings, whose one step is any of four points turned, much
less. Among nineteen kinds it barely carries: sound's octets are the letters', and the swaps runs meet in text outnumber
sound's one-step swaps, so sound's close pairs rarely pass the gate; kept within the kind held, they pass more often
(20 of 32 each), but runs that follow close letters through text cost it 6 to 14%. Closeness is real and learnable from
the stream, but following through it needs to be earned where it is used, not granted everywhere it was once seen; that
is left open.

## 34. Close octets followed only where following them has paid

Modes 67 to 69. **The gate.** A run that follows through a close octet carries a mark; what runs so marked go on to
save (the share with them over the share without, at each octet after) is summed where they began, and a close octet is
followed, or a run begun on one, only where that sum is at least nothing, or where there is no record yet. **Spoken by
runs that met one.** A run that has followed a close octet also deals to each close octet its count out of the times
runs expecting its octet were heard; runs that have not speak only the octet they expect, as before.

| Light and heavy changed returns, one stream | Sight changed (32) | Sound changed (32) | Sight changed in two of three (32) | Sound changed in two of three (32) | Bits an octet |
| --- | --- | --- | --- | --- | ---: |
| returns crossed backward (section 31) | 25 (+5.2) | 24 (+9.5) | 18 (+0.4) | 15 (-0.3) | 2.971 |
| close octets followed (section 33) | 31 (+11.8) | 30 (+15.4) | 20 (+1.8) | 26 (+4.3) | 3.093 |
| close octets followed where they have paid | 27 (+6.6) | 27 (+9.7) | 17 (+0.8) | 20 (+2.5) | 2.961 |
| the same, spoken by runs that met one | 32 (+14.6) | 31 (+28.1) | 22 (+2.8) | 31 (+17.8) | 2.943 |

| Nineteen kinds, one stream | Sight changed (32) | Sound changed (32) | Sight changed in two of three (32) | Sound changed in two of three (32) | Sight reversed (32) | Sound reversed (32) | Every other kind | Bits an octet |
| --- | --- | --- | --- | --- | --- | --- | --- | ---: |
| returns crossed backward (section 32) | 30 (+19.3) | 28 (+21.2) | 14 (+1.0) | 17 (+0.8) | 32 (+43.1) | 31 (+32.1) | 30 to 32 (62 of 64) | 0.599 |
| close octets followed where they have paid | 28 (+19.4) | 26 (+19.8) | 15 (+1.1) | 17 (+0.8) | 32 (+43.6) | 31 (+32.3) | 30 to 32 (62 of 64) | 0.601 |
| the same, spoken by runs that met one | 28 (+18.9) | 27 (+20.7) | 15 (+1.1) | 18 (+0.9) | 32 (+32.8) | 31 (+26.6) | 30 to 32 (62 of 64) | 0.603 |

Each test alone, spoken where paid keeps every test (the heavily changed at chance, as they must be) at 1 to 2% more
code length on text, but the lightly changed sound falls to 28 of 32 (+11.3).

The gate takes away what following close octets cost (the nineteen-kind stream 0.601 against 0.599; alone lines
0.350), but with it, at first, the gain: a run following close octets still speaks the octet it expected, wrong two
times in three on a heavily changed return, so following there never paid. Spoken by the runs that met a close octet,
it pays: where changed returns are most of the stream, heavily changed sound comes back in 31 of 32 (+17.8) and the
light ones in 32 and 31, at a code length below the stream's without closeness (2.943 against 2.971). Among nineteen
kinds the heavily changed still do not come back: closeness for sound is not learned there, because the swaps runs meet
in text outnumber sound's one-step swaps at the gate; the close pairs must be learned where they occur before they can
be followed where they pay.

## 35. Close pairs learned where they occur

Modes 70 and 71. With the gate and marked runs speaking close octets (section 34), close pairs are counted within the
kind held (mode 70), or within the place a run began, its kind and the octet before it (mode 71: sound's returned runs
all begin after the same mark, text's after anything).

| Light and heavy changed returns, one stream | Sight changed (32) | Sound changed (32) | Sight changed in two of three (32) | Sound changed in two of three (32) | Bits an octet |
| --- | --- | --- | --- | --- | ---: |
| no closeness (section 31) | 25 (+5.2) | 24 (+9.5) | 18 (+0.4) | 15 (-0.3) | 2.971 |
| paid and spoken (section 34) | 32 (+14.6) | 31 (+28.1) | 22 (+2.8) | 31 (+17.8) | 2.943 |
| the same, within the kind held | 31 (+13.6) | 31 (+27.9) | 21 (+3.1) | 32 (+21.8) | 2.915 |
| the same, within the place a run began | 31 (+15.7) | 31 (+25.0) | 18 (+2.4) | 27 (+10.9) | 2.963 |

| Nineteen kinds, one stream | Sight changed (32) | Sound changed (32) | Photographs changed (32) | Sight in two of three (32) | Sound in two of three (32) | Sight reversed (32) | Sound reversed (32) | Bits an octet |
| --- | --- | --- | --- | --- | --- | --- | --- | ---: |
| no closeness (section 32) | 30 (+19.3) | 28 (+21.2) | 32 (+26.6) | 14 (+1.0) | 17 (+0.8) | 32 (+43.1) | 31 (+32.1) | 0.599 |
| paid and spoken, within the kind held | 29 (+20.9) | 26 (+17.6) | 29 (+27.4) | 18 (+1.1) | 14 (+0.6) | 32 (+35.0) | 30 (+14.6) | 0.600 |
| paid and spoken, within the place a run began | 29 (+19.6) | 29 (+22.2) | 31 (+33.9) | 14 (+0.4) | 16 (+0.3) | 29 (+11.3) | 30 (+17.6) | 0.601 |

Every other kind holds in both rows (lines 30, two gifts and far gifts 62 of 64, code 32, naming by drawing, sound and
photograph 31 or 32). Alone, learned where runs began, every test holds but changed photographs lose a third of their
effect (+13.2) and changed sound falls to 28 of 32.

Counted within the kind held, closeness brings heavily changed sound back in every probe where changed returns are most
of the stream, at the lowest code length yet there (2.915). Among nineteen kinds neither way brings the heavily changed
back, and both cost the reversed returns part of their effect. Sound shares its kinds with text a third of the time, and
the place a run began is too fine to gather the counts; what carries closeness in the small stream does not yet carry
it among many, and the next step is to trace a heavily changed probe there and see whether its runs are begun at all.

## 36. What the trace of a heavily changed sound shows

Mode 72. Traced octet by octet with closeness counted within the kind held (mode 70): in the stream of light and heavy
changed returns three kinds are founded, the probe is heard in the kind where 41 one-step pairs of sound passed the
gate, and a run begun by pointing on the (changed) first octet follows to the last, spoken as its close octets. Among
nineteen kinds twenty kinds are founded, the one-step pairs of sound were learned scattered over a dozen of them (two
to sixteen each), and the probes are heard in a kind holding almost none: on one, one run follows without speaking
close octets; on the next, no run is begun at all. The kind held is not steady enough to carry closeness. Counted
instead by the octet before where a run began (for a returned drawing or sound, the mark before it), whatever kind is
held:

| | Sound changed in two of three (32) | Sight changed in two of three (32) | Sight reversed (32) | Sound reversed (32) | Bits an octet |
| --- | --- | --- | --- | --- | ---: |
| changed-returns stream, within the kind held (mode 70) | 32 (+21.8) | 21 (+3.1) | | | 2.915 |
| changed-returns stream, after the octet before the run | 29 (+15.5) | 15 (+0.8) | | | 2.962 |
| nineteen kinds, no closeness (section 32) | 17 (+0.8) | 14 (+1.0) | 32 (+43.1) | 31 (+32.1) | 0.599 |
| nineteen kinds, after the octet before the run | 19 (+3.2) | 13 (+1.1) | 29 (+11.0) | 29 (+10.7) | 0.601 |

Every other kind holds among nineteen (lines 30, two gifts and far gifts 62 of 64, code 32, the three namings 30 to
32, the lightly changed 28 to 31); alone every test holds as in section 35.

It lifts heavily changed sound among nineteen kinds only a little (19 of 32), and, like every form of closeness tried,
costs the reversed returns most of their effect. Closeness is found and can be carried where changed returns are most
of what is heard; among many kinds the octet alone, the kind held and the place a run began each fail to say where a
close pair belongs, and following close octets disturbs the runs crossed backward. This line is left here: what is
needed first is a steadier sense of which stretch of the stream a run belongs to than the kinds give.

## 37. How steadily the kinds hold a stretch

Measured on the nineteen-kind stream (the kinds alone, first arm): twenty kinds are founded; the text-like parts (code,
written Python, word problems, naming by sound) are each spread over the same three kinds at about a fifth to a quarter
each, sound's parts (as heard, heavily changed, reversed) over two kinds of their own at a quarter to a third and the
text kinds for the rest, photographs half in one kind; only drawings are held in one kind (99%). Letting a kind change
only at a separator the stream showed (mode 73) is worse: the only separator found in the stream's first quarter
megabyte is the space, so the kind is fixed through every drawing, sound and photograph and they fall into the text
kinds (drawings 34% in the main one). The kinds, classes of stretches founded from the octets they use and changed by
summed evidence, are not steady enough to say which stretch a run belongs to once many kinds share the octets; a
steadier sense of the stretch is a question for the design of kinds themselves, which the machine gave up at
d44798f71, and is left for that.

## 38. Closeness as a learned filtration

Modes 74 and 75; FILT = 3. After Brandon's question (January 1): kinds are valid in themselves, a matter of groups and
categories, as in the I-adic topology of the number theory. The close pairs of sections 33 to 36 were not transitive,
so no class could be formed to find returns by; an I-adic filtration gives nested equivalences (agreement modulo I, I²,
and so on: an ultrametric, each level's balls true classes). **The filtration learned.** At level one, octets are
joined where one has taken at least half of the other's substitutions in runs that had agreed (twice or more); at level
two a quarter; at level three an eighth; a level's classes are the joins connected, so each is a true class and each
coarser level holds the finer. It is rebuilt each time what has been heard doubles. **Returns of one class:** where
three octets are not heard before as they are, but are of one class with three heard before at some level (the finest
first), a return is founded and its ways counted apart. **Followed:** a run follows an octet of the expected octet's
class at the finest level they share (mode 74); or only where following at that level has paid for runs begun where
this one began (mode 75).

| Light and heavy changed returns, one stream | Sight changed (32) | Sound changed (32) | Sight changed in two of three (32) | Sound changed in two of three (32) | Bits an octet |
| --- | --- | --- | --- | --- | ---: |
| close pairs, paid and spoken (section 34) | 32 (+14.6) | 31 (+28.1) | 22 (+2.8) | 31 (+17.8) | 2.943 |
| the filtration, any level | 32 (+14.9) | 31 (+15.5) | 21 (+1.7) | 23 (+7.3) | 2.990 |
| the filtration, each level where it has paid | 32 (+12.9) | 31 (+18.4) | 27 (+5.7) | 27 (+11.2) | 2.986 |

| Nineteen kinds, one stream | Sight changed (32) | Sound changed (32) | Photographs changed (32) | Sight in two of three (32) | Sound in two of three (32) | Sight reversed (32) | Sound reversed (32) | Bits an octet |
| --- | --- | --- | --- | --- | --- | --- | --- | ---: |
| no closeness (section 32) | 30 (+19.3) | 28 (+21.2) | 32 (+26.6) | 14 (+1.0) | 17 (+0.8) | 32 (+43.1) | 31 (+32.1) | 0.599 |
| close pairs by the octet before the run (section 36) | 29 (+19.8) | 28 (+24.3) | 31 (+33.0) | 13 (+1.1) | 19 (+3.2) | 29 (+11.0) | 29 (+10.7) | 0.601 |
| the filtration, any level | 31 (+20.1) | 31 (+24.7) | 29 (+20.2) | 19 (+5.3) | 23 (+5.9) | 32 (+26.0) | 31 (+26.5) | 0.603 |
| the filtration, each level where it has paid | 29 (+17.6) | 30 (+26.0) | 30 (+20.4) | 22 (+5.5) | 23 (+5.8) | 32 (+25.0) | 31 (+25.2) | 0.603 |

Every other kind holds among nineteen (lines 31, two gifts and far gifts 62 of 64, code 32, the three namings 30 or 31,
sight, sound and photographs as heard 32). Alone, each level where it has paid, the lightly changed returns lose (sight
27 of 32 at +5.4, sound 27 at +7.8, photographs +12.1) and text costs 3% more.

The filtration is the first form of closeness that carries among nineteen kinds: the heavily changed drawings and sounds
move off chance (22 and 23 of 32, at five times the effect), the lightly changed ones hold, and the reversed returns
keep more of their effect than under any close pairs. Drawings gain most, as the ultrametric predicts: their one step
is any of four points turned, no single pair carries it, but the class does. What it costs is the lightly changed
returns alone, where classes joined from few substitutions let runs follow too much; the filtration's coarse levels
want the same earning the pairs needed.

## 39. The light changed returns mended, and kinds of returns

Modes 76 to 82. **Why the lightly changed returns fell alone under the filtration.** A run that followed an octet of
its expected octet's class was marked, and a marked run dealt its share over the class (section 34's speaking). The
other drawing's run, begun where the right one was, followed class octets too, and so gave share to the right drawing's
octets in both arms: the arms drew together. Tried: following a class only while the run's own account is in credit
(mode 76: alone sight 29 of 32 at +9.3, sound 29 at +12.3, but the heavy returns lose); without returns of one class
(modes 78 and 79: no difference). Following a class without spreading the run's speech over it (mode 80) mends it.
**Kinds of returns** (modes 77 and 82): at each octet, which kind of return was right (a run as heard, a run of one
class, a run crossed backward, runs that all missed, or none), five outcomes; kinds founded and held over that stream as
the kinds of section 22 are over octets, and where a run began named by the kind of returns held.

| Each test alone | Sight changed (32) | Sound changed (32) | Photographs changed (32) | Sight reversed (32) | Sound reversed (32) | Bits on lines |
| --- | --- | --- | --- | --- | --- | ---: |
| no closeness (section 31) | 32 (+14.8) | 31 (+18.9) | 32 (+20.1) | 32 (+28.6) | 32 (+20.1) | 0.349 |
| the filtration, spoken (section 38) | 27 (+5.4) | 27 (+7.8) | 32 (+12.1) | | | 0.361 |
| the filtration, followed not spoken | 32 (+12.0) | 29 (+19.1) | 32 (+16.1) | 31 (+28.7) | 32 (+19.6) | 0.360 |

| Nineteen kinds, one stream | Sight changed (32) | Sound changed (32) | Photographs changed (32) | Sight in two of three (32) | Sound in two of three (32) | Sight reversed (32) | Sound reversed (32) | Code (32) | Bits an octet |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | ---: |
| no closeness (section 32) | 30 (+19.3) | 28 (+21.2) | 32 (+26.6) | 14 (+1.0) | 17 (+0.8) | 32 (+43.1) | 31 (+32.1) | 32 (+14.8) | 0.599 |
| the filtration, spoken (section 38) | 29 (+17.6) | 30 (+26.0) | 30 (+20.4) | 22 (+5.5) | 23 (+5.8) | 32 (+25.0) | 31 (+25.2) | 32 (+13.4) | 0.603 |
| the filtration, followed not spoken | 32 (+21.6) | 30 (+27.3) | 30 (+26.8) | 18 (+3.2) | 22 (+5.2) | 32 (+43.2) | 31 (+34.2) | 32 (+10.9) | 0.606 |
| the same, with kinds of returns | 28 (+15.9) | 25 (+23.4) | 30 (+27.2) | 20 (+5.4) | 17 (+1.9) | 32 (+41.4) | 31 (+35.0) | 32 (+15.7) | 0.609 |

Lines, two gifts, naming (by drawing, sound and photograph), far gifts and the senses as heard hold in every row.

Followed and not spoken, the filtration keeps the lightly changed returns alone as before it (32, 29 and 32 of 32),
keeps the reversed returns' whole effect among nineteen kinds (which every spoken closeness had cut), and still moves
the heavily changed off chance there (18 and 22 of 32), at 1% more code length. Kinds of returns are no steadier a
name for where a run began than kinds of octets: they lift code and naming among nineteen kinds but lose the changed
returns, and the heavily changed sound falls back to chance. Returns as morphisms are right as the thing a kind is
defined by; read off as five outcomes at each octet and summed like octets, they are too thin to found kinds on.

## 40. Kinds of returns with a richer signal

Modes 83 and 84. The five outcomes of section 39 at each octet, taken together with the octet heard (1280 outcomes,
mode 83) or with the octet's class at the filtration's coarsest level (mode 84), kinds founded and held over that
stream as before; the filtration followed, not spoken (mode 80).

| Nineteen kinds, one stream | Code (32) | Sight changed (32) | Sound changed (32) | Photographs changed (32) | Sight in two of three (32) | Sound in two of three (32) | Sight reversed (32) | Sound reversed (32) | Bits an octet |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | ---: |
| kinds of octets (mode 80, section 39) | 32 (+10.9) | 32 (+21.6) | 30 (+27.3) | 30 (+26.8) | 18 (+3.2) | 22 (+5.2) | 32 (+43.2) | 31 (+34.2) | 0.606 |
| kinds of returns, five outcomes (mode 82) | 32 (+15.7) | 28 (+15.9) | 25 (+23.4) | 30 (+27.2) | 20 (+5.4) | 17 (+1.9) | 32 (+41.4) | 31 (+35.0) | 0.609 |
| kinds of returns with the octet | 32 (+13.5) | 30 (+19.8) | 30 (+29.8) | 31 (+29.1) | 18 (+2.1) | 18 (+5.8) | 31 (+41.9) | 31 (+33.2) | 0.613 |
| kinds of returns with the octet's class | 32 (+16.3) | 30 (+19.3) | 31 (+26.2) | 31 (+32.4) | 22 (+5.6) | 17 (+4.5) | 32 (+43.2) | 31 (+37.2) | 0.602 |

Lines, two gifts, naming by drawing, sound and photograph, far gifts and the senses as heard hold in every row (30 to
32, and 61 to 62 of 64). Alone, with the octet's class, every test tried holds (lines, two gifts, code at +19.2,
naming, the three changed at 30 to 31 of 32, the two reversed) at the code length of mode 80.

With the octet's class beside which kind of return was right, kinds of returns do as well as kinds of octets or
better: the lowest code length of any closeness among nineteen kinds (0.602), code and changed photographs stronger,
the reversed returns whole, the heavily changed drawings 22 of 32; the heavily changed sound stays near chance (17).
The richer signal closes the gap section 39 found, but does not yet give the steadier stretch the close pairs needed:
the kinds are still many, and sound still shares them.

## 41. Kinds joined where keeping them apart does not pay

Modes 85 and 86. Kinds were founded and never joined. Each time what has been heard doubles, two kinds are now joined
where keeping them apart saves less than it costs: the code length saved by telling them apart (each kind's counts by
its own shares, against both by the joined shares) against the price of the counts a kind carries (half a binary place
for each octet it has used, per doubling of what the two have heard); the cheapest such pair first, until none is left.
A joined kind answers to the other from then on.

| Nineteen kinds, one stream | Kinds left, of octets and of returns | Code (32) | Sight changed (32) | Sound changed (32) | Sight in two of three (32) | Sound in two of three (32) | Bits an octet |
| --- | --- | --- | --- | --- | --- | --- | ---: |
| kinds of octets (mode 80) | 18, none | 32 (+10.9) | 32 (+21.6) | 30 (+27.3) | 18 (+3.2) | 22 (+5.2) | 0.606 |
| the same, joined | 18, none | 32 (+12.0) | 32 (+21.0) | 29 (+25.0) | 19 (+3.4) | 17 (+4.1) | 0.607 |
| kinds of returns with classes (mode 84) | 18, 10 | 32 (+16.3) | 30 (+19.3) | 31 (+26.2) | 22 (+5.6) | 17 (+4.5) | 0.602 |
| the same, joined | 18, 10 | 32 (+16.1) | 29 (+17.6) | 29 (+23.4) | 21 (+5.1) | 18 (+3.8) | 0.603 |

(The kinds left are counted at the end of the first arm; twenty kinds of octets are founded in all, and joining leaves
eighteen.) Every other kind holds in every row, and alone each test as before.

Joining by what telling kinds apart saves leaves eighteen of twenty kinds of octets and all ten kinds of returns: by
their counts the kinds are genuinely different (written Python, prose and the made lines differ; so do voices as heard,
returned and reversed), and there are not too many of them. What is unsteady is which kind is held from octet to octet:
a voice's octets, one at a time, look like letters, and the evidence summed octet by octet leaves the voice for a text
kind and back. A steadier stretch needs the kind held to be chosen on more than the octet heard; joining does not give
it.

## 42. The kind held chosen by pairs of octets

Modes 87 and 88. Each kind now speaks an octet by the octet before it as well: its count of the pair, falling back to
its counts of octets as often as the octet before has been followed by an octet new after it in this kind (counts
only, in the manner of Witten and Bell). A new kind is seeded with the pairs of the last octets as well as the octets.

Measured on the kinds alone over the nineteen-kind stream, first arm:

| | Kinds founded | Code | Written Python | Word problems | Sound | Naming by sound | Drawings | Photographs |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| by octets | 20 | 22% | 27% | 25% | 36% | 21% | 99% | 49% |
| by pairs | 11 | 37% | 56% | 50% | 51% | 36% | 61% | 73% |

(the share of each part held in its most held kind). By pairs the kinds are fewer and each part is held far more purely
in one, except the drawings, which now share a kind with sound a third of the time.

| Nineteen kinds, one stream | Sight changed (32) | Sound changed (32) | Sight in two of three (32) | Sound in two of three (32) | Sight reversed (32) | Sound reversed (32) | Bits an octet |
| --- | --- | --- | --- | --- | --- | --- | ---: |
| filtration not spoken, kinds by octets (mode 80) | 32 (+21.6) | 30 (+27.3) | 18 (+3.2) | 22 (+5.2) | 32 (+43.2) | 31 (+34.2) | 0.606 |
| the same, kinds by pairs (mode 87) | 30 (+18.9) | 27 (+20.8) | 18 (+2.9) | 21 (+4.0) | 32 (+42.9) | 31 (+35.3) | 0.607 |
| close pairs within the kind held, kinds by pairs (mode 88) | 29 (+17.2) | 27 (+18.3) | 16 (+2.2) | 18 (+0.9) | 32 (+30.4) | 28 (+17.3) | 0.599 |

Every other kind holds in each row (lines 30, two gifts and far gifts 62 of 64, code 32, the namings 29 to 32, the
senses as heard 32). Alone, kinds by pairs keep every test as mode 80 does; close pairs within the kind held on them
lose the changed sound (27 of 32) and most of the reversed returns' effect (+9.1 and +5.3).

Steadier kinds do not by themselves bring the heavily changed back: the filtration does not consult the kind, and close
pairs counted within the kind held, though the kinds are now held far more steadily, still do not carry among nineteen
kinds and cost the reversed returns. The kinds are now a better account of the stretches (fewer, and each stretch held
in one), but what closeness needs from them is not yet found; for the tests here, the filtration followed and not
spoken, with the kinds as they were, remains the best form of closeness.
