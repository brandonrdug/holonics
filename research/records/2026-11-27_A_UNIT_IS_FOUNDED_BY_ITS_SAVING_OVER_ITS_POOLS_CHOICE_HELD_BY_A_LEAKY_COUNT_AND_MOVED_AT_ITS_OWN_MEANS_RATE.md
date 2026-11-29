# A unit is founded by its saving over its pool's choice, held by a leaky count, and moved at its own mean's rate

[interpretation at weight 0.65, with eight finite statements in Lean and the guesses G-Z58 to G-Z80 fixed before their reads;
the formal thread, November 27, on the lead's question of 22:51 UTC] Status: the description charge and the store's upkeep for
the first step of Fable's whole-project review (units founded on the card by October's lap law), written as one composition, with
what it predicts for the lead's build.

## 1. The question

Brandon asked that the review be acted on, and its first step is units founded on the card. A recurring run becomes a part when
holding it whole is cheaper than its pieces under a description charge, and the fixed-rate step no longer moves what was founded.
Its acceptance is that what a lap founds is still held after the next lap, and that the same span is cut alike at least 0.9 of
the time (0.56 today). The lead's build founds at the lap crossing when `n · (c − log₂ U) > L · log₂ A + log₂ |P|`, cuts a run
whole at its ends where its carry reads above background, and leaks the store by a lap's fade, refreshed by recurrence. It asked
for the law of the charge and of the upkeep.

## 2. What the tree holds

- The lap law's charge is the choice among the pool and the material's precision: `(S/(S − drop))^N > N |P|²`, about
  `½ log₂ N + log₂ |P|` bits (atlas `contact.lap-founds-reachable`, `contact.charge-falls-with-evidence`, Lean
  `HNN/ChargeThreshold`; [the staircase record](2026-10-25_A_LAP_OVER_THE_SAME_TEXT_FOUNDS_ONLY_WHAT_THE_LAST_LAP_MADE_REACHABLE_SO_LEARNING_CLIMBS_STAIRCASES_AND_STEPS_AT_EACH_FOUNDING.md) §2, §4).
- The October merge law founds a pair of present units into one when the complete code falls, charging the pair's choice
  `2 log₂ A + 1` and the alphabet's growth (atlas `hnn.founded-units`): 1,062 units on the GSM8K training problems.
- One law founds, prunes and recharts, and a coordinate the passage never reaches costs nothing (atlas `code.rank-one-founding`).
- A chain becomes its own part once meeting it whole costs less over its meetings than rebuilding it, and the reader keeps both
  paths at the cheaper and a bit (atlas `tower.chain-becomes-a-part-held-beside-its-pieces`, Lean `two_paths_code_le`).
- A charge is its news, so an address reads its own ratio and a heavy address saturates (Lean `delta_charge_contracts`).
- A stepped pass took 308 of 495 held units to 55 in October (the review, October 24 to 26).

## 3. The composition (0.65)

A founded unit `u` holds two quantities and a rate, and one inequality founds it, holds it and releases it.

```
n_u ← l · n_u + [u met]                     evidence: a leaky count, l = e^(−1/τ) a place, τ the store's leak
x_u ← x_u + (e − x_u) / (n_u + 1)           material: the leaky mean, its rate cooled by its own count
s_u = c_pieces − c_whole                    saving at a meeting, both codes read by the state before it
found ⇔ Σ_meetings s_u > log₂ |P| + 1       the charge: the pool's choice and the two-paths bit
held  ⇔ n_u · s̄_u > b_u                    the upkeep: b_u the unit's share of the store's background
```

**The charge is the pool's choice alone.** A code read meeting by meeting, each meeting coded by the state before it, pays its own
description. The first meeting spells the unit through its pieces, so its letters are paid there. A whole read by the level's own
face from its own leaky mean pays the material's precision, about `(A − 1)/2 · log₂ n`, inside its code as it learns. What is left
to charge is the choice among the pool's candidates, `log₂ |P|`, and the bit of keeping both paths. Charging the spelling again
counts the description twice: a six-letter word at `A = 155` would pay 44 bits above the pool's 20. `c_whole` is the level's own
code for the unit at that place, not a flat `log₂ U`, which overprices a common unit and underprices a rare one.

**The material moves at its own mean's rate.** The delta step at rate `1/(n + 1)` from the mean of `n` meetings is the mean of
`n + 1` (Lean `cooled_rate_is_mean`), and with the leak it is the mean over the leak's span. So a unit's rate is a state of its
own store and cools by its own travel, and no fixed-rate step reaches what a founding placed. This is October's sufficient
statistic. The stepped pass that erased 308 founded units to 55 is the configuration this replaces.

**The upkeep is a band, not the founding test run backward.** A unit met `m` times a lap holds its count at `m/(1 − l)` and climbs
toward it from below (Lean `leaky_count_fixed`, `leaky_count_rises_below_fixed`): a unit that keeps recurring keeps its evidence,
and one that stops leaves by the leak. Its description is paid once at its founding, so holding it costs only what its row costs
every other read, its share `b_u` of the background `√(‖F‖²/J)` that every read stands on. The unit is founded above
`log₂ |P| + 1` and released below `b_u`. The band between them is what carries a founding across the next lap. One threshold for
both, at a lap's fade, releases every unit that came in a burst.

**The cut.** Where a run's carry reads above the background it is cut whole at its ends (a word is cut only at its ends, the word
record §3). Depth is located at the read and never at the charge (the word record §22), so the store is charged at every meeting
and the founding decides only what the level above reads as a unit.

## 4. What it predicts

- G-Z58 (0.6): with the band, at least 0.9 of a lap's foundings are held after the next lap; with one threshold at a lap's fade,
  under 0.8.
- G-Z59 (0.55): on the same lap, the charge `log₂ |P| + 1` with prequential codes founds at least twice as many units as
  `L · log₂ A + log₂ |P|`, and the founded units' same-cut rate on recurrences stands within 2 points of the heavier charge's.

Both are fixed in `research/records/receipts/2026-11-26_nested_cycles/GUESS.txt` before the build is read. What does not transfer
from October: the merge law's alphabet growth is a flat code's price; on the store a unit's naming cost is the level's face, and
its growth is the background its row adds.

## 5. The cut weighs each start by the boundary before it (the lead's second cut form, November 28, 00:20 UTC)

The lead's first founding on 2,000 rows made 1,111 units, lengths 2 to 5 at the cap of `J/18 = 227` each and 123, 54 and 26 of
lengths 6, 7 and 8, under the charge `(n − 1)(c − log₂(U + 2)) > log₂ |P| + 1` with `n` a leaky count. Its first cut matched units
from the last anchor with keys counted from the run's start; the anchor moved with her news, the misalignment cascaded, epochs
went from 3.74 to 5.08 places and same-cut from 0.559 to 0.510. The second form counts keys back from a run's end and reads every
suffix of length 1 to 8 at each place: an anchor where a unit ends and none may still run, none where a suffix is a unit's proper
prefix (unless the epoch spans 8), and otherwise the news's anchor.

No unit has length 1, so every symbol that opens a unit marks a prefix at depth 1, and a test of membership suppresses a news
anchor at almost every place. **The composition (0.6): a prefix speaks only for a start that stands on a boundary.** Each suffix
`s_d` is a parse, a unit begun `d` places back, and it is as strong as the boundary before it, `a(t − d)`: one where her news
anchored or a unit ended there, the news-free prior elsewhere. Each key weighs by its leaky mass over the background `b`:

```
m_end(s)  = b + Σ n_u over units ending at s
m_cont(s) = b + Σ n_u over units with s as a proper prefix
w(d)      = a(t − d) · Π_(j<d) (1 − a(t − j))          the chance that t − d is the last boundary
end(t)    = Σ_d w(d) · m_end(s_d)/(m_end(s_d) + m_cont(s_d)) + Π_d (1 − a(t − d)) · news(t)
cont(t)   = Σ_d w(d) · m_cont(s_d)/(m_end(s_d) + m_cont(s_d))
cut at t ⇔ end(t) > cont(t)
```

The starts are disjoint parses of one string, so their masses add: the fibre's sum over parses (§17 of the word record), read
one-sided. A parse begun `d` places back is disjoint from the nearer ones only if no boundary stood between, so its weight is the
chance that `t − d` is the last boundary, `w(d) = a(t − d) Π_(j<d) (1 − a(t − j))`, and each key is read as its ratio,
`m_end/(m_end + m_cont)` against `m_cont/(m_end + m_cont)`. The first statement of this law (00:22 UTC) left the factor out, so
each start counted as if it were the last and the continuing side gathered about a quarter from every depth where a suffix opens
a unit (the lead's probe, 01:05 UTC: the units cut a unit's meetings whole 0.107 of the time against 0.093 without them, and less
at lengths 6 to 8); that is the formal thread's miss, scored in the receipt, and G-Z64 reads the corrected weights; the product of §23 there joins reads of one symbol and is a different composition. The weights come from her news and
the store's end marks and never from the cut's own past decisions, so nothing cascades and the cut stays a function of the last
eight places. Where no unit speaks every mass is `b` and the cut is her news anchor (Lean `cut_at_background_is_news`). A depth-1
prefix suppresses only right after a boundary, and there it competes on mass. The cap of eight is the store's own, since past the
longest unit no key has continuation mass. The cap of `J/18` a length binds at lengths 2 to 5 and is an extent set by hand; the
upkeep band of §3 sets the count where a unit's saving falls under its row's share of the background. G-Z60 and G-Z61 are fixed on
the stability read.

## 6. A candidate's ends are where its readings agree, read as her mean news after each suffix (the lead's stability read, 00:56 UTC)

On W134's end over the 16 held passages at 3,700 places, her news alone cuts a recurring word alike 0.576 of the time at 3.77
places an epoch. Every unit form cuts less alike: from the last anchor 0.510 (5.08 places), by membership 0.346 (7.95), by the
weighted parses of §5 0.450 (3.81, 2,074 units). G-Z60 and G-Z61 held, and the forms stand under the cut they were built on. The
units were founded from her epochs, which are one meeting's anchors and cross word boundaries ("e th", " of", "ing "), so a
candidate carries that meeting's noise and a suffix parse that ends inside a word carries the word before it.

**The composition (0.65).** A word's ends are where its readings agree (the word record §3). Agreement over meetings is a property
of the span's type, read as a mean over its meetings, never one meeting's anchor:

```
ν̄(s) ← ν̄(s) + (ν_(t+1) − ν̄(s)) / (n_s + 1),   n_s ← l n_s + 1      at each suffix key s_k, k = 1 to 8
end after t ⇔ ν̄(s_t) > ν̄(s_(t−1))                                  the depths joined as the product of their reads
inside ⇔ ν̄ falls                                                     the path does not branch, a split there is free
candidate = a run between consecutive ends, founded by §3's charge
```

`ν̄(s)` is her news at the place after the suffix `s`, a leaky mean whose rate cools by its own count (Lean `cooled_rate_is_mean`):
the stream's branching entropy after `s`, the same at every meeting of `s`. An end stands where it rises, where the paths that
pass through `s` part. Inside a word it falls, the path does not branch, and every split there reads alike (the word record's
"its inside is every split at once"). The depths join by the product of §23 there, so an unmet key is flat (Lean
`flat_factor_normalizes`) and the shallow keys, which reach no word before, decide inside a word. The chart is Harris's successor
peaks (1955), which the tree read at the second level on November 26 as the transitional dip (Saffran, Aslin and Newport 1996,
the record of a class's mean word §11); here it is read at the first level from her own news. The lead's proposal, runs between
places where her news anchors at nearly every meeting, is the same law with her anchor in place of her news; the mean keeps the
density and needs no fraction handed in. G-Z62 reads the rise cut alone, with no units, so the ends are read before any founding
stands on them; G-Z63 reads the units founded between them.

## 7. The units are the cut's vocabulary, and the cut's store holds only what her face lacks (the lead's reads, 01:25 and 01:27 UTC)

The rise cut with no units cut a recurring word alike 0.974 of the time at 2.07 places an epoch, and the peak cut, a rise with no
rise after it, 0.940 at 3.14, against her news alone at 0.576 and 3.77 (G-Z62 half held: the rate far over, the epoch under the
band; the band was the formal thread's own setting, and an epoch is set by no band). Units founded between the ends, 1,995 in the
peak form and 1,866 in the rise form, cut whole 0.309 and 0.386 of their meetings against 0.082 and 0.071 with news alone (G-Z63
missed), and 0.64 to 0.96 of the meetings whose first place the cut anchors, rising with length in the peak form. A unit is cut
whole only where its start is an end, so its share over all meetings is the starts' cover times the started share; a short unit
met inside a longer held unit is read inside it, which is the two paths of §2. Counting those meetings as whole lifts the peak
units to 0.697 and the rise units to 0.582, not to the 0.8 that G-Z67 asked: nesting explains part of the uncut starts, and the
rest stand where the word before reaches into the cut's keys. The stability is the type mean's, and the units are its vocabulary.

A same-cut rate is read with the cut's density and where its ends fall: a cut that is a function of the last eight symbols cuts a
recurring word alike wherever the word before does not reach its keys, and a cut at every place cuts every word alike. Read
against the spaces, 0.972 of the places after a space carry a peak end (her news alone 0.600), and 0.519 of the peak ends fall
there, the rest inside words (G-Z65 held): the peak cut keeps the word's ends and cuts about once more inside a word.

**The composition (0.6).** The mean of her news after a suffix is the mean of her own face's entropy there plus the mean of what her
face lacks: a cross-entropy is the entropy of her face and the divergence of the stream from it.

```
ν̂(s_t) = H(p_t) + δ̄(s_t)                                    her face's entropy for the next place, plus the store
δ̄(s) ← δ̄(s) + ((ν_(t+1) − H(p_t)) − δ̄(s)) / (n_s + 1)     at k = 1, 2, n_s ← l n_s + 1 (Lean cooled_rate_is_mean)
end after t ⇔ ν̂ peaks at t                                   as in §6
```

Her state already reaches past eight places, so the long depths are hers to read and need no keys. The store holds the residual,
which is her miscalibration after a short suffix and no larger than the divergence, keyed at depths 1 and 2. The full field of §6,
a mean per depth to eight, is the host ruler's own quantity and is lawful as a store on her rings with entries shared at a
residue. It is held beside this form as the configuration to build if the meeting's own entropy loses the stability: `H(p_t)`
belongs to the meeting, so the cut is no longer a function of the type alone, and G-Z66 reads what that costs. Units of units are
founded by the same charge from the runs of these units, the staircase of October 25, and no epoch is handed to the level above.

The lead's read of 03:23 UTC took that cost: the meeting's entropy with the store of what it lacks cut alike 0.764 of the time at
3.21 places, the divergence a mean 0.0163 nats, so her meeting drove the cut (G-Z66 missed), and the composition above is withdrawn
for the cut. The type form stands, and its depth is short: the type mean at depths 1 and 2 alone cut alike 0.947 at 3.16 places, level
with depth 8, on 8,825 keys.

**A depth speaks over its field's own background (0.6).** On a store addressed on `J` circles, each depth a mean field `M_k` and a
count field `C_k = Σ_v n_v χ_v`, a key's count reads its own `n_u` and a crosstalk of variance `Σ_v n_v²/(2J)`; since
`‖C_k‖² ≈ J Σ_v n_v²`, the field's background is `b_k = ‖C_k‖/(J√2)`, read from the field itself. The depths join by
`w_k(s) = (Ĉ_k(s) − b_k)_+`: a depth speaks for a suffix only where that suffix was met more than its field's noise, which is §3's
upkeep band read at the cut and the floor of the suffix store's ruler. A weight taken over zero gives half the unmet deep keys a
crosstalk weight near `b_k`, and that weight follows the word before.

The lead's read of 03:31 UTC scored it: over zero, depths 1 to 8 at `J = 4,096` cut alike 0.874 (G-Z68 held), and over `b_k`
0.865 (G-Z69 missed), since `b_k` is the commonest keys' crosstalk (`b_2 = 424` against a depth-2 key's mean of 70 meetings) and the
weight over it silences the rare keys without separating them. Depths 1 and 2 kept 0.645, 0.774 and 0.815 of the type cut's ends at
`J = 1,024`, 4,096 and 8,192, and the share of places after a space carrying a peak end fell from 0.969 to 0.753 (G-Z70 half held:
the same-cut rate stood near 0.9 by construction, and the field's size showed in where the ends fall). The count-cooled step read
a run's mean with 2.5 nats rms a meeting at 4,096.

**A key's charge stands at its residues (0.65).** On `J` circles each key's charge is spread over every entry, so the crosstalk at
every key is the sum over all keys' charges and the commonest set it; the step at `1/(n + 1)` is a mean only where a key's read is
its own entry (Lean `cooled_rate_is_mean`), so a key's first meetings, charged at rate one, enter every other read and nothing
repays them. On two coprime rings `p₁` and `p₂`, each key's charge stands at one residue a ring, an entry holds a sum and a count
shared only by the keys at that residue, its mean is the sum over the count with nothing left elsewhere, and a heavy key pollutes
its own residues alone. The rings tell `p₁ p₂` pairs apart: resolution bought by agreement among coprime parts, the grain law of
November 21, and the rows a symbol's word shares at a residue (November 12). A key is read at the ring whose count is least, an
upper bound on its own count, so its weight needs no positive part. A leak on the sum and the count is the store's upkeep of §3 and
enters as its own arm; a leak common to the sum and the count leaves their ratio the leaky mean, so at a fixed state it moves only
the weights and the tracking. The lead's read of 03:35 UTC held it (G-Z71): on two primes near 4,096 the store keeps 0.996 of the
type cut's peak ends, and its read of a run's mean errs 0.17 nats rms against the phasor store's 2.5.

**A deeper run speaks by its increment over its parent (0.55).** The type cut's depths join by their counts,
`ν̂ = Σ_k S_k / Σ_k N_k`, and every meeting of a run is a meeting of its last octet, so `N_1 ≥ N_2 ≥ … ≥ N_8`: the last octet
weighs most at every place, and a deeper run moves the read by its share of the counts, most where it agrees with its parent. That
depths 1 and 2 stand level with depth 8 is then the join's and not depth's: the last octet alone keeps 0.958 of the type cut's
peak ends at depths 1 and 2 and 0.947 at depths 1 to 8, and cuts 0.951 alike at 3.06 places (G-Z72 held). The flag of the
word record's §23 joins nested reads by their increments: a run reads as its parent's mean moved toward its own at its credibility,

```
m̂_k = m̂_(k−1) + Z_k (m_k − m̂_(k−1)),   Z_k = N_k / (N_k + c_k)
```

where the count join is `c_k = N_(k−1)`, the parent outvoting the child, and `c_k = 1` is the cooled step of §3 begun at the
parent's read, a new run starting where its shorter suffix stands. The store's own spread sets `c_k` between them: the variance of
her news within a run over the spread of the children's means, a third sum at each residue with the same leak (Bühlmann's
credibility, 1967). It enters as its own arm after the residue store.

## 8. A cut is read as the writer can name it (the lead's forward read, 08:50 UTC)

On the store's lap the held cavity read her text 0.0235 nats a place cheaper than the control's, and her forward code on 100 held
cut rows (19,200 places) read 1.0931 against the control's 1.0846, worse at every octave of age past the cut and most at age 1
(+0.048), the worth of the past about equal on both.

**The composition (0.8 on the take, 0.7 on the cause).** A section is crossed in the stream's order, so a line whose product is its
writes is taken on the code its writer draws from, `Σ_t −log p(x_t | x_<t)`; the atlas measured the regime on November 21
(`release.writer-regime`: what the field founds where its sites hear both sides is not what it writes where they hear only the
past). The cavity is a ruler of what the state holds, and two arms compare on it only where neither arm's input at a coded place is
a function of that place. The store's cut is: an anchor stands at `t` where the rise at `t − 1` has no rise at `t`, and the rise at
`t` reads her mean news after the run ending at `x_t` (`Units::rise_anchors`), while a region's training cut is drawn over its own
classes on both sides (`level_cut_units` with `before` false on the card), so a site at `t` reads a phase its own symbol placed.
The cavity credits that as code; the writer cannot name it, and the place that opens an epoch pays most. The repair is the strand's
law of November 18 read at the store's anchors: an open site at `t` reads only the anchors `x_<t` names and stands in the epoch of
the place before it, as `level_anchors_before` gives her news. It enters as one change, the same cut and the same units with only
their reading made causal; the rise form, which decides an end from `x_≤t` alone, changes the cut, the epochs and the units, and is
an arm of its own. G-Z73 reads the one-sided peak.

## 9. The store's excess stands where her face is open, as the added row's price, which the level's own face removes (the lead's reads, 10:50 and 11:00 UTC)

With the peaks read one-sided (W135c, from the same store), her forward code on the 100 held rows read 1.0916 against the control's
1.0846, the gap +0.0070 where W135r's was +0.0085, and in the 100 places just past the reach ruler's cut at place 256 1.402 against
1.343; the cavity's credit fell from −0.0235 to −0.0138 (G-Z73 missed). The causal read removed the share of the cavity's credit that the coded symbol placed and left the
forward excess, which is no leak.

**The composition (0.7).** A row handed into her state pushes her logits by `δ_t`, and the code at `t` changes by

```
Δ(t) = log E_(p_t) e^(δ_t) − δ_t(x_t) ≈ ½ Var_(p_t)(δ_t) − (δ_t(x_t) − E_(p_t) δ_t)
```

the first term the row's price, largest where her face `p_t` is open, and the second its news, zero where her state already holds
what the row carries (atlas `code.handed-row-enters-at-its-capacity-price`; W133s on November 27: first letters +0.0546, marks
+0.0564, spaces +0.0185, letters inside +0.0180). By place class on the same places, W135c less the control reads +0.0156 ±0.0046 at
first letters (her code 2.498 nats), +0.0227 ±0.0086 at digits (2.032), +0.0060 ±0.0015 at letters inside a word (0.767), +0.0019
±0.0023 at spaces (0.348) and +0.0004 ±0.0084 at marks (1.924), inside its noise (G-Z74 half held): the excess follows her open
places. The peak cut opens most epochs at a word's first letter, where her face is most open, and the row handed there carries the
unit just closed, which lies inside her hearing, so its news is near zero. A
second lap sheds the price's transient, about 0.68 of it a doubling of sections on W133s's fit, over a floor that only the row's
news lowers. The repair is the review's steps 2 and 3: the level reads by its own face, joined to hers as a factor,
`p ∝ p_her · p_level^w`, so that where it knows nothing past her the factor is flat and costs nothing (Lean
`flat_factor_normalizes`), with `w` its news over its price, and the added row removed. At the second lap the gap stood at
+0.0082 ±0.0015 (G-Z75 held): the first letters' excess fell to +0.0066 while the closed classes rose (spaces +0.0048, marks
+0.0164), the part drawn at her open places shedding and the price's flat part, alike in every class, standing.

## 10. The level's own face is a product of its rings over the units it holds, with an escape that her spelling codes (the lead's step 2, 11:20 UTC)

The review's second step gives the level its own face: after epoch `j` the level's state reads a density over the next epoch's
word, keyed as the word's residues on two coprime rings (4,093 and 4,091, the addressing of the marks and the rise store), compared
with the word that comes, its covector deposited by the one law.

**The composition (0.65 on the join of the rings, 0.6 on the normalization, 0.6 on the order, 0.7 on the escape's lane).**

```
p(u)    = (1 − p_esc) F₀(r₀(u)) F₁(r₁(u)) / Z        over the held units u
Z       = Σ_(u held) F₀(r₀(u)) F₁(r₁(u))
p_esc   = σ(w_esc · x̂¹_j + b_esc)             an epoch no held unit matches, read from the level's state (below, G-Z80)
δ_i(r)  = q_i(r) − π_i(p)(r)             each ring's descent at residue r, π_i(p) the held density's marginal on ring i (zero at an escape)
δ_esc   = 1[esc] − p_esc                  the escape's descent
C¹_j    = −log p(u_(j+1))                 a held word
C¹_j    = −log p(esc) + Σ her code over the epoch's places      an unheld word, spelled by her face
```

Each ring trained on its own covector counts the word twice: where a held word is alone at its residues, `F₀(r₀) ≈ F₁(r₁) ≈ P(u)`,
so their product stands near `P(u)²`; the joint covector, the joint charge of the suffix store's ruler, lets the two factors share
what they both carry, as the depths of §23 of the word record join by a product. Normalized over the whole grid of residue pairs,
the product spends its mass on pairs no word holds and codes a held word near twice its unigram code; normalized over the held units
alone, it pays without bound at the first new word, which is the cache's failure. With an escape whose mass opens at the level's own
leaky count of epochs no held unit matched and moves with its state (below), an unheld word is coded by her spelling, the two paths of §2 (Lean `two_paths_code_le`), and
the unigram the face must beat takes the same escape.

The product join to her face waits on this face's pass and enters as its own arm from its state, since a factor that carries no news
past hers is flat (Lean `flat_factor_normalizes`) and reads nothing. The factor is worth most at an epoch's first letter, where her
face is most open (§9), and the one-sided peak of §8 names an epoch's close only at the place after its opening, so the factor would
reach from the second letter. The peak is named in time by expectation (0.55): an end after `t` where the rise at `t` is not
expected to continue under her face, `E_(p_t) ν̄(s_t x) ≤ ν̄(s_t)`, the strand's law that an open place carries its expected news.
G-Z76 reads the premise, the next word from the level's state. The lead's read of 11:30 UTC held the expected peak (G-Z77): it keeps
0.909 of the peak cut's ends, cuts a recurring word alike 0.950 of the time at 3.29 places an epoch, and puts an end at 0.990 of the
places after a space, each end named from `x_≤t` and her face.

The expected peak enters as its own arm before the face (0.6), and the face trains from that arm's state: the cut moves what every
part of the level reads (its epochs, its units' ends, the place its row arrives), and the face is trained over the epochs the join
will read. With the added row as it stands, naming the close in time moves the newest row onto the first letter, where her face is
most open, carrying a unit her state already holds, so by §9 the first letters grow dearer, and their gain comes with the factor
join alone (G-Z78). The lead's parity of 12:05 UTC found the law of §8 broken inside the region path that the builds read: the
host's regions were cut over classes holding each open place's target, and the card's training regions over a spurious class 0
there. The forward reads went through the two streams, whose known stream holds only written classes, and stand; the held cavity
is a host region read, so its credit to the store's arm carried the target as well. The repair reads only written classes on both
realizations, and the arm and its control (the peaks read a place late) both run on it. The arm held the law (G-Z78, the lead's
read of 16:40 UTC): naming the close in time cost +0.0027 ±0.0011 nats a place, +0.0130 ±0.0039 at first letters and nothing
beyond its noise elsewhere, so the repair is the factor join, never a better-timed cut; and the repair to written classes took
about a third of the store's forward cost (+0.0056 over the plain line against +0.0082).

The premise held (G-Z76, the lead's read of 15:26 UTC): on W135c's end, a linear discriminant from the level's state after an epoch
(64 words) over the 2,156 held units and an escape codes the next epoch's word at 6.165 bits against the escaped unigram's 6.526,
a gain of 0.3605 ±0.0036 bits an epoch (0.459 where the successor is held), its shuffle −0.020, so the face's law enters at the
face. On a cut read a place late, an end after `t` stands only where `x_(t+1)` does not continue the rise, so where an epoch ends
is a function of the next epoch's first symbol and its word carries part of it; the same read on the cut named in time is the
premise with that removed (G-Z79), and a reason to train the face from that cut.

On the cut named in time (W136e, the lead's read of 15:56 UTC) the same ruler read +0.294 ±0.007 bits an epoch, with 0.563 of the
epochs escaping against 0.378, and +0.705 where the successor is held against +0.459 (G-Z79 missed, and no hand-over): the units
had been founded between the shifted peak's ends. **A face trains over the units its own cut founds (0.7).** Its code is
`C¹ = s_esc (−log p(esc) + her spelling) + (1 − s_esc)(−log p(u))`, so a vocabulary founded on another cut moves the escape share
and the yardstick with it, and a face trained there learns the escape more than the words; the founding law founds at each
crossing from the cut that stands (§3, atlas `code.rank-one-founding`), and two premise reads compare only at a held set founded on
each one's own cut. G-Z80 reads the units refounded between the named-in-time ends.

G-Z80 missed on both clauses (the lead's read of 17:08 UTC, its record of November 28 §16): refounded on W136e's own cut (W136eq,
541 units founded, 2,697 held), the read escaped 0.533 of the epochs and gained +0.3256 ±0.0038 bits an epoch, +0.521 where the
successor is held. The clauses were one guess, since the gain is a mean over two parts:

```
G = (1 − s)·g_h + s·g_e       s the escape share, g_h the gain where the successor is held, g_e where it escapes
```

| state, units | s | g_h | g_e | held part | escape part | ruler's spread | planted |
|---|---|---|---|---|---|---|---|
| W135c, its own cut's | 0.378 | 0.459 | +0.198 | 0.286 | +0.075 | 16 | −0.020 |
| W136e, the peak's | 0.563 | 0.705 | −0.025 | 0.308 | −0.014 | 8 | −0.084 |
| W136eq, its own cut's | 0.533 | 0.521 | +0.154 | 0.243 | +0.082 | 16 | −0.019 |

At W136eq's parts a gain of 0.36 needed `s ≤ 0.44`. The ruler (`tools/next_unit_ruler.py`) gives the escape a class of its own,
with a mean read from the level's state and the one spherical spread every class shares, chosen on the even rows from 1 to 128, and
it reads a held unit its fitted half never met as the escape (1,358 classes against W136eq's 2,697 held units). W136e's trade of
parts, and its planted floor, are its spread chosen at half the others' width: a narrow spread codes the broad class (every unheld
word) worse and the tight ones better. W135c and W136eq compare at one spread: on the cut named in time more of the epochs escape
and an escape is a little less foreseen, while a held successor is better foreseen. The premise stands on every cut.

**The escape is a lane of the level's state (0.7).** Whether the next word is one the level holds is news its state carries
(+0.154 bits at an escaped epoch, 0.082 of W136eq's 0.326). The face reads it as `p_esc = σ(w_esc · x̂¹_j + b_esc)`, descending
`1[esc] − p_esc` at every closed epoch as the comparisons run, with the rings trained on held targets alone. A bias that descends
`1[esc] − σ(b)` at the deposit's rate has the escape's mean as its fixed point, so it is the leaky count of unmatched epochs in the
logit chart, and the count and the comparison are one store (`cooled_rate_is_mean` read in that chart, `agent-inferred`); a
crossing that founds units opens it again at the new count's logit. An escape held at its count codes every escape at its unigram
and gives up the escape part, so the face's gain would stand at most at the held part (0.243 on W136eq). **The face opens at the
escaped unigram (0.7):** each ring's bias opens at the held units' leaky counts (`b₀(r₀(u)) + b₁(r₁(u)) ≈ log n_u`, half on each
ring where a unit is alone at its residues), the escape's at its count's logit, and `w_esc` and the rings' weights at zero. Opened
at zero, the face is uniform over the held units, 12.5 bits a held epoch on W136eq against the unigram's 9.64, about 1.3 bits an
epoch paid before any news, and a lap would spend itself on the counts. **The face's covector stops at its own blocks first
(0.7):** the premise read the level's state as it stands, so the first arm takes what was read with one change, and the reach into
the level's ticks and restriction is a second arm with the first as its control. Her fine loci take the level's comparison only
through step 3's join, where the two codes become one comparison at her face. Before the join, a comparison the line does not take,
reaching her loci, is the pull through the shared fine field that cost every register
([the record of November 23](2026-11-23_THE_LEVELS_RECEIPT_AT_EVERY_PLACE_ASKS_THE_WORD_BEFORE_FOR_A_LAW_IT_DOES_NOT_HOLD_AND_ITS_PULL_RUNS_THROUGH_THE_SHARED_FINE_FIELD_SO_IT_COSTS_EVERY_REGISTER.md)).

## 11. The join at her face is the level's two paths as a ratio to her face, raised to a located exponent (the lead's step 3 questions, 18:27 UTC, and its opening read, 18:52 UTC)

Step 2's face is built (#1227): its lap W137f runs beside its control W137q, and on the 100 held cut rows it opens at 5.40 bits an
epoch, 10.25 at held successors over 48% of the epochs and 0.90 at escapes, its held successors 0.013 cheaper after 30 sections.
The review's third step joins the level to her face, `p ∝ p_her · p_level^λ` with `λ` the level's own confidence, and takes out
the row the level adds into her states. The lead asked the factor's form, the confidence's law, the covectors and the order.

**The level's two paths (0.65).** At a place `t` inside epoch `j + 1`, with the epoch's letters `π` before it, the level holds two
paths: a held unit that continues `π`, and the escape with the units that end at `π`, whose next letter is her face's.

```
f(x)    = Σ_(u ⊐ πx) p_j(u) / Σ_(u ⊐ π) p_j(u)                       the held units' next letter, over units strictly continuing π
ρ_t     = log Σ_(u ⊐ π) p_j(u) − log( Σ_(u = π) p_j(u) + p_esc · P_her(π) )      the level's read power, its posterior log-odds
α_t     = σ(ρ_t)                                                      its posterior that a held unit continues π
r_t(x)  = 1 − α_t + α_t f(x) / p_her(x)                               the two paths' predictive as a ratio to her face
```

with `P_her(π)` her spelling of the prefix as it ran. The two paths' predictive is `p_her · r = (1 − α) p_her + α f`, which sums
to one wherever her face does (Lean `two_path_join_normalizes`, `two_path_join_factor`); over an epoch the chain rule gives
`−log(p(u*) + p_esc · P_her(w))`, the two paths' joint code of the word `w` (Lean `two_paths_code_le`). The ratio `r` is the
level's news relative to her: where she already gives the unit's letter, `f / p_her` stands near one and `r` near flat.

**The first form, read at its opening (scored a miss).** The answer of 18:35 UTC joined the paths as their mixture, `p = p_her · r`
with slopes on the confidence (`α' = σ(a ρ + g)`, descending `(β − α')(1, ρ)` with `β = α' f(x_t) / p(x_t)`, Lean
`two_path_confidence_covector`, `two_path_her_share`), and read the mixture as a Bayes mixture over one depth's listed paths that
§23 of the word record did not reach. The lead built it, host and card sharing one function, and opened it on W136ef's state, the
face at its step-2 opening (18:52 UTC): over 20 dev rows (6,000 places) her own face codes 2.2878 bits a place and the joined
2.4223, +0.134, and at the 4,703 places the join reaches (78%) 2.4254 against 2.5970. §23 reaches it: `f` is the level's letter
density without her context, standing under her face wherever she already spells the word, and a mixture with a component under
the face it mixes with gives the target no more than that face (Lean `mixture_with_flat_le`). Written as her face times a ratio, a
mixture is still a mixture.

**The join (0.65).** §23's law (G-Z57) joins the two paths by their ratio raised to a located exponent:

```
p(x)    ∝ p_her(x) · r_t(x)^(λ_t),   Z_λ = Σ_x p_her(x) r_t(x)^(λ_t)          a sum over the alphabet at each place
λ_t     = g + a ρ_t                                                     opened at λ = 0, g = a = 0
δ(g, a) = ( log r_t(x_t) − E_p[log r_t] ) (1, ρ_t)                      the exponent's descent
```

At `λ = 0` the factor is one, so the join is her face exactly and costs nothing (Lean `flat_factor_normalizes`); `λ = 1` is the
mixture, which the exponent reaches only as far as the level's news pays. The exponent's descent is live at its opening, where a
sigmoid opened at a negative shift would carry a covector proportional to its own confidence and start asleep. With `r`'s `p_her`
and `P_her(π)` held as read (`agent-inferred`, 0.6: their covectors into her faces would ask her to spell a held unit worse to
raise the level's news), her logits take `p − q` exactly, so at a letter the level spells whole she learns nothing of it and at an
escape she learns as before: the receiver's news, `κ = S ⊖ E`, where what the receiver already predicts cancels. The face keeps
W137f's own comparison and its blocks in this arm, and the join's covector reaches her and `(g, a)` alone. The 18:35 UTC answer that
the face take the joined covector only held for the mixture, whose covector summed over an epoch is the two paths' code; at
`λ = 0` it would stop the face. The join's reach into the face is an arm of its own.

**The order (0.7, Fable's milestone check of 20:35 UTC).** Taking out the row is taking out the prolongation `B⁻` with `b_B⁻` and
the slow store's `B_bank`, which add `v⁻(j)` into her fine states at the sites that read epoch `j`, so that the level reaches her
only through the factor. The order given at 18:35 UTC, the join first and then the row out with the level's ticks and restriction
taking the joined covector through `x̂¹`, starves the level: that covector is `λ` times the factor's, and W137f's level (no receipt,
no inside, no slow store) is trained only by her comparison through the row, its face's covector stopping at the face's blocks, so
its state learns to help her letters and its face codes a held successor near 9.1 bits where she spells that unit for about 5 or
less (Fable's estimate from the lead's class means). A factor with no news past hers is flat, and `λ` stays near zero. The level
deposits from its own comparison at its own loci (the review's F6), and the order is three arms of one change each: the face's own
covector reaches the level's ticks and restriction, kept inside the level (the `inside` route of November 26), with the row in;
then the row out; then the join, on a level that has news. The join's lap may run beside them, its guess fixed as flat and its
number at its first sections, and it reads the level's news past hers as its located `λ`. Before the first, step 2's pass is read
at its consumer: per held unit where a word opens, the face's code `−log₂ p_level(u)` against her spelled code of the same unit at
that place, at W137f's and W137q's means. The join has news only where the first stands under the second, since `r` at the unit's
letters is that comparison made letter by letter; with half the epochs escaping, the level speaks on half its clock until the
crossings grow its vocabulary.

**The level's news past her is a unit she has not met, named from its vocabulary (0.65; the lead's consumer read of 20:55 UTC and
its partition of 21:00 UTC).** On W137f's lap mean over 100 held cut rows, at the 5,493 epochs whose successor is held, the face
codes the unit at 9.007 bits where her spelling, the sum of her own codes over the unit's span, is 4.741: the face is 4.27 bits
dearer, it codes under her for 9.5% of held units, and the summed news `n = E_u max(0, s(u) − c(u))`, with `s` her spelling and `c`
the face's code, is 0.131 bits a unit. The share under is flat in the unit's length (0.090 to 0.099 from two letters to five, 0.08
to 0.19 from six to eight); the opening face on the same cut reads 10.250, 5.0% under and 0.094 of news. Step 2's own readings on
that mean: 4.879 bits an epoch against the opening's 5.411, 5.047 for a count of single units fitted on the other half of the rows,
and 5.290 with the states deranged within each row, so the state carries 0.41 bits an epoch. The guess fixed on it at 20:59 UTC
read the level's news as address, a unit of the row recurring where her letter readout could not conjoin it (G-Z81), and missed the
reverse way: of the 522 units the face codes under her, 0.218 were met earlier in the row against 0.386 of the other 4,971 (0.258
against 0.441 among the top third by count), so the face's share under is 11.8% at a unit new to the row and 5.6% at one met in
it. She copies: a unit her reach holds she spells cheaply from her own past, and the level's unit prior beats her only where her
reach holds no copy and her constitution must spell the unit letter by letter. Her spelling is therefore two terms, her copy where
her skins hold the unit and her constitution's spelled prior where they do not, and the level's news past her is the second term's
excess over a unit named from the level's vocabulary. The rows are about 375 places and her skins 650 to 1,040, so on these rows
every recurrence is hers to copy, and the level's own reach, a unit met beyond her skins, cannot show: it is read on passages longer
than her skins, against units new to the passage (G-Z84). The join's gain is bounded by the news, `n` times the held units a place,
about `0.131 × 0.146 ≈ 0.019` bits a place, reached only if `λ` picked out exactly the units under her; `λ = g + aρ` cannot tell a
copy from a new unit, so it opens flat. Her copy is legible at the place from her own face, whose spread falls where she copies, so
the exponent's next term is her face's entropy, `λ = g + aρ + b·h_her`, opened at `b = 0` and descending
`(log r(x_t) − E_p log r)·h_her` (`agent-inferred`, 0.6: a path's exponent in a product is its precision, and each path reads its
own precision by its own spread). A uniform fall `Δf` of the face's code raises the news by `Δn ≈ s_under·Δf`; a level whose ticks
learn to copy lowers its code most where she is already cheap, which also keeps `Δn/Δf` small, so G-Z82's ratio clause no longer
parts naming from copying. G-Z81 to G-Z83 (fixed 20:59 UTC) and G-Z84 (21:03 UTC) score the readings.

**The level learns what she holds when its own comparison reaches its ticks, and the shared restriction charges her (0.65; the
lead's read of W138t, November 29, 00:30 UTC).** Step (a) carried the face's covector through the level's lane chart's adjoint, its
ticks in reverse and the restriction's `A` and `b_A`, as a stream that stops there, with the row in (e5s5, card and host equal at
every entry; 3,000 sections in 5,007 s). At its lap mean on the 100 held cut rows the face reads 4.224 bits an epoch against
W137f's end's 4.879, held successors 7.801 against 9.007 and escapes 0.862 against 1.029; with the states deranged within each row
it reads 5.654, so the state carries 1.43 bits an epoch of the next unit against 0.41. Against her spelling, by met in the row, new
and all: the share under her 0.112, 0.195 and 0.164 (W137f 0.056, 0.118, 0.095), the news a unit 0.105, 0.237 and 0.188 (0.060,
0.173, 0.131). On the 2,877 epochs whose successor and position match, `Δf = 1.247` bits a unit and `Δn = 0.054`, so
`Δn/Δf = 0.043` (met 0.036, new 0.047), under the uniform shift's `s_under = 0.095`: the fall stood at units where the face was far
dearer than her, which it does not carry under her, so the level learned what her state holds and its news past her grew by a
twentieth of its fall. Her own code rose from 1.7575 to 1.7701 bits a place (0.0087 nats): `A` and `b_A` now take two comparisons,
and the row hands her a state drawn toward the units, which is the added row's price `½Var_p(δ)` raised where her face is open
(`agent-inferred`, 0.6). The two terms of her spelling read here as before: the share under at a met unit doubled and at a new unit
rose by two thirds, and the news at a new unit still stands at 2.3 times a met unit's. The join's bound rises to about
`0.188 × 0.146 ≈ 0.027` bits a place. G-Z82 is scored against W138f (W137f continued, the face's own blocks alone); G-Z85 (00:36
UTC) scores the row's price by class and step (b). By class (the lead's read of 00:45 UTC, her forward code over the 19,200 places past the cut
at 256) her rise is +0.0062 ±0.0019 nats a place: first letters +0.0200 over 2,742 places, inside a word +0.0024 over 11,138, spaces
+0.0083 over 3,036. A place pays 8.3 times more at a first letter than inside a word, which places the price where her face is
open; the first letters carry 0.46 of the rise, so G-Z85's first clause, at least half, missed narrowly by the count of places
inside words.

**Against its control the price is broad, and it is the shared restriction's (0.65; the lead's read of 02:22 UTC).** W138f, W137f
continued with the face's own blocks alone (3,000 sections in 4,343 s), is (a)'s control. Its face reads 4.796 bits an epoch, held
successors 8.775 and shuffled 5.389 (the state carries 0.59 bits an epoch, against W138t's 1.43); its share under her is 0.066,
0.124 and 0.102 by met, new and all, and its news 0.074, 0.168 and 0.133 a unit. Paired on 5,184 epochs, W138t against W138f reads
`Δf = 0.961` bits a unit, `Δn = 0.054` and `Δn/Δf = 0.056` (met 0.036, new 0.066): G-Z82 held on both clauses. Her forward code on
W138f reads 1.0877 nats a place, so the control fell 0.0054 from W137f's end, and W138t stands +0.0116 ±0.0013 over it: first
letters +0.0191, inside a word +0.0075, spaces +0.0121, marks +0.0208, digits +0.0140. Read against its control, then, the price
is not where her face is open alone: a first letter pays 2.5 times an inside place (not the 8.3 read against W137f's end, which
carried the control's own fall), and the first letters carry 0.24 of it. The price has two parts (`agent-inferred`, 0.6): a broad
part, about 0.0075 nats a place at every class, the help the row gave her lost when `A` and `b_A` turn toward the units; and an open
part, about 0.012 more at a first letter, the added row's `½Var_p(δ)`. Both stand on the one material that takes two comparisons.
With the row out her covector no longer reaches `A` and `b_A`, which then take the face's comparison alone, so step (b) removes both
parts at once, and the level reaches her only through the join's factor. Her writes read the same order (the lead's long panel,
05:03 UTC): 215 of 279 words in the lexicon on W138f (77%), 191 of 261 on W138t (73%) and 68% on W137f's end, so the control's lap
raised them and the shared restriction's price took part of that back.

**The exponent rose and bought nothing, as the news bounds it, and she complements the level she is joined with (0.65; the lead's
read of W138j, 04:20 UTC).** W138j trained the join's exponent from W137f's end beside W138f (3,000 sections in 7,068 s, the join's
host part about 2.4 s a section). At its lap mean on the 100 held cut rows (44,800 places, 0.735 of them reached) the slopes read
`g = 0.177` and `a = −0.0062`, and 0.182 and −0.0065 at its end. The joined code stands +0.0000 ±0.0004 nats a place against
W138f's own (by register +0.0007, −0.0005, −0.0002, +0.0004, −0.0003), 0.0007 under her own code on the same state, and the face
reads as the control's (4.794 bits an epoch against 4.796). G-Z83 held: about 0.001 bits a place under her own, against a ceiling
of 0.01 and a bound of about 0.019 at W137f's news. Her own code on W138j stands 0.0007 over W138f's: her logits take the joined
face's `p − q`, so she leaves to the factor what it carries, and the gain the join makes over her own code is the share she has
handed it, with nothing left over against the control. This is the product's own law, each factor descending the joined comparison
and so fitting the other's complement (`agent-inferred`, 0.65), and it means that her code read alone is no measure of a joined
line: the joined code against the unjoined control is. The negative `a` reads the copy law from the other side: where the level's
held units cover a prefix (`ρ` large) she is copying and her letters are sharper than the level's ratio, so the exponent leans away
there; `λ = g + aρ` has no term that tells a new unit from a copy, and at the level's present news it opens a ratio that she then
absorbs. Two things decide whether the join can buy more: the level's news, which inside her skins is a new unit named from its
vocabulary and stood at 0.13 to 0.19 bits a unit, and a term that places `λ` at new units, her face's spread (21:03 UTC above).
The read that decides whether the level holds anything she lacks is G-Z84's, on passages longer than her skins.

**A level reaches past her skins only by a ring whose period passes them, and this line's level has none (0.7; the lead's read of
G-Z84, 04:51 UTC).** On the 16 long held rows (3,702 places each, 15,514 compared epochs, 9,465 held successors) at W138t's end, a
held successor is far when its row last had that unit as a successor more than 1,040 places earlier, near within that, new
otherwise. New: 3,363 units, share under her 0.271, face 9.36 bits, her spelling 7.31, news 0.294 a unit. Near: 5,358, 0.236, 5.91,
4.41, 0.196. Far: 744, 0.216, 7.89, 5.80, 0.186. Far over new reads 0.80 against at least 1.2 guessed, and 0.80 again with a skin of
512 (1,593 far units): G-Z84 missed. On the long rows her own code is 2.025 bits a place and the face codes 24.7% of held units
under her (16.4% on the cut rows), news 0.230 a unit: the level's news is naming, larger where her prior is wider. Its ticks carry
one or two epochs (W133s's read of November 26), and W137f's line carries no slow store, so the miss measures the missing part. A
ring faded at one e-fold a turn holds about its period `P` on its own clock, so it reaches about `P·ℓ` places with `ℓ` the places
a tick of that clock spans; a level hands down what lies past her skin `S` only from rings with `P·ℓ > S`. The bank built on
November 26 (`Scale::bank`) holds octaves 2 to 64, inside her skins on any reading of `ℓ`; its count of six was read at ages of at
most 16 epochs, where periods 128 and 256 sit far inside their own reach and could show only a lift from 0.032 to 0.043 (G-Z22). A
ring's worth is read only at ages near its own reach, on passages longer than it; the bank's octaves are then derived, from the first
past `S/ℓ` to the last inside the passage's own length on that clock, never picked (`agent-inferred`). The formal pass of 04:52 UTC
took `ℓ` as 8.6 places, which is a held unit's length, and gave `P ≥ 128` up to 512; the lead derived it from the level's own clock
on W136eq's 78,147 epochs of the premise rows, 1.64 sections and 3.86 places an epoch, so a period counted in sections reaches about
`2.35 P` places, past 1,040 places at `P ≥ 442` (the octave 512) and across a 3,702-place row at about 1,575 (the octave 2,048):
octaves 2 to 2,048, eleven rings, built as `Scale::face_bank` (e5s9). Reach is worth at most what a far unit costs her over a copy,
about `744 × (5.80 − 3) / 59,232 ≈ 0.035` bits a place on these rows, beside naming's 0.027 on the cut rows. With the row out the
bank's read enters the level's face, `x̂_face = x̂¹ + release(B_face r̂(bank), 24)` with `B_face` founded at zero, and its
covector returns through `B_face`, the bank's lanes and its reverse into the restricted states, in the face's own stream; G-Z87
(04:52 UTC) scores that arm, W140k beside W140b.

**With the row out the level is a reader of her states, and she trains as a plain line from where she stood (0.7; the lead's read
of step (b), 08:31 UTC).** W139b (W138t's end with the row out) and W139t (W138t continued), both on e5s8 with parity unequal at
none, at lap means on the 100 held cut rows: her forward code 1.1483 against 1.1035 nats a place, a gap of +0.0448 ±0.0024 (first
letters +0.069, inside a word +0.040, spaces +0.025, marks +0.084, digits +0.013). W139b's means at sections 1,000, 2,000 and 3,000
read 1.1732, 1.1553 and 1.1483, W139t's 1.1026 at 2,000 and 1.1035 at 3,000, so the gap went from 0.0527 to 0.0448. G-Z86 held on
both clauses; G-Z85's second clause missed and its third held (the face's held-unit code 7.450 bits against 7.491). The face against
her spelling, met, new and all: share under 0.132, 0.234 and 0.196 against W139t's 0.123, 0.209 and 0.177; news 0.114, 0.313 and
0.240 a unit against 0.107, 0.246 and 0.194; her spelling of a held unit is dearer, 4.94 bits against 4.76, and paired `Δf = 0.043`
with `Δn = 0.041`. With the row out no fine site reads the level and no stream of the level runs through her places, so her
covector is her own comparison's alone and the level's parts never reach her: W139b's fine field trains as a plain line started from
a state that leaned on the row. The gap is that lean being relearned at her own rate, and nothing of the level. Its fast part is
nearly spent (W139b's drops of 0.0179 and 0.0070 from mean to mean stand in a ratio of 0.39), so with W139t flat the gap would settle
near 0.040 unless a slower mode carries it farther (G-Z89). The rise in the level's news is her weakening, not the level's gain
(`Δf = 0.043`): news is measured against her, so a level read beside a weaker her shows more. Two consequences (`agent-inferred`).
First, an arm that changes the level alone, the bank's (W140k beside W140b), leaves her code equal to its control's bit for bit
(G-Z88), which checks that nothing of the arm reaches her. Second, with the row out a level line is the plain line plus a reader,
so the level's worth is read only through the join, as the joined code against the plain line at equal laps, and the plain line's
own state (W136p2's line, from W135p's end) is the fine field a reading level is grafted onto: her code there needs no relearning,
and the level's face relearns its reader in a lap (−1.25 bits a held unit on W138t).

**A bank charged with the level's state carries the register; reach copies a unit only from its own count, read at its own address
(0.65; the lead's read of W140k, 12:53 UTC).** W140k (W139b's end with the slow store on octaves 2 to 2,048 and its read into the
face, e5sa; 3,000 sections in 5,346 s) beside W140b (W139b continued; 4,849 s), at lap means. The state lines before the level are
equal between them at sections 1,000, 2,000 and 3,000, so her forward code is equal bit for bit and the cut is one (15,335 epochs on
the long rows): G-Z88 held. On the 16 long held rows the face reads 4.592 against 4.628 bits an epoch, held successors 6.779 against
6.832. New units (3,318): share under her 0.324 against 0.313, news 0.385 against 0.369. Near (5,284): 0.271. Far (735): 0.223
against 0.235, news 0.225 against 0.228; far over new 0.69 against 0.75. G-Z87 missed on both clauses: the bank lowered the face by
0.05 bits a held unit, and the gain fell on units new to the passage. The bank is charged with each epoch's restricted state `x¹`,
a projection of her fine states, and read through `B_face` into `x̂`, a shift that every unit's logit reads through the same rows:
a bag of `x¹` over a thousand places is what the passage is (its register), and its read is a prior over the register's vocabulary,
which lowers a new unit's code and cannot raise a far unit above the units of its register (`agent-inferred`). To copy a unit the
store must be charged with that unit and read at that unit: its own leaky count on the passage's clock, the October law
(`hnn.leaky-count`: a slot's count decayed by the transport, so a datum `a` ticks old weighs `ρ^a`), with the unit's address as its
slot. The face's bias already is such a count, the unit's founded count at the slowest fade, so one law serves every octave:
`b_u(t) = log (n_u + Σ_o κ_o c_(u,o)(t))`, `c_(u,o)(t) = Σ_(t' < t) ρ_o^(t − t') 1[u_(t') = u]` on the derived octaves, the weights
`κ_o ≥ 0` located from zero along `∂ℓ/∂κ_o = (1[u = x] − p_u) c_(u,o)/(n_u + Σ κ c)`, so at `κ = 0` the bias is the unigram and never
stands under it (`count_bias_slope`, `count_bias_ge`). A unit never met in the passage keeps its unigram; a unit met long ago gains
where its passage count is large against its slow count, which is a far unit she has faded. It passes the store's test: charged by
the flux that reaches it, leaking by its fade, read through the face's port at the unit's own slot, its slots fixed by the
vocabulary and not by the items seen. G-Z90 (13:04 UTC) scores the arm. Built as `Scale::face_count` (e5sb, ten octaves of 2 to 1,024
epochs, `n_u = 2^(b₀ + b₁)` so the bias's own covector takes the factor `n/(n + A)`), it opens on W140b's face bit for bit, and after
30 development sections `κ` reads −0.0078 at the 2-epoch octave (clipped at zero in the forward), +0.0049 at 4 and 8, and +0.0059
from 16 to 1,024: the count is pushed off where she copies and taken where she has faded, the copy law's order (G-Z91, 13:49 UTC,
scores it at the lap's end). G-Z89 held a lap on: the gap of W140b to W140t is +0.0352 ±0.0023 nats a place against 0.0448, while
the row-in line's own code has risen lap by lap (1.0993, 1.1035, 1.1061) and the row-out line's falls (1.1483, 1.1412).

**A face trained on its own comparison learns its own calendar, equal worth an octave of age; the copy law's order belongs to the
join (0.6; the lead's read of W141c's weights, 15:47 UTC).** W141c trained the count 3,000 sections in 4,809 s against its control's
4,849, so the count costs no time. At the lap's end `κ` by octave 2 to 1,024 epochs reads 0, 0.281, 0.438, 0.500, 0.531, 0.531,
0.500, 0.500, 0.469, 0.469, and at the lap's mean 0.007 to 0.431 in the same shape; it rose all lap (about 0.12, 0.31 and 0.50 at the
saves) with its peak at 32 to 64 epochs at every save. G-Z91's first clause held (the 2-epoch octave at zero) and its second missed
as fixed (0.469 against 0.531; by means 0.479 against 0.456). The octaves are nearly collinear for a unit met inside the last hundred
epochs, `e^(−a/P_o) ≈ 1` for every `P_o ≫ a`, so the deposit moves `κ` along nearly `(1, …, 1)` there and the octave-by-octave
profile is no reading; the identified quantity is the weight a unit met `a` epochs back receives, `K(a) = Σ_o κ_o e^(−a/P_o)`. At
the end it reads 4.04, 3.27, 2.32, 1.35, 0.88 and 0.53 at `a` = 1, 8, 32, 128, 270 and 512, close to `κ̄ log₂(A/a)` with
`κ̄ ≈ 0.47` and `A` = 1,024, the longest octave: each octave of age holds the same weight, a scale-free calendar whose only scale is
the passage's own length (`agent-inferred`; a flat `κ` over octaves is a kernel linear in the log of age, since each octave counts
about `κ` for `a < P_o` and nothing past it). `K` falls with age at every age, so the face weighs a unit met an epoch ago most,
where she copies too: the face's covector is its own comparison and never sees her, so it learns its own best calendar, and the copy
law's order (weight where she has faded) can appear only in the join's exponent, which reads her. That is where her face's spread
enters (21:03 UTC above), and G-Z90's read on the long rows reads the count's news past her. [Withdrawn at 18:28 UTC below: this
`K` is the path of a rate-bound deposit from zero, and the face reads her states through the restriction, so its founded count
stands off where her states carry the past.]

**The count's weight is a ratio of two counts' units, held as that ratio and opened by its own tension (0.7; the lead's read of
G-Z90, 17:54 UTC).** On the 16 long held rows (15,399 epochs, 9,399 held), W141c against W141b: new units (3,341) share under her
0.323 and 0.323, news 0.361 and 0.363; near (5,326) 0.271 and 0.268, 0.201 and 0.200; far (732) 0.238 and 0.239, 0.213 and 0.213;
far over new 0.74 in both; the face 4.5720 against 4.5755 bits an epoch, a held unit 6.730 against 6.736. G-Z90 missed on both
clauses: the count bought 0.004 bits an epoch. The count enters as `log₂(1 + A/n_u)` with `A = Σ_o κ_o c_(u,o)` and
`n_u = 2^(b₀ + b₁)`, and the face's biases stand at a median `b₀ + b₁` of 4.1 bits, so `n_u ≈ 17` against `K(1) = 3.3`: a unit met
an epoch ago gains about 0.26 bits and one met 128 epochs ago about 0.09. A logit chart fixes a bias only up to a shift `s`
(the face's partition absorbs it), so `n_u` is a count in a unit the chart has let drift, while `c` counts meetings; the count term
keeps one meaning under the shift only when its weight is carried in the slow count's unit, `κ e^s` (`count_bias_shift`). The
weight is therefore a ratio of the passage's unit to the slow count's, and its grain is that ratio's: held as `η = log₂ κ`, its
deposit moves it by a part of itself, where steps of 1/32 on `κ` counted from no unit took a lap to raise it by 0.19, about one
step per 190 sections an octave, and would take some eight laps to bring `A/n_u` near one (`agent-inferred`; the precision law's
clause that a grain is a relation between grains, and a lap's rate judged against what the law needs, rule 3). Its opening is
located by the tension that founds a part (`contact.tension-founds-face`): at `κ = 0` the face's covector against the passage count,
`g_o = Σ (1[u = x] − p_u) c_(u,o)/n_u`, over its curvature, `H_(oo') = Σ Cov_p(c_o/n, c_(o')/n)`, gives the founded weights
`κ = H⁺ g` on the held half, read on the other. The copy law's order stays with the join; this repair is the face's. G-Z92 (18:02
UTC) scores the arm.

**Founded on the held code, the count stands off where her states carry the past and outweighs the face's own mass where a unit was
met (0.7; the lead's founding, 18:28 UTC).** Built as `η_o = log₂ κ_o` (e5sc; `η`'s covector `Σ (p − q) κ c/(n + A)`, the `ln 2`
cancelling, and an octave the tension founds nothing at standing at the carrier's floor). On W141b's end (100 cut rows, the even half
founding) the single tension step is ill-posed: the largest eigenvalue of `H` is 1.1·10⁻⁴ a held epoch against `g` of about 3·10⁻³,
rising with the octave, a condition of about 2·10¹², and `H⁺g` runs to `κ ≈ 53` along the leading direction, where `log(n + A)` is no
longer quadratic. The founding law's quadratic step holds only where the founded value lies inside the code's quadratic region; past
it the founding is that step damped and repeated on the held code itself (Levenberg–Marquardt on the even half, stopping where the odd
half stops falling), the founding law's own continuation (`agent-inferred`). Held code in bits a held epoch, even and odd halves:
6.1919 and 6.3177 at `κ = 0`, 6.0600 and 6.1080 at the first step (`κ` 11 to 24 from 32 to 1,024 epochs), 6.0005 and 6.0035 at the
second (46 to 85), 6.0002 and 5.9896 at the fourth (`κ ≈` 40, 104, 123, 128, 129 and 129 from 32 to 1,024): the founding alone takes
0.328 bits a held epoch on the odd half. The octaves of 2 to 16 epochs stay off throughout. At the fourth step `K(a)` is about 650
meetings at `a = 1` and about 600 at 32 epochs, so against `n_u ≈ 17` a unit met once an epoch ago carries `A/n ≈ 38`: where a unit
has been met at all, its passage count outweighs the face's own bias mass by more than an order, and `K` is flat across the ages the
short octaves would have held. The face reads her states through the restriction, so what her states carry of the near past is in
`x̂¹` already, and the count is founded only past it. At the founding's stop (18:33 UTC: the odd half 6.3177 to 5.9884, the even
6.1919 to 5.9997, and no 64-character probe of the 100 cut rows' text found in the 16 long rows') the weights read off at 2 to 16
epochs, 0.10 at 32 and 95.4, 127.5, 137.4, 140.5 and 141.6 from 64 to 1,024: the count stands from about 64 epochs, some 250
places, past the age at which her own worth of the past stood still through four laps (64 places,
`store.reach-by-age-stood-through-four-laps`) and inside her nominal skins. The paragraph above that read the copy
law's order as the join's alone is withdrawn: the order shows in the face's founding, because the face reads what she holds. The
founded state is read on the long rows against W141b's end as the founding's own share, then W142x beside W142b scores G-Z92.

## 12. Owners

- Lean: `HolonicsResearch/HNN/OwnCycleCells.lean`, `leaky_count_fixed`, `leaky_count_rises_below_fixed`,
  `cooled_rate_is_mean` and `cut_at_background_is_news` (checked), and for §11 `two_path_join_normalizes`, `two_path_join_factor`,
  `two_path_confidence_covector`, `two_path_her_share`, `count_bias_slope`, `count_bias_ge` and `count_bias_shift` (checked); §6 composes `cooled_rate_is_mean` and `flat_factor_normalizes`
  and adds no statement; §7 composes `cooled_rate_is_mean` and adds none.
- Atlas: `tower.chain-becomes-a-part-held-beside-its-pieces`, `tower.level-hands-down-its-slow-store` and `hnn.leaky-count` (objects).
- Guesses: G-Z58 to G-Z92.
- The engine: the founding build is the lead's; this record changes no code.
