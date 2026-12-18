# When an earlier choice changes the next return

Four hearings end with the **same question**.

```text
Davo gave the book to Leni near Garo. Davo called
```

Here are the last two exchanges of one hearing, entirely before that question.

```text
Emma gave the book to Noah near Ruby. Emma hailed Ruby.
Hugo gave the book to Liam near Iris. Hugo invited Liam.
```

Change the first destination to Noah or the second to Iris. Nothing
in the question changes. For each combination the following is the
**entire write** of the [reader](../src/holarchy/holarchy.c) with a
local interval. The literal escape `\n` stands for one line break.
The space after `bee` is in the write.

| Hailed | Invited | Write |
|---|---|---|
| Ruby | Iris | `Leni.\nThe crow` |
| Ruby | Liam | `Garo.\nThe bee ` |
| Noah | Iris | `Garo.\nThe owl ` |
| Noah | Liam | `Leni.\nPaul gav` |

The training stream establishes a convention. Three names occur in order
in the first half of an exchange. The second half starts with the name
at one position and ends with the name at the next or the previous
position around that cycle. The two exchanges with **hailed** and
**invited** report the two directions. When they agree, **called**
advances one position. Otherwise it goes back one. Another stream teaches
the opposite rule. A third has no such relation. There is no announcement
of the phase, no supplied name positions, no grammar or word list inside
the reader. The program is given mechanisms for finding repeated spellings,
matching a previous stretch, hypothesizing pairs of occurrences, and
remembering earlier binary outcomes. Those are substantial assumptions.

## The experiment with the answers withheld

[Build and run](../tools/prerequisite_panel.py) the experiment from the
repository root. Each output directory must be new.

```sh
make build/holarchy
for law in agree differ free swap fresh gap before
do
    python3 tools/prerequisite_panel.py build/holarchy "$WORK/$law" "$law"
done
```

The preparation uses 128 blocks. The two directions run through two tours
of all length-three words in their product alphabet, including wraps. Each
of four configurations occurs 32 times. Each block contains the two
exchanges and three **called** exchanges, one from each position. After each
of the five, three other lines from the existing relation school intervene.
The free control uses two tours of the eight triples at order two. Every
pair of binary variables has the same balanced histogram in these designs.
The *bytes* and their higher order statistics can differ.

Stop after the first two exchanges of a new block, before any further
**called** example. The four possible endings have identical byte length.
For the first rule each whole hearing has 140,744 bytes, the opposite
rule 140,741 and the free control 140,740. Start fresh each time. Every
test has 96 prompts, 32 triples of new names from three starting positions.
The names have equal length and are absent from teaching. The panel
supplies `????` in place of **every** target. Only the separate scorer
uses the key. A correct write starts with the required name and ends that
word there. The same 96 prompts are used under every condition. A stronger
score counts a prompt only if it answers all four interventions correctly.

| Reader | Agreement / 384 | All four / 96 | Opposite / 384 | All four / 96 |
|---|---:|---:|---:|---:|
| Observe earlier fields but silence their votes | 84 | 0 | 102 | 0 |
| One earlier field | 166 | 0 | 155 | 0 |
| Up to two, including earlier cycles | 256 | 32 | 256 | 32 |
| Up to two, original stretch selection | 192 | 0 | 163 | 0 |
| Up to two, local interval and nearer stretch | 384 | 96 | 384 | 96 |

The same local reader scored 384 with the last two exchanges in the
opposite order, 384 with six fresh names in those exchanges and 384 with
sixteen intervening animal and city exchanges. With the convention absent
during teaching it scored 192 against the agreement key, zero prompts right
under all four interventions. With neither final exchange supplied the
four inputs are identical and the four keys deliberately incompatible.
It scored 88 and zero. Those last two controls do not ask for a learnable
answer. The best constant direction gets 192 on the balanced scoring key.

A classical table **given** the two input bits, the cycle and its current
origin solves both deterministic cases after all four entries have been
seen. A lookup on just one current bit, with the same fixed past in the
four interventions, can select the right direction on only half. A lookup
on the complete raw prompt encounters no repeated teaching prompt. The
C comparison uses the same bytes and matching mechanisms in all five
rows. The one-field reader can also consult the rest of the machine, so
the elementary half bound is not a performance guarantee for that row.

This is a development experiment on a designed language. The aggregate
384 counts interventions, with many shared events. The templates, clock,
available distinctions and cost rule were developed on this family. The
test does not establish recovery of arbitrary causes or general language
understanding. It does make an unusually specific mistake observable.
The continuous reader can answer the first origin and still let an
accurate memory of an earlier **called** answer mislead it about the
next two.

### Which earlier choices can participate?

An address is a previously observed return between two occurrences in a
stretch, together with direction. See the address construction below.
At the instant of a proposed return, both success and failure at that
address must already have been seen more often than the bit length of
their total. Record the outcome of each such forecast. At the end of the
turn, when at least one of these alternatives returned and at least one
did not, install those bits together. The answers to one question cannot
predict each other. A failed opportunity can still cost evidence. Repeated
questions and the learner's own output install nothing.

[Recent](../src/holarchy/prerequisites.c) is local to a place. At its
t-th such turn keep the latest reading of each address in the last
bitlength(t) turns. A dynamic bit field holds the outcomes. Dates count
whole turns, regardless of how many binary alternatives competed there.
The learned tables can be shared between places. A change of the actual
cut or retirement of spelling addresses clears these fields and tables.
An ordinary reset of passage counts leaves them intact.

When predicting a new report from address j, use only places in the field
more recent than j's own last report. If that date is missing, all
retained dates qualify. With c = t − bitlength(t), the exact test for
a source with date s and a target with date d is

    s > max(c, d).

One stored date can therefore be current for one neighbour and expired
for another. An idle period elsewhere need not consume a turn here.
The [date lemmas](../lean/HolonicsResearch/HNN/Prerequisites.lean)
show that c never decreases and the test on the compacted dates is
equivalent to the one with both historical dates. This is a sufficient
horizon **by definition of the test**. Whether a longer dependency is
needed is empirical. The `prior=continuous` control ignores d while
keeping the same finite horizon c.

The first trial let the number of individual candidates set the horizon.
A group could be split at eviction, so the order of enumeration could
decide who stayed. Leaving out the whole partly retained group dropped
384 to 312 in the first language. Counting whole turns, but also advancing
the clock on any isolated hit, scored 214. Only a decision between
alternatives advances the clock in the final version. A separate source
of error was matching an old occurrence that shared an action word as
well as a name. The `nearest` control takes the latest eligible stretch
with a match. The ordinary reader maximises the number of shared units
first. These are different assumptions. Both were tested.

For every eligible target, try each single bit and pair in its interval.
Each candidate keeps the same receipts under two readings. One Bernoulli
table takes them all. The second has one cell per earlier configuration.
For a cell with n earlier receipts, of which k match the realised exit,
charge log₂(n+2) − log₂(k+1) using the same finite log table on both
sides. These prices are determined by the final cell totals for fixed
receipts. Pay one bit to name the arity, then 2 bitlength(i+1) for each
source address i.
Use the greatest positive saving. Equal savings prefer the smaller
address tuple. A cell needs more visits than the width of its count.
A positive nomination needs the excess of its hits over its misses to
exceed that width. The winning cell can also suppress an earlier
nomination. As elsewhere, the price and vote for the current outcome
are computed before updating the tables.

The search in a field of m active addresses examines at most m(m+1)/2
subsets per target, plus ordered tree lookups. Retained tables grow
with the distinct target and source combinations seen. The temporary
history is limited in turns. The number of simultaneous alternatives
and the number of learned tables have no fixed ceiling. Independent
[controls](../tools/test_transport.py) reconstruct all prices from
past event rows, check simultaneous inputs under reversal and exercise
a single turn wider than one carrier word.

To study this law directly, `build/transport prerequisites [single|continuous]`
reads one turn per row, a count followed by address and label pairs.
Addresses start at zero. Labels 1 and 2 mean absent and present. A whole
row of labels 0 is a query. The output per address is the proposed rate in
65,536 parts, whether it can nominate, price saving in 1/65,536 bits, then
the one or two source addresses incremented by one. A missing source
or an unearned price is printed as zero.

### The joint term and its budget

Let x range over all configurations of a finite set of binary cues.
Write χ(x) for the product of their signs and f(x) for any rational
response, including a table of observed frequencies. The top Walsh
contrast is

    D = ∑ₓ χ(x) f(x).

[Prerequisites.lean](../lean/HolonicsResearch/HNN/Prerequisites.lean)
proves that D vanishes **exactly** for the sums of terms that each omit
at least one cue. Every term may use an arbitrary function of its own
inputs. One direction follows by pairing configurations that differ
only in the omitted cue. The converse expands a product over the cues
to recover every cell from the contrasts on subfamilies. The only
contrast missing from all the proper subfamilies is D.

Give each configuration a **positive** rational budget w(x). Put
H = ∑ₓ 1/w(x). The functional D does not depend on that budget. The
physical direction representing it at the receiver is χ(x)/w(x).
Of all sums g on proper subfamilies, the unique closest one to f is

    g* = f − (D/H) χ/w.
    ∑ₓ w(x) (f(x)−g(x))² = D²/H + ∑ₓ w(x) (g*(x)−g(x))².

For the four binary cells of agreement the zero-one response has
D = 2. Equal unit budgets leave a total squared error of one, a mean
error of one quarter. Give one cell less support and more of the
necessary change moves to it. Leave out a configuration entirely and
one can change just that missing value to kill D. All observed values
then fit a lower-order explanation, no matter how often they repeat.
That last claim allows unrestricted rational responses at the missing
cell. The statement does not require those responses to be probabilities.

The calculation concerns arbitrary finite orders, even though the
implementation above only searches singles and pairs. It concerns a
sum at the **observed response**. A nonlinear readout of an additive
latent state need not be such a sum. The squared loss identity and the
implemented code comparison ask different quantitative questions.

## How an exchange obtains an address

A completed stretch supplies live candidate occurrences and the repeated
occurrence that links it to this one. At each earlier pair take the
two inside neighbours, the two bracket indicators, the current cue
and the width of the time since the repetition. Separately record
which endpoint returned first. The identity of the particular names
does not appear in this key. The fallback contact, review of its price
and the spelling of the selected occurrence are described in
[Crossings](CROSSINGS.md).

* `anchor=pooled` reads the combined evidence of the two orders.
* `anchor=directed` reads evidence for this order alone.
* `anchor=reciprocal` starts with pooling. Each order can buy its own
  reading by the [likelihood comparison](../src/holarchy/exposure.c)
  on its realised outcomes. It can give that reading back.
* `anchor=shared-time` keeps those distinct accounts, but charges a
  possible start against the age of the **pair**. Only an observation
  on the corresponding side moves its evidence. With t total
  observations and j on this side, the change fee rises from twice
  the binary width of j to twice that of t.

`interval` replaces both the neighbours and the time since repetition
by the original spacing of the two occurrences, counted in closed units.
This address is unchanged by inserting words after the repeated name.
`interval=left` and `interval=right` offer the spacing first, then the
inner neighbour of the named side, then both neighbours. Each more
specific estimate competes against the inherited reading on the same
outcomes. Evidence that the more specific reading predicts **absence**
can pay to withdraw a vote. If two live candidates would have the same
address, neither uses or teaches that level. A finer address that
distinguishes them can still be tried.

These hypotheses start at a first observed success. They omit misses
before that success. A candidate needs an excess of hits over misses
greater than the bit length of its visits. If several have the same
largest rate the exchange abstains. The ordinary contact can retain
the vote if it already has a stronger forecast. These conventions are
biases. In particular, extending a relationship to the unobserved
direction is an assumption shared by the pooled and reciprocal readers.

### When direction matters

```sh
python3 tools/crossing_panel.py replay build/holarchy "$WORK/cycles"
```

The streams here have one fixed law apiece. A pair of participants can
be addressed in either order after **hailed**, which teaching used in
only one order. The **called** exchanges in the same stream follow a
three-participant cycle. Reverse that cycle in a second training stream.
All prompts are the same. Only the 96 cycle targets change. The training
streams have 449,130 and 449,461 bytes. Each row below is a fresh process.

| Reader | Seen order / 32 | Other order / 32 | Cycle / 96 | Total / 160 |
|---|---:|---:|---:|---:|
| Directed, forward | 32 | 2 | 96 | 130 |
| Pooled, forward | 32 | 32 | 34 | 98 |
| Reciprocal, forward | 32 | 32 | 96 | 160 |
| Directed, reversed | 32 | 0 | 96 | 128 |
| Pooled, reversed | 32 | 32 | 33 | 97 |
| Reciprocal, reversed | 32 | 32 | 96 | 160 |

A different, more homogeneous stream caused the learned cut to treat
some vowels as separators. This test uses the varied relation school.
For one unknown direction the pooled prior happens to be correct. The
directed control knows the cycle. The result for the reciprocal reader
is that the two readings can coexist at different addresses. It has no
grounds to infer a completely novel asymmetry without contrary evidence.

### What binds a name to a place?

[Three pairs of interventions](../tools/crossing_panel.py) change the
questioned recipient, exchange two recipients under the same question,
or ask in the opposite direction. Count one pair right only if **both**
answers match and end the requested word. In the fourth mixed hearing
every arm including the original answered the first two kinds, 64 of
64 pairs each. The third is a stronger control. Here are two actual
writes under the reciprocal prior.

```text
Davo sent the key to Leni. Leni hugged      → Davo.\n\nThe pro
Davo sent the key to Leni. Davo hugged      → Leni and Bartl
```

In the original mixed control only three pairs of this last kind were
right. Under `anchor=review` and the directed reader two were right.
Pooling alone sufficed for all 64. This gain cannot be attributed to
learning exceptions.

Four further groups use new spellings with unequal lengths and shared
prefixes. One also adds an opening and another exchange. One changes the
verb in the first fact. One delays the final cue. In all 1,024 constructed
checks including the earlier 384 in Crossings, no complete prompt and
reference occurred in the mixed world. The longest matching run was
25 bytes. Recombination of familiar parts is central to these tests.

| Fourth hearing | Either / 64 | Spellings / 32 | Combined / 32 | Wording / 32 | Delay / 32 |
|---|---:|---:|---:|---:|---:|
| Mixed control | 3 | 1 | 0 | 1 | 0 |
| Review | 2 | 1 | 0 | 1 | 0 |
| Pooled | 64 | 32 | 32 | 4 | 0 |
| Reciprocal | 64 | 32 | 32 | 4 | 0 |
| Reciprocal, spacing | 33 | 17 | 16 | 17 | 16 |
| Spacing then right | 33 | 16 | 16 | 18 | 16 |
| Spacing then left | 48 | 24 | 24 | 18 | 24 |
| Shared time, spacing | 48 | 25 | 24 | 25 | 24 |

The fourth world has a concrete case of one sparsely sampled direction
determining a decision. In `either:9`, the **thanked** spacing had 1,898
successes and 16 misses. The reversed side had two misses and no hits.
It had already split. The most specific reading in the right-first trial
had 403 successes and no misses, but had not earned its own price.
Charging for the possible start on the pair's clock left the shared
forecast active. All 16 remaining paired failures in the last row used
**called**. In `delay:1` that spacing had 1,843 successes and 177 misses,
with 101 misses and no hits in the reversed direction. The opposite
placement of **called** has real negative evidence in this world.

Changing `meter` to `meter=cycle` in the shared-time hearing left all
five pair scores unchanged. Over the 136 free writes it removed all 503
raster bytes, at the cost of one fewer closure in 240 open code rows
(149 to 148, neither broke one). These include the 96 extra free writes.
The older 40 alone missed the problem.

## Boundaries and renewal

A teaching stream of nothing but the original relation school exposed
two other difficulties.

1. A common boundary was a stop followed by a line break. The cut
   consistently recognised the stop, but a leading line break could
   enter the next name. With `extend-cut` the counts ask when an
   extra mark usually follows a rest. Its excess over other arrivals
   must exceed the width of its count. More distinct followers than
   the width of the alphabet seen must occur there and all must also
   begin after the common separator. Two successive readings have
   to agree. The mark is then separate **at a run start**. It remains
   ordinary inside a spelling.
2. A path that quoted a share from its prior successes at one place
   could lose that price a second time to a generic tube. For instance
   an offer of about 95 percent of the wave received about 41 percent.
   The `priced` option uses the quoted share of the remaining wave
   directly in [Simplex](../src/simplex/simplex.c). Keep the returning
   flow for the accounts it passed through. Skip generic tube credit
   for a loan already priced by its own receiver. This is a host
   mechanism for one place. The registers stay silent in a many-place
   moment. The spelling cut can still change during that moment.

Run the school with no private fixture.

```sh
python3 tools/crossing_panel.py school "$WORK/school"
(cd "$WORK/school"
"$HOLARCHY" panel relations 430050 2 panel.tsv places=1 cores=1 forks=2 \
    bound earned=field anchor=reciprocal prices extend-cut priced > full.tsv 2> full.err
python3 "$TOOLS/crossing_panel.py" pairs full.tsv)
```

Here HOLARCHY and TOOLS are the absolute paths of the program and the
tools directory. In each row vary only the stated option or input.

| Hearing | Cue / 64 | Rewire / 64 | Either / 64 |
|---|---:|---:|---:|
| Neither extra option | 0 | 0 | 0 |
| Price only | 0 | 0 | 0 |
| Cut only | 4 | 3 | 3 |
| Both | 64 | 64 | 64 |
| Both, directed | 64 | 64 | 17 |
| Both, pooled | 64 | 64 | 64 |
| Both, spaces in place of line breaks | 64 | 64 | 64 |
| Both, tilde in place of line breaks | 64 | 64 | 64 |
| Both, tilde also inside one word | 64 | 64 | 64 |

The last trial changes a single `gave` to `g~ve` at the interior byte
140,163, counting from zero. The learned mark in those two trials was
126. The original had 10. Treating the additional mark as a global
separator had failed the interior trial. A different replacement or a
stream without diverse followers need not yield the same cut.

### What survives when an epoch turns?

The existing binder can clear the current unit counts, the ordinary
edges, and the passage at a doubling of what it has heard. The spelling
tree and the newer return tables still exist. A lookup based only on
the current interval can then lose even the **identity** of the cue.
A word like `the` can also come back as a competitor because its role
as a connector was learned from counts that have just been cleared.

`remember=addresses` uses a bit for recognition of a spelling that was
part of a supported return confirmed by the world in the last interval.
The `prior` experiment also admits confirmed alternatives varying in both
directions. `remember` keeps a separate field for connector status,
qualified from this interval's own counts by the same square threshold
as the binder. Being remembered cannot renew a connector. Neither field
protects a recycled spelling number. A real change of cut or a storage
retirement invalidates them. `remember=counts` keeps the unit counts
themselves as a control. The ordinary edges still clear.

```sh
for law in interval addresses roles counts
do
    python3 tools/crossing_panel.py checkpoints build/holarchy "$WORK/prefix" "$law"
done
```

Each checkpoint hears the indicated prefix in a fresh process. The
runs all use the spacing key, the contextual cut and the direct price.
The score is the total of the three columns above. Each was 192 just
**before** each of the three resets. Here is the first reading **at**
the reset. One more byte left these scores unchanged.

| Retained | 65,536 | 131,072 | 262,144 |
|---|---:|---:|---:|
| No extra field | 0 | 128 | 128 |
| Address | 192 | 176 | 160 |
| Address and connector | 192 | 192 | 192 |
| Unit counts | 192 | 192 | 192 |

For the two roles, the active unit and ordinary edge counts fell from
114 and 27 to zero at the first reset. All 384 vectors of reference
flows remained **identical**. At the next two resets only 219 and 256
vectors remained identical. The three groups cost 8, 8 and 9 millibits
per reference byte immediately before the second reset and 10 each after.
They cost 3, 3 and 4 before the third and 5 each after. The full count
control was cheaper at those later boundaries. Correctly preserving
the first word and preserving its exact probabilities are different
requirements. The current count arrays still provide working storage.
These comparisons do not measure a decrease in peak memory.

The same option on the fourth mixed hearing with the spacing key went
from 1,951 to 1,948 millibits on the 89 screened references, while the
second name probe fell from 8 to 6 of 12 and the third binding probe
from 11 to 10 of 16. Adding both the direct price and contextual cut
raised the longer completions from 24 to 31 of 65 and reduced open
closures from 148 to 126. The options remain separate experiments.

## A path with several possible beginnings

`links` replaces the fixed second-word proposal by a learned path from
a shared occurrence. `links=share` sums the confirmed path counts into
one offer, divides its price among their first symbols by carried
remainders, then conditions the most supported surviving continuation
on the actual opening. Only the selected family votes. Neither reading
reaches the earlier second-word rule on the longer completions.
The following scores use the fourth hearing, with the first 2,198
questions of the extended panel. Of the 65 longer questions, 57 are
distinct. The secondary count checks the second word even when the
first was wrong.

| Reader | Whole / 65 | Second / 65 | Whole / 57 | Second / 57 |
|---|---:|---:|---:|---:|
| Older mixed control | 30 | 35 | 24 | 29 |
| Reciprocal contacts and ordinary second word | 24 | 30 | 19 | 24 |
| Links | 15 | 23 | 13 | 20 |
| Shared openings | 15 | 34 | 13 | 28 |

## Replaying the mixed controls

Use the original fixtures and the [mixed protocol](CROSSINGS.md).
These questions extend that protocol's 1,814 rows, preserving the
original order. As with the other measurements, preserve the complete
writes and their logs under separate names.

```sh
cat "$WORK/test" > "$WORK/paired"
python3 tools/crossing_panel.py contrasts >> "$WORK/paired"
cp "$WORK/paired" "$WORK/transfer"
python3 tools/crossing_panel.py transfer >> "$WORK/transfer"
python3 tools/crossing_panel.py overlap "$WORLD"
build/holarchy panel "$WORLD" 87114958 2 "$WORK/transfer" \
    sight card places=16384 bound forks=24 kinds=8 first=0 \
    gauge=prose,world,fresh prices earned=field anchor=reciprocal meter eligible \
    > "$OUT.tsv" 2> "$OUT.err"
python3 tools/logic_panel.py read "$OUT.tsv"
python3 tools/crossing_panel.py pairs "$OUT.tsv"
python3 tools/crossing_panel.py transfer "$OUT.tsv"
python3 tools/crossing_panel.py longer "$OUT.tsv"
python3 tools/crossing_panel.py scores "$WORK/audit" "$OUT.err"
```

For the mixed control omit the last four model options. For review,
pooled or directed, change the anchor. For spacing add `interval`.
For the path tests use the paired panel and replace the anchor by
`links` or `links=share`. These text interventions hear the entire
mixed training stream. Sensory questions are measured separately
across **all six** hearings.

### The existing unit learner

The word sums had been omitted from the options of every mixed arm
above. Their examples are present in the data. There are 712 lines
in a block, 89 distinct pairs, with the six questions withheld. Adding
the existing `units` option to reciprocal contacts on the fourth hearing
changed zero of six to six of six. It kept 800 of 800 digit problems,
7 of 8 basic bindings and 24 of 65 longer completions. The older free
writes changed too, with 671 raster octets over the 136 writes and one
fewer closure in open code. The word-sum gain is attributable to the
existing upper Steps learner and this arrangement of its teaching.

```text
one plus two equals       → three\n\nit only
two plus four equals      → six\n\nPubMed
three plus six equals     → nine\n\nThis is
four plus three equals    → seven\n\nAnyone k
five plus five equals     → ten\n\nFor exa
six plus two equals       → eight\n\nThe auth
```

The [unit batch](../src/ring/ring.c) reuses the independent work of
Steps at many places. A new symbol can change the column layout and
the price of a reading. Stop the batch there, apply the ordered updates
and widen when the new kind is actually reached. The top medium can be
running on the card while this sole independent reader works on the
cores. The [reference check](../programs/rings.c) compares scalar and
batched forecasts and equations even as a new vocabulary appears in
one place. Repeating this fourth hearing with the batch enabled left
all 2,454 TSV records, reference flow vectors and reported Steps
statistics byte-identical. Wall times were 285 and 261 seconds on the
development machine. These are two measured runs, not a speed guarantee.
