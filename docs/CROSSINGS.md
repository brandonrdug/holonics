# What a boundary can afford to remember

A figure can be the best description of a sound and have no evidence at all about its name.
A first letter can be an excellent cue for a familiar word and a poor reason to complete it.
In both cases it helps to separate three questions.

* What has arrived at this boundary?
* How much of the outgoing wave is this observation entitled to move?
* Which finer distinctions inside that share would predict a subsequent crossing better?

These are experiments on the branch. They extend the [ordered contact](TRANSPORT.md) and
[learned preservation](PRESERVATION.md). A separate [change of instrument](RELATIONS.md) learns which readings remain possible across different spatial charts and unknown delays. The clocks count opportunities at a particular
boundary. Time spent in another part of the machine need not advance them.
[Returns](RETURNS.md) asks how two earlier decisions can govern one later choice,
and which address and role information can survive a reset.

## One word, several clocks

A receiver can quote two positive rates before it knows the result of an observation.
One is its current reading, the other a possible change. For example, at a word's first letter
the alternate might distinguish a returning name from a prefix that happened to match.
At an interior edge it might be a rate learned just since the last loss.

[Exposure](../src/holarchy/exposure.c) keeps a tree of the supplied fields. A reception can
add one node. A node with h hits at n crossings offers (h+1)/(n+2) on a grid of U = 65,536
parts with both exits open. Every visited node compares its rate with what earlier nodes
actually offered, including when its parent has yet to earn a separate reading. The rate
used on the incoming observation is chosen **before** updating any counts. Queries use the
same path and advance no clock.

The current reading and its challenger gave the outcome that actually came p and q parts.
The challenger starts an interval with one unit of evidence. Each step multiplies it by q/p.
The register represents a lower estimate V = m 2ᵉ / U, with U ≤ m < 2U. It releases

    x = floor(m U q / p)
    s = floor(log₂ x) − log₂ U
    m′ = floor(x / 2ˢ)
    e′ = e + s − log₂ U.

When the new value would be below one, this attempt ends. The next opportunity starts a
new attempt. At e′ ≥ 2 bitlength(t), where t is this receiver's opportunity count, the
challenger takes over. The same law can give an expensive distinction back or replace
its stale historical counts with those of a recent interval. This is an online likelihood
ratio test with restart and a universal code for the start time. Field order, the proposed
observables, the initial half share and the change of model being tested are supplied.

Why charge for the start? An oracle could always pick a convenient interval after the
fact. On the j-th possible start a budget of 1/[j(j+1)] suffices since j(j+1) ≤ 2^(2 bitlength(t))
for j ≤ t. Those budgets telescope. The two possible returns together satisfy

    p V′(yes) + (U−p) V′(no) ≤ U V.

[Exposure.lean](../lean/HolonicsResearch/HNN/Exposure.lean) proves the rounding inequality,
the weighted bound on a history tree and the start budget. Freeze an account on a first
hit to count the hit once. These are bounds for one comparison against the incumbent's
own predictive law. Many different receivers do not automatically share one global error
guarantee. Nor does a low local price certify a useful decision at another boundary.

### A finite word experiment

Run `python3 tools/phase_panel.py build/transport`. The first two voices A and B sound,
then Y. Each phase covers every length-four binary word in each voice and every length-four
pair word equally often, counting wraps. The script verifies those counts. In the first
phase Y reports agreement between A and B. In the last it reports disagreement on the
reversed path. The bijection (a,b) ↔ (a,[a=b]) on whole words explains why even a pair
histogram can miss the condition that determines the next voice.

In the middle phase all length-four words on **triples** occur exactly once per cycle.
The graph walk can take outgoing edges in a fixed order or rotate their order by the
incoming digit. Its cyclic histograms are identical either way. One receiver sees the
whole passage in sequence, with no phase markers. On every step we query unlabelled,
then give the outcome and require the same pre-update forecast. Below are the second
4,096 opportunities out of 8,192 in each phase. The fixed twin is a Laplace table on
the same two fields, updated on every result without a restart. Equal rates cost one bit.

| Middle ordering | Phase | A alone, bits | A then B, bits | Fixed twin, bits | Both fields used | Correct |
|---|---|---:|---:|---:|---:|---:|
| Fixed | Agreement | 1.000129 | 0.000984 | 0.000983 | 4,096 | 4,096 |
| Fixed | All triples | 1.000057 | 0.897242 | 1.295044 | 771 | 2,454 |
| Fixed | Disagreement | 1.000040 | 0.177258 | 1.145354 | 4,096 | 4,096 |
| Rotated | Agreement | 1.000129 | 0.000984 | 0.000983 | 4,096 | 4,096 |
| Rotated | All triples | 1.000056 | 1.000056 | 1.295044 | 0 | 1,696 |
| Rotated | Disagreement | 1.000040 | 0.245563 | 1.145354 | 4,096 | 4,096 |

An exact tie is read as zero. A rate very near a half can give poor discrete choices
and cost almost exactly one bit. The middle walk with fixed edge order has local runs
the receiver exploits. The experiment also prints B alone and the opposite field order.
The two joint orders differ in the middle. This is finite block balance. No result here
depends on the normality of digits of a particular transcendental number.

### Normality in the observed alphabet

[NormalPhases.lean](../lean/HolonicsResearch/HNN/NormalPhases.lean) uses
every overlapping block in the stated alphabet. The definition by averages
of arbitrary tests on finite words is proved equivalent to the usual
limiting frequency of each word. Let A and B be two digit streams, normal
**as a pair** in the product alphabet. Let the letters form a finite additive
group of size q, for example addition modulo q. Put Y = A+B pointwise.

1. Each of A, B and Y is normal. Every pair is normal. The two recodings
   of the product alphabet are bijections. The triple omits whole words
   already at length one when q > 1.
2. Give a fixed rule the current A and the last k pairs of A and Y,
   including the actual previous answers. Its limiting fraction correct
   on Y is exactly 1/q. The same holds for B. In a uniform length k+1
   block every possible past and current cue has q equally represented
   responses. Only one can be the rule's choice.
3. Together the two current cues determine Y. Even if the time-independent
   response table were unknown, a finite prefix suffices to identify it
   among all tables on those two cues. Every input pair must occur. This
   result gives no useful upper bound on when the last required pair arrives.

The second claim concerns a single rule and any **fixed** k. It does not
cover a clock with unbounded state or a rule that sees both current cues.
The result is conditional on joint normality in the chosen alphabet.
It proves no normality result for a particular constant, and makes no
assumption that a change of radix preserves the same digit observations.

### A portable price and a price in time

[Partition](../src/holarchy/exposure.c) gives every possible return one
part of the pulse, then divides the remaining U−q by the q counts with one
pseudocount each. Here 2 ≤ q ≤ U. The order of the ports determines
who receives a rounding remainder. One challenge prices the **whole**
allocation on the realised outcome. [Partition.lean](../lean/HolonicsResearch/HNN/Partition.lean)
extends the stake bound to any finite branching history.

The portable reading keeps the complete supplied fields. A node with n
visits and counts cᵢ costs

    Σ_{j=0}^{n−1} L(q+j) − Σᵢ Σ_{j=1}^{cᵢ} L(j).

L is the same finite-place log table as in the medium. On a new observation
pay just the two changed terms. Give a nonterminal node one bit for the
choice between that direct table and the total price of its children. Compare
them from the leaf back to the root, taking the direct reading on a tie.
An interaction that pays can keep the path through a marginal field with
no gain alone. A previously unseen address falls back to its parent.

Lean proves that at every **fixed** address a permutation of the receipts
leaves this price unchanged for any common log table. The tests compare
both the final quotes and the price to an independent batch calculation
using the same addressed outcomes. Reordering the actual world may change
which addresses a higher-level learner discovers. The bound is about the
evidence available at a boundary.

Run `python3 tools/phase_panel.py build/transport radices`. Each teaching
period visits every length-two word on the first two voices, and hence
on each of the other pairs, once. Repeat whole periods for at least 8,192
events. Test on a different tour of those same words, without updating,
giving a one-cue reader the previous pair as well. The joint reader sees
both current letters. The alphabet is given. Every rule has seen the
complete table. This tests order and calibration on a known support.

| Radix | Held | Either cue with past | Both current cues | Same joint choices against Y+1 |
|---:|---:|---:|---:|---:|
| 2 | 16 | 8 | 16 | 0 |
| 3 | 81 | 27 | 81 | 0 |
| 5 | 625 | 125 | 625 | 0 |
| 10 | 10,000 | 1,000 | 10,000 | 0 |

In base ten all the following readers had the same numbers correct.
Their costs in bits per held return were quite different.

| Reading | A with past | B with past | Both now |
|---|---:|---:|---:|
| One binary account per return, normalised | 5.952 | 6.024 | 1.038 |
| One renewable partition | 4.855 | 4.989 | 0.12347 |
| Portable partition | 3.322 | 3.322 | 0.12336 |
| Full Laplace table | 3.322 | 3.322 | 0.12315 |

On the earlier **unmarked reversal**, however, the portable partition
answered only 382 of the last 4,096 correctly. The renewable one answered
4,096. `transport partition coupled` begins with the portable reading and
lets the recent one earn the right to replace it, and vice versa. It too
answered 4,096 on the reversal. But carrying its decision over to the
different tour kept the overconfidence of the recent one-cue readings.
Marking an origin change with SIZE_MAX withdraws the permission to use
that chronology, keeping both tables. The next unlabelled tests then give
the portable results. The origin change is supplied in this last control.

## Spending one budget

In [number](../src/number/number.c), an incoming budget B, positive weight total D, current
phase r < D and next weight x give a quotient q and a new phase r′ by

    r + B x = D q + r′,       0 ≤ r′ < D.

An entire partition spends B exactly and finishes at r. Merging adjacent epochs leaves the
amount paid over their union invariant. The prefix discrepancy stays below one unit no
matter how many cuts intervene. Reverse all the ports and start at D−1−r to recover each
allocation in reverse order. The reflected **cell** matters on a tie. Refining by a factor b
changes q to bq + floor(b r′/D). The residual is precisely what the next scale can see.
[Apportion.lean](../lean/HolonicsResearch/HNN/Apportion.lean) derives these statements from
the library's [phase and winding](../lean/Holonics/Geometry/PhaseCarry.lean).

The [arithmetic tensor geometry manuscript](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/README.md)
asks a different quantitative question about reproducing shared indices subject to simultaneous
Euclidean and divisibility constraints. Its useful prompt here is to ask which boundary reads
a small error, and which reads low places exactly. Its wire bound is not being applied to the learner.

## A memory on comparisons

[Comparisons](../src/transport/comparison.c) holds one covector for each unordered pair of
observed names. The chart is the raw turn and all levels of ordered area. Raw and area as a
family receive comparable squared norm. A positive response at one endpoint is the negative
response at the other. When a name arrives, only incident comparisons can change. In units of
the response scale the magnitude of an update is the positive part of (1−margin)/2 capped
at one, rounded up on the response grid. This borrows the damping idea from the multi-membrane
prototype. The twin is a one-versus-one linear margin learner on the same chart.

The deposited product stays in the carrier. The next dot reads only its high places.
Opposite deposits can thus cancel below the readout, and a series of smaller deposits can
become audible. This preserves the product at that boundary. Earlier projection, the dot's
release and the decision to cap a step are lossy. A bound on the product of the number of
updates and U² is checked before each return. The card splits each edge across lanes, combines
the two directed partial sums, and releases once. An independent signed-coordinate
[reference](../reference/transport.py) checks a trajectory and its low places.
[The C checks](../programs/transport.c) compare every coefficient on detaching the card.

For n ports let eᵢⱼ be the oriented response, sᵢ = Σⱼ eᵢⱼ and cᵢⱼ the sum over k of
eᵢⱼ + eⱼₖ + eₖᵢ. On this complete graph,

    n eᵢⱼ = sᵢ − sⱼ + cᵢⱼ
    Σⱼ cᵢⱼ = 0
    n² ‖e‖² = ‖d s‖² + ‖c‖².

[Comparison.lean](../lean/HolonicsResearch/HNN/Comparison.lean) proves the decomposition,
orthogonality to every gradient, and locality of arbitrary sequences of incident deposits.
The decision actually counts pairwise victories, preferring fewer defeats and then greater
s in a tie. Keeping just s can lose information about those victories. A new rival can
change the winner while every old edge remains identical. Reuse of the same names on
another task also touches their incident edges. There is no unconditional guarantee against
forgetting. Storage is quadratic in names and linear in chart width, independent of the
number of prior turns in a fixed chart. A new period starts a new chart.

## Review of the two incoming prototypes

The overnight tree at `af592de59` is the control. Its two frames, pools at naming time,
fine band and parallel panel all stay. The separation between learning the figures and
naming over the pools is deliberate. Letting the pools determine which figures to found
changed which styles survived, even when the pools were later disabled at naming.
The two frames offer a similarly useful choice between retaining the position and
retaining a translated shape.

From `f03cbedb2` the branch takes the missing `forks=` parser, the guard against reading
an unwritten coarse pool, controls for the second unit and the unlabelled pass, and
the ideas of an upper age signal, a sparse read, damping, and a second reader at the
turn. The lifetime of a comparison here is tied to its endpoints. There is no bank
of rollback copies. A small displacement under a single schedule would be weak evidence
for invariance to all orders.

Three details changed how I read the results.

1. **Which wave is priced.** The standalone unit benchmark on `f03cbedb2` computes a
   dense flow and then uses that same buffer as scratch for a sparse question. On the
   524,288-byte slices, its last half printed 27,655 millibits per web unit and 8,622
   per code unit. Recomputing the dense wave just before `age_law_apply_flow` gave
   18,091 and 5,376 against 18,242 and 5,580. The effect survived that correction.
   The reported scales at the shortest lag on that replay were 1,000 and 1,271 per
   thousand. Immediate repetition is not necessarily suppressed.
   [The sparse read](../src/simplex/simplex.c) here shares the deal with the dense
   implementation, keeps separate scratch and uses the ground's prefix sums where
   possible. It also serves the upper certainty and the backward question from a wall.
2. **What is taught.** In [the panel](../programs/holarchy.c) `asked` isolates a prompt.
   `taught` lets the pixels of successive prompts change the state. Neither supplies
   the held name before the answer, nor does the latter correct the predicted name
   afterwards. The existing `unnamed` switch already sends such a turn to the best
   figure or the ground. The preceding separator could still change the prior and
   enter a name pool. `unpaired` removes those two paths. A separate issue occurs
   when an excellent new figure has never had anything follow it. Its weight could
   determine the common radix shift and round all the experienced figures down to
   zero before the silent one was removed. `eligible` takes the scale over the
   figures with at least one observed exit. The internal regression test separates
   a missing observation from an observed continuation inside the band.
3. **What is held out.** A 602-byte continuation of the original 36 occurs in full in
   the training stream. The 36 are retained for comparability. A further 96 start
   in a separate two MiB slice of web text beginning at 64 MiB. An exact substring
   audit leaves 89 with no 64-byte run in the training stream, 53,602 reference
   bytes. The screen is independent of answers. These are development panels. Costs
   use the program's existing 33-bit charge at zero, so reported costs include a
   convention for impossible observations. The gauge now hears the actual output
   octets, and counts zero flows and the **entire** declared band over full writes.
   The older escaped and clipped text gauge is useful for comparison at matched
   lengths. Its pixel count could miss both higher levels and late entries.

### The causal test of ordering

On the same mixed input with 16,384 places, the original binder and `walls`, the last
8,192 bytes heard at one place and no second sensory reader, I changed only where
`unitage` was registered. Both readings saw 2,065 participating upper trials. The
table reports millibits per reference letter over all original continuations.
These controls ask the full text panel after hearing the mixed input.

| Registration | Reference cost | Zero of 21,698 | Bind of 8 | Fresh names of 16 | Code closed of 240 | Broke |
|---|---:|---:|---:|---:|---:|---:|
| Before the other tilts | 4,482 | 1,765 | 7 | 9 | 189 | 1 |
| After the registers | 2,940 | 488 | 0 | 1 | 169 | 0 |

The time spent in the earlier implementation of the first control exhausted the
watchdog after generation. The sparse rerun finished in 241 seconds with all 1,365
writes byte-identical. As a second control, disabling just the second-unit rule
without the tail or age signal changed cost from 4,311 to 4,307, leaving 7 binding
answers intact. The large order effect survives isolation. Replacing a single
component of a bundled change says little about the independent contribution of
the remainder.

### Why the price changed

A large tilt for a single symbol can make the initial tube hold equal one after
rounding. When the true symbol has zero flow, the credit loop has no returning arc
to divide by. In a two-port test eight wrong nominations in a row kept the whole
wave and earned no debit. Putting the nomination in a share of its own leaves the
remaining budget available to other paths. The regression exercises eight successive
misses, checking that the alternate port stays open and that the claim shrinks.

`earned` asks what the register would offer before each training letter, including
at the many places where it does not tell the letter wave. The rate is conditioned
on support for the earlier edge, depth already matched and whether it was a connecting
unit. On the control world it made 7,526,819 nominations and hit 3,993,804. That is
ample evidence against giving every repeated prefix exclusive authority. It is
important to distinguish a proposed **share** from a **tilt** relative to an existing
distribution. The age signal is the latter, and `unitage=ratio` applies its already
earned strength directly at the receiving level.

The first `earned` run retained 7 binding rows and reduced the reference cost to
1,965, with 3 zero flows. It also raised the number of pixels in the 40 free writes
from 3,496 to 8,876. The clock of entry asks a separate question. A band had begun
after the same preceding separator and then a cue on all 62,500 training turns.
On 59,564 the time spent outside was two or three symbols. In `timed` the preceding
symbol and the age of the band compete with the bare cue on observed starts **and
non-starts**. In `relative` negative evidence also lowers the odds of entering.
This left zero raster octets in all 136 free writes in the `earned relative`
run, with 1,964 millibits on the 36, and about 1,958 on the screened 89. Two short
code rows still crossed the boundary. Free prose still switched registers,
wandered and repeated. For example the repeated-pair count on the 36 was 152
per thousand against the source's 81.

## Which past does an interval belong to?

Suppose two senses use **the same names** and never announce a change of sense. Even
perfect locality on comparison edges cannot protect a name from its own next use.
A split decided today also arrives too late for some of yesterday's updates. The
[cohort experiment](../src/transport/cohort.c) makes that delay explicit.

A turn arrives. Its direction in the raw chart selects the most aligned population.
That population answers, then learns from the trailing name. Neither the leading
name nor an error on the answer is available to the selector. Every heard turn
updates the fit immediately. An unlabelled question has no such effect.

At arrival t start an interval of length ℓ² where ℓ = bitlength(t). At its close
compare the direction of a group A of arrivals against B, the earlier population.
Write u for the projected turn, S for the sum of directions, E for the sum of
squared norms and N for the number. Use the contacts

    w(A)   = (⟨S_A,S_A⟩ − E_A) / (N_A (N_A − 1))
    b(A,B) = ⟨S_A,S_B⟩ / (N_A N_B).

Subtracting the diagonal avoids counting the perfect agreement of each turn with
itself. In units of squared projection radius, a split requires

    2 (w(A) + w(B) − 2 b(A,B)) > 2 − w(A) − w(B).

The left side measures location change. The right side charges for ordinary
variation inside the two groups. The comparison uses floors on a common grid
after adding a common offset. More than 2ℓ arrivals must support a new direction.
If the whole recent group fails that test against its source, try separating
two directions **within** the interval. Seed the second with the turn least
aligned with the source and require both sides to pay. A partition that has
not settled after as many passes as arrivals fails. These choices, including
the shape of the interval and the price, are experimental.

### Why keep the corrections?

For a sustained shift, freeze the two directions and locate the best cut across
this interval and its predecessor. It maximises a prefix sum of old contact
minus new contact, leaving at least 2ℓ for the new side. Interleaved directions
call for comparing each preceding turn separately. The `inertia` option also
reconsiders assignments between existing populations. On an interval of L turns
let S and C count stays and changes in the first reading. Seek the least total

    Σₜ (1 − ⟨uₜ,aᵢ₍ₜ₎⟩) + Σ_{t with a change} λ (1 − ⟨aᵢ₍ₜ₋₁₎,aᵢ₍ₜ₎⟩)
    λ = max(0, S−C) / (2(L−1)).

Here aᵢ is a direction active in this interval. There is a direct dynamic
program on the participating directions, with the change cost rounded down.
No penalty is needed if changes are at least as frequent as stays. The
minimisation concerns assignment at the close. **An earlier answer never changes.**

Keep the projected frame and the incident scalar corrections for at most the two
intervals. From the first changed assignment, withdraw the actual corrections in
reverse order, including the admission of new names and the clock of motion.
Deliver that suffix again, in order, to the appropriate populations. This time
each computes new corrections against its own evolving fit. A journal used
for division is consumed. The permanent memory of P populations and C shared
names on a width D chart costs O(P C² D) in the worst case. The temporary
journal costs O(ℓ² (D + C)) plus the cost of solving the short assignment
problem. P can grow. The projected frames are information about the examples.
They are neither a privacy guarantee nor an unbounded training archive.

[Cohort.lean](../lean/HolonicsResearch/HNN/Cohort.lean) proves the inverse for
state-dependent deposits in any additive group, re-delivery of a subsequence,
the cut calculation, a lost-low-place counterexample, exclusion of the diagonal
and the orthogonal decomposition used in the fixed-section control. The
algebra does not say that either proposed partition is the right one.
The C control compares **all** coefficients, names, motion and counts against
two independent receivers. In a second control 5 displaced turns in the older
interval and 64 in the newer require exactly 69 withdrawals. Changing every
return name leaves the geometric decisions unchanged.

### Reversing the order of two senses

Each fit hears 2,500 original 16 × 28 speech charts and 2,500 grey images
resized to that same chart. Both use names 0 to 9. The test asks all 500
recordings of the held speaker and the first 500 MNIST test images, with
no updates. Repeat for the six speakers. The 3,000 image decisions refer
to **six readings of the same 500 images**. During a blocked hearing the
first sense is also tested immediately before teaching the second.
The unsplit control has the identical comparison update on one graph.

| Reading | First taught | First score before switch | Final speech / 3,000 | Final ink / 3,000 |
|---|---|---:|---:|---:|
| One graph | Speech | 2,556 | 1,446 | 2,657 |
| One graph | Ink | 2,628 | 2,450 | 1,939 |
| Cohorts with inertia | Speech | 2,556 | 2,546 | 2,611 |
| Cohorts with inertia | Ink | 2,628 | 2,546 | 2,611 |
| One graph, same histogram | Speech | 2,374 | 1,097 | 2,310 |
| One graph, same histogram | Ink | 2,382 | 2,249 | 1,557 |
| Cohorts with inertia, same histogram | Speech | 2,374 | 2,344 | 2,382 |
| Cohorts with inertia, same histogram | Ink | 2,382 | 2,344 | 2,382 |

With one recent interval, reversing the order changed 405 final choices.
With two intervals and no inertia, 310 choices changed.
The two blocked orders changed 1,463 speech and 1,020 image answers on
one graph. They changed **zero of 6,000** on the two learned graphs.
Matching every histogram by rank, breaking ties in scan order, changed these
counts to 1,740 and 1,480 on one graph, and again zero on the learned graphs.
The ties leave spatial information in the chart. Identical final choices
do not imply identical weights, nor preservation of every earlier choice.

Changing the schedule to alternating visits of 1, 23, 137 and 521 examples
gave final speech totals of 2,537, 2,539, 2,546 and 2,546. Thus the stronger
claim of schedule independence already has a counterexample. The second
test adds complemented ink as a third presentation, visits all three in turn
twice with disjoint halves of their teaching rows, and ends with three graphs
in every fold. Final totals were 2,499 speech, 2,606 ink and 2,334 complemented
ink. Centring each observation sometimes produced unnecessary splits, even
inside a single sense. A change in geometry alone need not warrant a lasting
separation of what the two groups learn.

Classical comparisons include a nearest-direction mixture with change-point
detection, and least-cost path decoding on a small state space. The `sheets`
control chooses a section by a supplied geometric test such as whether most
neighbouring cells differ. It trains a common graph and one per section.
A successful loan from the common graph expires as that graph moves, even if
the borrower is absent. Its clock adds the largest incident correction on
each return. `nearest` changes who reads at query time, leaving membership
for teaching fixed by the section.

## The two readers in the live holarchy

The ring learner still discovers periods and hears the whole stream. At the
close of a measured turn it offers the second reader the unshifted grid, with
the leading name withheld. The latter can register a new output only on the
actual following symbol. A step from one pixel straight into another is
not a label. Only one expensive blind comparison against the figures is made
at the start of each block of bitlength(t) heard turns. The graph learns on
each labelled turn, including those without this extra comparison.

The readers compare which of them was right when just one was right.
Keep these counts apart by the number of distinct foreground levels in the
turn. On this particular mixed stream the ink is binary and nearly all speech
turns have many levels. This is a strong cue to the source. The cohort and
matched-histogram controls above remove that shortcut in a separate test.
The comparison graph in the mixed run has **one** set of twenty endpoints,
including ten separate names for speech. It does not assume that a spoken
and a written digit have the same name.

### The sound-only control

All six held speakers, 500 each, with the 28 × 28 eight-level charts laid in
the order of the sound panel. The `asked` score is for independent questions.
The second column allows the questions themselves to change the figures in
sequence. The symbols that would tell the correct name are absent on **both**
passes. The control and incoming results use the matched six-speaker receipts
of the incoming branch. The subsequent rows are replays here.

| Reading | Isolated / 3,000 | Adapting / 3,000 |
|---|---:|---:|
| Overnight figures | 1,946 | 613 |
| Incoming area reader with figures | 2,137 | 2,151 |
| Figures, preceding separator removed (`unpaired`) | 1,946 | 637 |
| Figures, scale over witnesses (`eligible`) | 1,946 | 1,540 |
| Share on disagreements (`compare`) | 2,214 | 2,361 |
| Same with `unpaired` | 2,214 | 2,365 |
| `eligible compare=frontier` | 2,320 | 2,268 |
| `eligible compare=reserve` | 2,409 | 2,393 |
| `eligible compare=local` | 2,412 | 2,385 |

The two figure controls used `compare=shadow` to record the unused comparison
forecast. Removing a cue alone made a small difference. Moving the eligibility
test before the shared radix shift recovered 927 answers on the adapting pass.

For the graded share use (wins+1)/(wins+losses+2). `compare=flat` pools the
groups. `compare=force` spends the whole available share on the graph.
`compare=strict` requires a win margin exceeding the binary length of the
decisive count. `compare=both` settles a decisive result in either direction
and splits the rest as above. `compare=frontier` also gives the graph a fraction
of the balance equal to the support of the unfounded alternative and silent
figures before the reading joins a figure, except when the graph has already
conceded. `compare=reserve` honours this last fraction even on a concession.
`compare=local` additionally schedules blind trials on each group's own clock.
At global turn t and group arrival a use a spacing of
max(1, floor(a bitlength(t)/t)). `compare=host` selects the processor for
the comparison. The ring learner can still run on the card.

### Order and scale outside the mixed stream

With a chart boundary supplied, [the independent comparison panel](../tools/comparison_panel.py)
presents every teaching turn, predicts then reveals its name, and asks the held
speaker without a name. The answers before and after detaching the card must
coincide. Counts below are totals over the six speakers. Forward uses the
original order by take, speaker and digit. By label sorts each take by digit
then speaker. Dealt uses the panel's coprime stride. Backward reverses teaching
only. Potential uses the sum of oriented edge responses instead of voting.

| Chart | Forward | Forward potential | Dealt | By label | Backward |
|---|---:|---:|---:|---:|---:|
| Original 16 × 28, of 3,000 | 2,556 | 2,423 | 2,505 | 2,538 | 2,509 |
| Eight levels, 28 × 28, of 3,000 | 2,442 | 2,310 | 2,418 | 2,434 | 2,410 |
| Segments of the continuous ear, of 3,928 | 2,430 | 2,372 | 2,378 | 2,396 | 2,329 |

The original 16-row table of quantiles scored 2,107. The earlier
[path-retaining cubic reader](TRANSPORT.md) scored 2,602. The incoming damped
prototype reported 2,520 in the 16-row label order, 2,384 on the eight-level
square chart and 2,493 on the continuous segments. Its segmentation result
is stronger. The last row measures naming **after** supplying those segments.
It does not show that the comparison graph found the cuts. In a live hearing
some early turns precede discovery of the period. In the mixed run the graph
saw 62,332 turns, fewer than the 62,500 complete rasters in the file.

## A relative clock at the entrance

`meter` applies the same [exposure rule](../src/holarchy/exposure.c) at the
entrance to the band. Its ordered fields are the width of the time outside,
the symbol immediately before the cue, and the cue itself. A measured onset
share is distinct from the decision how to distribute that share over pixel
intensities. The gate uses an odds correction when the current letter wave
would give the band more than it earned.

`meter=cycle` learns the most frequent binary width of a completed wait.
It first distinguishes arriving early, in that interval or late, then
the two symbols and finally the actual width. After a reset the previous
visit may be unobserved. The elapsed time is a lower bound. The finer width
is withheld until the next witnessed visit. Early and on-time are provisional
classifications. Once past the usual wait we can be sure the interval is late.

Run `build/transport entrances 0 8 1024 < "$WORLD"`. There are 38,114,957
opportunities after a nonempty interval outside, 62,500 actual entrances.
A second simultaneous reading has access only to the current 1,024-byte
window. Whenever its left boundary hides the last visit, score this also
as a partial interval. There are 36,596,814 such readings and 2,756 entrances
among them. Only the full stream teaches. Costs are total bits, and a rate
above one half is an affirmative decision.

| Clock | All bits | Hits | False starts | Partial bits | Partial hits | Partial false starts |
|---|---:|---:|---:|---:|---:|---:|
| Cue alone | 348,902 | 0 | 0 | 100,277 | 0 | 0 |
| Absolute width | 27,008 | 59,564 | 373 | 101,829 | 123 | 229 |
| Relative to the learned cycle | 25,334 | 59,608 | 387 | 83,901 | 120 | 94 |

These are different questions. A partial interval may make an upcoming
entrance much harder to anticipate. Most of those entrances were missed
at the halfway threshold. A one-world intervention replacing `meter` with
`meter=cycle` removed 884 pixel octets on speaker 3's 136 free writes, with
the same written, spoken and judged totals. The table of six mixed worlds
keeps the absolute clock throughout.

## Returning to an occurrence

The original register reader favours the earlier stretch with the most units
in common with the current one. Rarer shared units break ties. An earlier
occurrence has neighbours on both sides, a position and a bracket state.
A position counted from the start of a sentence moves when a clause is added
to its front. The time elapsed **since an occurrence shared by the two
stretches** can stay fixed. `anchor` uses this second clock. It also tries
a reading that forgets the left neighbour and absolute position. Each
candidate is priced before updating any of them on the completed return.

* `earned=field` lets an exposure account price a nominated letter.
  It can distinguish kinds of nomination, depth already heard, support
  for the earlier return, a proposed separator, bracket depth, the last
  letter and a neighbouring unit.
* `boundary` treats the end of a repeated spelling as a prediction of a
  cut. Divide its share among possible learned separators in proportion
  to their current flow. `path` also carries a whole-spelling proposal.
  If its prior share was q and the context would have given the proposed
  letter p, hearing that letter changes the path share to q/(q+(1−q)p).
  A mismatch ends the proposal.
* `anchor=contact` adds the immediate right neighbour even when it has
  yet to become a hub, if it has recurred often enough. `anchor=review`
  makes an upper proposal earn a change to a lower rate. The account
  is local to the direction and binary width of the smaller of the two
  shares in the lower forecast.
* `nobindsec` removes the earlier second-unit rule. `links` tries to
  replace it by storing paths from the shared occurrence to an actual
  return. In the fourth world with the other review options held fixed,
  the original rule scored 24 of 65 on the longer completions, disabling
  it scored 13 and learning the paths scored 15. This leaves the original
  rule in the main comparison.
* `unitage=paired` carries both the original upper wave and its revision
  through the same tree of spellings. Unvisited units divide each residual
  by its counts using the quota law. A complete unit may also be a prefix.
  Add the two ways forward, a longer unit or a new start, before dividing
  the revised rate by the old. With `tail=8192 earned=field anchor=contact
  meter eligible`, adding this receiver left the 36 at 1,971 millibits,
  increased closures from 144 to 173 of 240, reduced exact open completions
  from 6 to 2, and made 345 pixel octets where the 136 free writes had none.
  The second name panel fell from 8 to 3 of 12. This is an optional control.

### Six mixed hearings

The speech positions are identical in each 87,114,958-byte world. The
[fold builder](../tools/comparison_panel.py) changes only the contents of
those 2,500 turns. It reproduced the original fourth world byte for byte.
Every run includes the 60,000 training images, writing, code, the other
schools and the full writing gauge. The comparison is the overnight model
with the [panel corrections](../programs/holarchy.c) against that reader
with `earned=field anchor=review meter eligible compare=frontier`.
The second reader is on the card while training, with the same stored
coefficients transferred to the processor for independent questions.
The held turns in this table do not teach.

| Held speaker | Spoken control | Spoken review | Written, both | Judged, both | Starts on name control | Starts on name review | Pixel octets control | Pixel octets review |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 291 | 292 | 485 | 130 | 111 | 278 | 8,378 | 0 |
| 2 | 428 | 443 | 483 | 130 | 105 | 277 | 18,689 | 292 |
| 3 | 408 | 412 | 481 | 131 | 83 | 277 | 12,815 | 884 |
| 4 | 355 | 380 | 490 | 126 | 123 | 296 | 17,761 | 0 |
| 5 | 333 | 411 | 481 | 137 | 111 | 291 | 20,269 | 486 |
| 6 | 355 | 414 | 482 | 132 | 102 | 285 | 15,111 | 1,413 |
| Sum | 2,170 | 2,352 | 2,902 | 786 | 635 | 1,704 | 93,023 | 3,075 |

Each row has 500 spoken, 500 written and 320 drawings. The written set
is repeated. The outside judge matches drawings against the 60,000 named
image rasters. It cannot recognise a spoken label. A name alone asks
whether drawing begins. That question is different from naming a drawing
or satisfying the outside judge. A free write is one of the 4 prose, 36
original continuation and 96 newer continuation prompts. Count the whole
write, including the tail beyond the reference length. All five residual
entries came in the newer set, after a line break and a cue also used by
the training stream to request a turn. A mixed model has genuine ambiguity
at such a boundary.

The control and review both answered all 800 digit sums and differences,
7 of 8 basic binding questions and none of 6 word sums in **each** world.
Across the six repetitions, open code closed 769 and 788 of 1,440 times,
with 2 and 0 broken, respectively. These counts describe behaviour under
a changed hearing. The six sets of text questions are the same.

| Other probes, summed over six hearings | Control | Review | Opportunities |
|---|---:|---:|---:|
| Earlier fresh bindings | 54 | 54 | 96 |
| Second binding panel | 48 | 50 | 102 |
| Third binding panel | 42 | 66 | 96 |
| Fresh names in code | 60 | 37 | 72 |
| Second name panel | 48 | 33 | 72 |
| Longer completions | 175 | 168 | 390 |
| Direct | 768 | 768 | 768 |
| With a preceding clause | 24 | 768 | 768 |
| With another exchange inserted | 768 | 768 | 768 |

The last three sets are [constructed controls](../tools/crossing_panel.py).
There are 64 pairs of equal-length names per set. The two assignments of
each pair are both asked. The model hears an exchange, then one name and
a verb. It must continue with the other name. A strategy that finds the
first participant in a familiar construction suffices. There are only 128
distinct questions per set. The result establishes sensitivity to a displaced
start in that family. It does not establish general semantic role binding.
The older code-name losses and longer completions are material regressions.

### How much of the saving is the zero convention?

On the fourth world, rerun the same writing questions with `prices`.
For every reference byte the panel now records the flow of the observed
symbol at the instant it is heard with learning disabled. The [paired audit](../tools/crossing_panel.py)
checks the prompt and reference, recomputes every charge and requires the
sum to match the panel exactly. Numbers in the table are millibits per
byte. Each subgroup uses **the same byte positions** in both hearings.

| Reference | Positions | Count | Control | Review |
|---|---|---:|---:|---:|
| Original 36 | All | 21,698 | 4,311 | 1,960 |
| Original 36 | Positive in both | 19,940 | 1,781 | 1,796 |
| Original 36 | Reopened | 1,755 | 33,000 | 3,765 |
| Screened 89 | All | 53,602 | 4,548 | 1,951 |
| Screened 89 | Positive in both | 48,785 | 1,739 | 1,760 |
| Screened 89 | Reopened | 4,815 | 33,000 | 3,871 |

Three original and two screened positions remained impossible in both.
No previously supported reference byte lost support. On the 48,785 positions
that already worked, 2,088 became cheaper and 4,096 more expensive. The
aggregate gain is entirely explained by reopened paths. Earlier row
diagnostics truncated before averaging and gave about 1,950 on the 89.
The per-byte log gives 1,951.

A positive charge attached to a zero probability does not by itself make
a normalised code. As a second test, reserve a fraction 2⁻ᵏ of the entire
wave for a uniform distribution on all 256 octets. The cost is now computed
from the proper mass ((2ᵏ−1) f + 2²⁴) / 2ᵏ⁺³² for a symbol with old
flow f. At k=8 the control and review cost 3,015 and 1,946 millibits
on the 89. Choosing the best constant k from 0 through 32 in hindsight
separately for each gives 2,706 at k=3 and 1,945 at k=9. The result
still favours the review by a smaller amount. This is a sensitivity test
on the same recorded flows. The fallback is not fed back into the learner.

### Same structure, different authority

Leaving `bound` off changes the units themselves. With the same entrance
clock and no register subsystem, the fourth world cost 1,968 millibits on
the screened set. A stricter control, `mute-returns`, leaves hearing,
segmentation and registration in place and silences just the vote at
evaluation. The cost was 1,957 against 1,951 when speaking. Yet every
one of the 384 direct, fronted and intervening completions went from
correct to wrong when silenced. The scale of the average rate difference
does not indicate the size of the effect on a particular task.

`earned=surplus` interprets a single-letter success frequency q/U as a
target marginal. If the current flow is f out of W, use only the mixture
share needed to close the gap,

    s = floor(max(0,qW−Uf)/(W−f)).

Take zero when f = W. A separate proposal for a whole path still carries
its own prior. [The rounding lemma](../lean/HolonicsResearch/HNN/Exposure.lean)
concerns the single mixture before subsequent votes. On the same fourth
world this saved a further five millibits on the 89, with identical
support. Longer completions fell from 24 to 20 of 65.

`earned=portable` reads the final table hierarchy for the fixed offer
fields. `earned=coupled` also maintains the renewable reading. Every
passage begins with the portable one. External prefix letters can
authorize a change for this passage, without altering the tables.
The learner's own writes cannot pay this fee.

## Area and the cost of a second voice

For two steps s<t, put z = xₛ + i xₜ, a row. Sum z* z over all such pairs,
where the star denotes conjugate transpose. Each step contributes to the
real part once for each of its n−1 partners. Each pair contributes its
ordered wedge to the imaginary part. Thus with Gᵢⱼ = Σₜ xₜᵢ xₜⱼ,

    H = (n−1) G + i A
    Aᵢⱼ² ≤ (n−1)² (Gᵢᵢ Gⱼⱼ − Gᵢⱼ²).

A is exactly the existing area. G and the count add across a cut. A also
takes the wedge of the two partial sums. Reversing the passage conjugates
H. The identity works on any two integral observations of the passage,
including two linear mixtures of its channels. No transform or table
of complex numbers is required.
[OrientedEnergy.lean](../lean/HolonicsResearch/HNN/OrientedEnergy.lean)
proves both parts and bounds area by writing twice the determinant as
a sum of squared real and imaginary minors. The bound holds **before**
separate normalisation of different views.

In exploratory host fits on the 16-row charts, replacing the area views
by the upper triangle of G on the same local contrast blocks scored 2,247
of 3,000. Adding the separately normalised symmetric views at the same
strength as the areas scored 2,498. Both fell below 2,556. The theorem
provides a physical constraint on possible responses. It supplies no
reason to spend equal prediction authority on the two parts. The ordinary
reader keeps its original chart.

## What survives a change of storage

An address used by the lower spelling tree can be returned to the pool under
`budget=`. At such a retirement withdraw the whole subtree's count once
from each surviving prefix and from the total. The prefix's own endings
remain. The [regression](../programs/transport.c) releases a nested subtree
and a separate root child in the same operation. The parent goes from
eleven passages to its own two endings. A new word then takes the retired
number. After reuse the parent may have a higher address than its child.

The present policy is conservative. Once the bottom level releases any
spelling, start the dictionaries keyed by spelling number and the live
passages afresh. Keep the cut, counts of surviving units, unconditional
exposure rates and the learned law of return at the upper level. Discard
the upper reader's most recent visit addresses. This also discards some
associations among surviving words. None of the mixed-world accuracy
tables above enabled the storage limit.

A surface change has a different meaning. The figures, contexts, coarse
bands and pools are still the same ones. Copy their counts, release the
old allocations belonging to this reader, and close only a stand-in the
reader itself created. The [reference check](../programs/rings.c) moves a
trained reader between surfaces before asking the original questions.

## Reproducing the development measurements

The data-free tests and formal checks need no private corpus.

```sh
make build/transport build/holarchy card
python3 tools/test_transport.py build/transport
python3 tools/phase_panel.py build/transport
bash tools/lean_check.sh HolonicsResearch.HNN.{Apportion,Comparison,Exposure,Cohort,Relation,Corroboration,OrientedEnergy,NormalPhases,Partition,Prerequisites}
```

From the original recording directory and compressed MNIST files, choose
a private work directory in `WORK`. The [path preparation](../tools/gesture_panel.py)
and the [ear](../tools/sound_raster.py) are different instruments. The second
command below uses the native path with no further quantisation.

```sh
python3 tools/gesture_panel.py "$RECORDINGS" "$MNIST" > "$WORK/joint.paths"
python3 tools/comparison_panel.py build/transport "$WORK/joint.paths"
python3 tools/alternation_panel.py build/transport "$WORK/joint.paths" cohort stationary
python3 tools/alternation_panel.py build/transport "$WORK/joint.paths" cohort inertia
python3 tools/alternation_panel.py build/transport "$WORK/joint.paths" ranks cohort inertia
python3 tools/alternation_panel.py build/transport "$WORK/joint.paths" strides cohort inertia
python3 tools/alternation_panel.py build/transport "$WORK/joint.paths" return cohort inertia
build/waves ear "$RECORDINGS" 1,2,4,8,13 > "$WORK/ear28"
python3 tools/comparison_panel.py build/transport "$WORK/ear28" levels
```

The mixed test reuses the 87,114,958-byte eight-level world `WORLD`,
the 1,269-row writing panel `GAUGE`, the 65 additional rows `FAR`, the
128 MiB web source `WEB`, and the existing `WRITTEN` and `JUDGE` rasters.
These local fixtures are not distributed with the library.
The comparison panel `folds` command creates a new directory and refuses
to overwrite an old one. Check the original fourth fold and the audit.
A long panel is run as a separate [registered job](../tools/runs.py)
under the common card lock.

```sh
python3 tools/comparison_panel.py folds "$WORK/ear28" "$WORLD" "$WORK/folds"
cmp "$WORLD" "$WORK/folds/4-joint"
python3 tools/crossing_panel.py extend "$GAUGE" "$WORLD" "$WEB" "$WORK/extra" > "$WORK/audit"
cat "$WORK/extra" "$FAR" > "$WORK/test"
```

For each F from 1 through 6, in a fresh process, set OUT to a distinct
stem and run the following command. For the control omit the last five
model options, keeping `prices`. Keep the entire TSV of writes and the log
from each run. The summary includes all three classes of free writes.

```sh
build/holarchy panel "$WORK/folds/$F-joint" 87114958 2 "$WORK/test" \
  sight card places=16384 bound forks=24 asks=16 kinds=8 first=0 \
  "shown=$WRITTEN:500" "shown=$WORK/folds/$F-held:500" "judge=$JUDGE" \
  notaught gauge=prose,world,fresh prices earned=field anchor=review meter eligible compare=frontier \
  > "$OUT.tsv" 2> "$OUT.err"
python3 tools/logic_panel.py read "$OUT.tsv"
python3 tools/crossing_panel.py scores "$WORK/audit" "$OUT.err"
```

Use `matrix` with the audit and any number of these stderr files.
`paired` takes the audit and two stderr files with `prices`, and `escape`
takes the audit and one or more such files. For the text-only interventions
on the mixed hearing omit `asks`, both `shown` arguments, `judge` and
`notaught`. Include the entire writing panel and gauge. On speaker 4 the
resulting TSV was byte-identical to the one with sensory questions.

For the isolated-speech control make one question with
`printf 'p:0\\tA\\tA\\n' > "$WORK/one"` and use the same six folds.
The initial flags for that command are
`panel "$WORK/folds/$F-train" 1967500 2 "$WORK/one" sight card places=64 kinds=8 first=0 asks=1 "shown=$WORK/folds/$F-held:500"`.
Append the control or sharing options of the sound-only table above.
