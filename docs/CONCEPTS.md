# Concepts, and the medium built from them

This page tracks Holonics' concepts and states the one machine built from them, the medium in [`src/simplex`](../src/simplex/simplex.h).
Each built part is written as its state and its equation, beside its nearest classical method; the concepts not yet in the machine
are listed after it. The readers' derivations (their bounds, proofs and the measurements that chose them) are in
[research/READERS.md](../research/READERS.md). The state of the work and its measurements are in the [README](../README.md); the
library is laid out in [the network guide](NETWORK.md).

## The medium

**Complex.** Vertices are contexts: the ground g (the empty context), one port a symbol (the context of one symbol), and the dual
vertex v of each face σ = (u0, u1) → v, which holds u0's context followed by u1's. A vertex's depth is its context's length.

**Active set.** At moment t the port of the symbol y_t is active, and a face fires where u0 was active at t − 1 and u1 is active at
t, its vertex becoming active in turn, until nothing more fires. So A_t is every held context that ends at t, each once. A face's
firing is a coincidence of two waves; nothing else carries the moment forward.

**Counts of counts.** Each vertex v holds counts c_v(w) on its edges to ports, with n_v = Σ_w c_v(w) and T_v the number of w with
c_v(w) > 0. When y arrives it enters the deepest active vertex, c(y) += 1; where that edge is new, one count goes on to the next
shallower active vertex, and so on, stopping at the first vertex that already had the edge. So a deep vertex counts tokens and a
shallow one counts the distinct deeper contexts through which a symbol first came: counts of counts, recursively down to the
ground. Each depth d keeps its frequencies of frequencies, N1(d) and N2(d), the edges holding one count and two.

**The wave.** A conserved pulse `W` (held at `2^32` in the current C library, dynamic in the theory — never a static exactness wall; see `Foundation/DynamicPrecision.lean`) enters the deepest active vertex. Vertex i is a junction: of the W_i that reaches it, it holds
H_i W_i and deals that among its successors as (c(w) − D) / (n − D T), with D = N1(d) / (N1(d) + 2 N2(d)); the rest goes on to the
next shallower active vertex, then to the ground, then evenly to every port. Every split is a floor whose remainder goes on, so the
ports always hold all of W. With H_i = (n − D T) / n this is interpolated Kneser-Ney: p(w) = (c(w) − D)⁺ / n + (D T / n) p'(w).

**Tubes.** H_i is not fixed. Junctions are classed by κ = (the binary places of the depth, of n and of the top successor's count,
T), and each class keeps two counts, what it carried and what passed it by. When the world's symbol y comes, its flow f(y) returns
along the junctions it came through: junction i gave a_i of it, and f(y) − Σ_{j<i} a_j reached it, so its class is credited K a_i /
f(y) and debited K (f(y) − Σ_{j≤i} a_j) / f(y). The class then holds H_κ = (carried_κ + h) / (carried_κ + missed_κ + K), where h / K
is Kneser-Ney's (n − D T) / n, its first K of evidence. A tube widens with what it carried of the world and narrows with what it let
pass: the step of expectation-maximization for the weights of a stick-breaking mixture, taken online, the returning wave as the
adjoint.

**Division.** Each symbol heard divides one context: the shallowest vertex of A_{t−1} not yet followed by y_t gets the face
(u0, port y_t), and its new vertex takes y_{t+1} as its first count. The complex grows by about one vertex a symbol.

**Mouths.** When nothing clamps the boundary, she writes. Athena uses the
[durations of competing choices](../research/READERS.md#preservation-in-a-saved-learner) and returns
from earlier intervals. The original laboratory mouth still uses ⌊f(w) / 2^16⌋².
The drives are laid end to end as arcs that tile a circle of exactly W places. Her one carried remainder
x is a whole number, and which mouth fires is a division of it that keeps its quotient and its remainder: r = x mod W, the mouth
whose arc [lo, lo + a) holds r fires, and x ← a ⌊x / W⌋ + (r − lo). Hearing is the same map crossed the other way: for the world's
symbol, with the flow's arcs, x ← ⌊x / a⌋ W + lo + (x mod a). x starts at one pulse W; its top span is in a register and the half
spans below it on a stack, one leaving when ⌊x / W⌋ has reached a and one returning when x has fallen below W. Each then undoes the
other exactly (the `mouth` line), so over moments with the same drives each mouth fires in its share, and what she chooses with is
what the world pushed in while she heard. No mouth is owed anything between moments, nothing is drawn, and nothing strides: a
remainder that only turns by a fixed step has no places to spend, and that writer retraces itself. What is certain costs no places
to write. Below one pulse with nothing beneath there is nothing left to choose with, and the most driven mouth fires. Writing does
not learn; it spends. Each context the wave came through, the ground aside, gives up one of its counts for the symbol she wrote,
never its last, and what she spent comes back when she next hears. A path she has written wears as she writes it again: drawn
without spending at 32 MB, where her deepest context is all but certain, she copied one block of HTML 252 times and ran
non-breaking spaces 6,055 long, past the 40 her contexts count to.

**Fusion** (until December 14; last tree `b747cbd2f`): two vertices are one state where one class describes their futures more
cheaply than two, by Pearson's statistic against the binary places of their counts, recursively over their extensions. Built and
checked on a small world, it never ran on the stream.

**Levels.** The medium is stacked ([`src/holarchy`](../src/holarchy/holarchy.h)). A unit ends where its level's certainty halves:
the most the wave gives one port is below half of what it gave a moment before, one binary place lost. The run since the last cut,
named in a tree of runs, is one symbol of the level above, a medium that hears units by the same step. Writing, the top level deals
a unit and each level below spells it, following its parts without learning; level 1 weighs each unit by what the letters expect
of its first letter, level 0's flow of it over its share of the ground, so a level writes nothing the level below would not begin. Level 1 lends down what it last heard: its stretches
(below) are laid on level 0's tree of runs as their units come and go, and while level 0 hears a run, the units of each stretch that
begin with it are lent as the symbols that would come next, a junction a stretch, met before the contexts, its tube learning how
much to hold. A stretch that holds no more units than the stretch below it holds the same units, and is not lent: after a
new start every stretch holds the prompt's few units, and lent once a stretch they are one piece of evidence counted as
many times as the place has stretches (a place that had heard a long stretch wrote its prompt's words over and over). So
a passage's words guide its letters, and the cuts move with them. On 32 MB of web prose two levels take 1.2% fewer
bits than one (1.895 against 1.917 a letter; PPMd 1.934). Twin: a word cache over a letter model.

To forget a unit, first settle the surviving runs at the level above.
Each edge of such a run names a unit below, even when no context still
holds its port and even when the run is unfinished. Keep that unit's
spelling. Repeating this from the top down preserves every part of a
surviving phrase without keeping the parts of a discarded phrase on
its account for an extra pass. Contexts have a separate claim on the
number of a retired unit until its port is free to be named again.

An earlier experiment lent down the next units expected by level 1. The junction
kept units offered at least one part in 2^8 of the wave and spelled them through
the tree at level 0. On one core and one place, 32 MB took 1,890.7 millibits a
letter against 1,894.5, at two fifths the speed. Including every expected unit
gave less and took four times the hearing. On the 4 MB school the price fell from
1.938 to 1.935 bits a letter while repeat completions fell from three of four to
none. Commit `603d2539e` removed `simplex_expected` and `expects`. The current
[ordered receiver](../research/READERS.md#what-survives-a-cut) projects continuations witnessed at
distinct historical places through that same spelling tree.

**The current hold.** Before a question, take the most recent complete stretches in every retained place, at the
span the hold learned. The cut is fixed by the earlier observations. Try the largest remaining population first.
The same test that founds a class in the hold must accept each division. Allow at most as many groups as there are
positions in one stretch. A new hearing or partition releases the view. The question cannot enter its own evidence.

Score completed units under each class and under the pooled population: the question's, then each unit of the reply once
she has finished it. Carry the remainder as each price fades over one span. A class can win against the other classes while
the population alone explains the question. The partition needs two observations and a positive excess to act. Her own units
move only this reading of what the passage is about; they are never counted in the retained populations. A live reference, an
established completion and an observed sensory turn keep their own authority.

At a spelling prefix, allow both a continuation and the start of another word after a terminal. Their alphabets can
differ. Unite them before computing the likelihood ratio. Sum the class contributions to a whole population
before dividing. The ratio [multiplies the odds](../research/READERS.md#evidence-on-the-odds) of every pair of text exits from
the reply's first letter, after each live exit has its cell and the sensory shares are put aside: an exit the evidence speaks
against loses by all of it, where a blend would keep it the unpaid share. While writing, unmatched closing delimiters are
guarded against the chiral delimiter stack (`guard_closed` in [`simplex.c`](../src/simplex/simplex.c), `counters_guard` in
[`ring.c`](../src/ring/ring.c), formalized in [`MyhillDyck.lean`](../lean/HolonicsResearch/HNN/MyhillDyck.lean)): a closer that
mismatches the innermost open delimiter takes minimal share (one place), while a closer on an empty stack scales by its
empirical empty-stack rate `(empty + 1) / (total + 1)` from the observed rows, conserving the wave and leaving hearing
untouched. Once the reply's finished units match the
question's, up to a span, the share the evidence has paid for also goes back from the durations to the flow. A self-authored
ambiguous invitation to a new turn can have its own clock limit (`settle_entry` in [`simplex.c`](../src/simplex/simplex.c)).

Two reductions are exact. A prefix and its only child share a population while they have the same complete
spellings, by the [prefix support bound](../lean/HolonicsResearch/HNN/PrefixSupport.lean). Within a row each
occupied class has a bit. Its count lies after the earlier set bits even if they span several machine registers.
Changing the width of the registers does not move the combined address.
The same representation stores which classes followed one another within a place. A choice can unfold just its
own row. Saving unfolds one row at a time, so the order and contents of the stored matrix stay unchanged.

[Measured contacts](../src/hold/impedance.c) give a separate reading of the left and right neighbors and the
boundary of a phrase. The application does not charge that observation on top of the class forecast.

**Holds.** The medium's state is the nearest past, and each symbol overwrites it; what a passage is about, or whose voice it is,
lies across more symbols than that. A hold ([`src/hold`](../src/hold/hold.h)) keeps a class across a stretch of the units level 1
hears. Classes are split, never founded one stretch at a time: one class holds every stretch and splits in two where its stretches
disagree by more than the split costs. A symbol pays for a share of its own on each side when Pearson's statistic of its 2 × 2
table (this symbol or another, this side or the other) passes the binary places of the class's count, as fusion's test does;
the first sides are cut by the symbol whose count varies most from stretch to stretch, in it and not for its count, so each holds
many stretches; stretches move to the side that scores them better until none moves; the split stands when what the sides score above the class
passes one place a stretch and, for each paying symbol, half the places of the count and one more. The stretch is the length whose
splits pay most, among lengths doubling while two stretches are left, chosen again each time what she heard doubles. Writing,
each port's drive is tilted by what the held class still expects of its unit in the stretch being written over the ground's share:
the class's share times the stretch, less one unit for each she has written there, and never below the lesser of the class's
share and the ground's times the stretch. A unit the class favours is written about as often as its stretches hold it and then falls to the
ground's share; drawn with replacement instead, a class that holds runs of spaces wrote them 1,488 letters long. At a stretch's end
the same carried remainder deals the next class by how often each followed the held one. On sound the same hold keeps a class
across a stretch of the coarse places of what the line did not foresee, and holds stand in a tower (`programs/waves.c`): each
hears the class of each stretch below as its symbol, for as long as a level finds classes and has heard as many stretches as its
classes' followings have cells, and a hold's next class is dealt tilted by the class held above. On speech three levels keep
loudness for 4, 32 and 256 ms, and that alone is loudness over noise, with no voice. A bore is a class of the second hold's
stretches by the line's own impedances: each bore's line runs a stretch from rest, the stretch joins the bore that leaves the least
unforeseen, or founds one on its own reflections where the best leaves more by more than a bore's reflections take to say
(½ S lg(E_best / E_own) > M J places, for a stretch of S samples and M junctions of J places). A bore is the mean of its
stretches' own reflections. Writing, the line glides to the held bore, and its source is what a wave of the stretch's level
leaves under that bore, E Π(1 − k²), scaled by what that bore has been found to give. Four things about the source were found
by measuring the world and her wave. The ring is the one on which the low end of what the reflections left met itself: on
the wave itself the mouth's first resonance passes for a pitch a stretch in nine. Of what a bore leaves, the low end returns
at the pitch and the top does not (62% below 500 Hz, 34% from 1 to 2 kHz, 3% above 4 kHz), so the share that returned is a
pulse a few places wide and the rest is even. A line of junctions has no nought at rest, so every part of the source is
brought back, a pulse over its own turn and the rest over the longest ring's: a source with a mean lay two thirds below
60 Hz. And the even part's direction is dealt evenly by the mouth, since the medium's own repeated within eight places a tenth
of the time (README).

**Stretches.** A passage's own units say what it is about more nearly than a class. Each level above the bottom keeps stretches of
the units it last heard ([`src/simplex`](../src/simplex/simplex.h)), each a quarter of the next (4, 16, 64, ...) while two of the
longest have been heard, as the hold weighs its lengths: each a junction of its own, met after the contexts and before the ground. A
stretch deals its units' counts as a vertex deals its edges, discounted by its own frequencies of frequencies, and its tube learns
from the returning flow how much of the wave to hold. So hearing and writing are tilted by the passage at once, and bits measure it:
on 2 MB of web prose level 1 spends 4.4% fewer bits on units it knew (10.47 against 10.96 a unit). A stretch holds what she heard,
and what she wrote only as she learns it: one that met her unlearned writes fed itself, and she wrote "the the the".

**Rings.** State that turns ([`src/ring`](../src/ring/ring.h)). A ring is a circular line of d places with a head: each time it is
turned the head leaves the moment's symbol at its place and moves on, so what lies under the head is the symbol of one turn ago,
and the head's place is the ring's phase. The first ring is turned by every symbol and each ring after it by the carry of the one
before, so the phases together are a place in mixed radix. No period is given. Every period is tried at once, each counting the
symbols at its phase and at the place the kept rings give. A table of counts costs the places it takes to say its symbols one by
one, each by the counts before it and one more for every kind, L = Σ over its cells of lg (t + K − 1)! − lg (K − 1)! − Σ_x lg c(x)!,
and a period is kept when L without its phase passes L with it by more than its name takes: the places of how many periods are
tried and of how much she has heard. The period that saves most is kept each time what she has heard doubles. A ring of one place
saves nothing, and a multiple of the true period knows no more in more cells. On 2,000 MNIST digits heard as a bare stream of
lit-or-not pixels she keeps 28 after 2,048 pixels and 28 again, turned by the first one's carry, after 65,536.

**Figures.** A figure is a class of whole turns, held across a turn: set at the last ring's carry and left alone by every symbol
inside it. A cell's shares are s(x) = (c(x) + T low(x)) / (n + T), T the kinds it has seen and low the shares beneath it. Under a
figure f, at place p, where the rings hold and the symbol before are k, the shares are the cell (f, p, k)'s, and beneath that the
junction of its two parents with what they share divided out, s(x | f, p) s(x | p, k) / s(x | p) made to sum to one. Each figure
scores the turn being heard symbol by symbol, w_f ← w_f s_f(y); a figure not yet founded stands beside them with the ground's
shares; at the carry the turn joins the figure that scored it best. The mouth's carried remainder takes each symbol by the figures'
mixture, and writing, the same remainder picks one figure at the carry and it is held for the turn. A ring kept among whole turns
is weighed against the figures: it lengthens the turn only where its phase saves more a symbol than they do over the ground; else
it is kept above the turn, and a figure is given, before a turn, its share of the turns held at that place of the rings above. On
the digits she keeps a ring of 2 above the squares,
founds 512 figures over 1,916 squares, and spends 0.194 bits a pixel against the ground's 0.204. The counts lie on the card and a
whole turn is scored there at its carry: a lane a figure runs the turn through that figure's shares, its weight a mantissa and how
many quarter spans it has been moved up; a lane a symbol lines the weights up and sums the mixture;
a lane a symbol adds the turn's counts where it joined. Heard unsaid, whole turns are scored a batch a launch against the figures
as they stand, a figure founded ending the batch.

The rings are also a knower of the medium's letters ([`rings_knower`](../src/ring/ring.h)), so sight is in her one wave. The
weights the figures give a turn's symbols at its carry, kept as the turn is heard, are what the figures know before each
symbol comes; their mixture's share of every kind there is lent beside the contexts (below). Her own symbol turns the rings
and steps the weights, and one figure is held for a turn she says. A new prompt deals the figures afresh and leaves the
rings where they stand: a ring has no first place to go back to, its phase being the count of what it has heard and said.
On the 2,000 digits, the second half: her letters alone spend 223 millibits a pixel, the rings alone 186, her letters with
the rings beside them 176. And from the bottom's wave, one symbol a moment as she says prose, she says digits: 130 pixels
in 1,000 lit (the world 131), each a median of 34 pixels from the nearest digit she heard (17 to 50 from the tenth to the
ninetieth in a hundred; the world's own 47, 24 to 70). In the reference's small squares: 445, 389 and 337, and every
square she says within 2 pixels of one heard. The knower's counts are mirrored on the cores.

**Names.** Text and sight are one stream. A symbol that is none of the rings' kinds does not turn them; it rests the kept
ones, so the pixels after it begin a turn at its first place, and a ring's phase, which has no first place of its own,
takes one from the text beside the raster. And it is heard: each figure counts the symbol its turns began after and the
symbol that followed them at once, or that a pixel did, and each such symbol how often a turn began after it. So a symbol
heard just before a turn deals the figures by the turns that began after it. When a turn she heard has closed, every figure
says which symbols follow by what it scored of the whole turn; when she said the turn, the figure she held says it. These
are matters of degree and are lent as shares. One thing the rings know is not a matter of degree: whether a pixel or
another symbol may come at all. That is a second saying, a tilt of nought or one through the door
([`rings_gate`](../src/ring/ring.h)), which forbids only what her counts have never seen: another symbol inside a turn
where none ever cut one short, a pixel after a turn where none ever followed one. After a symbol that is no pixel it is
silent, for the contexts hold that symbol and know what follows it, and the rings lend nothing after a symbol no turn ever
began after: in a text that is nearly every moment. Without it she said a pixel after a third
of the digits she was shown, for the name's share is only as sure as which name. In the reference's squares, each a line of
its figure's name, the square and the name again: asked for a figure by name six times she says it six times, each within 2
pixels of one she heard, and names it after; shown 16 squares she never heard, with no name before them, she names 16. On
2,000 MNIST digits with their labels, a line a digit: asked for each digit 16 times she draws it, the rows a reader's
noughts, ones and twos with strays, and names what she drew as asked 118 times of 160; shown 500 digits kept back she names
375 right, where the nearest heard digit on the same pixels names 422 (before the second saying, 263). Twin: a mixture of
Bernoulli templates with a class count a template, the class read off the posterior.

**Counters.** State that holds a count ([`src/ring`](../src/ring/ring.h)). A counter is a pair of kinds: one raises it and the other
lowers it, and its level is which half of the pair is left when the two have met, and how many. Every pair of kinds is a counter
from the start and keeps its span, the most it has stood above its start and below. A pair is tried, a table of counts by (level,
kind) kept for it, while its span is within the binary places of what she has heard and each of its kinds has been heard as often
as those places squared: a pair that balances stays within its nesting, and one that does not wanders as the root of its count.
A pair tried is kept by the rings' law, when its table says what it counted in fewer places than the same counts without the
level. On 2 MB of code, every octet a kind, she keeps three: ( ) after 32,768 octets, [ ] after 262,144 and { } after 524,288,
with spans of 18, 4 and 6, and no other pair of the 32,640.

A pair's level alone does not say what is open. One opener never closed, a bracket in a comment, and every level after it is
one too many: over those 2 MB the level of ( ) wanders from 0 to 14. And three levels do not say which mark is innermost. So the
kept pairs share one word: what is open, the innermost last. A pair's lesser kind opens a letter and its greater closes it; a
closer closes the last letter of its pair that is open, and a closer with no letter of its own leaves the word alone. That is
the marks' own algebra: an opener then its closer is nothing, and a closer then an opener is not. A letter is let go when the
odds pass even that it will never close: when, of its pair's letters, those that closed after lasting as many binary places
are no more than those that never closed. A closer that finds its letter let go takes it back, and the letter is counted as
lasting one place more than it had when it was let go, at most, so one closer far away cannot make every later letter wait as
long. The word's counts are by (the innermost letter, kind), and a kind's tilt is its share after the innermost letter over
its share after any: a closer whose letter is not innermost has next to none. On the same code 53 letters are let go and 42
of them taken back.

**Steps.** State that kinds step ([`src/ring`](../src/ring/ring.h)). A counter is a state two kinds move, one each way, and a
ring one that every symbol moves by one. Take the limit off: every kind has a step of its own on one line. A step is rigid,
the same wherever the state stands, so one hearing of a kind's step fixes it for every state. That is what a context cannot
do: after a school of the one-digit sums with 16 of the 100 pairs never said, her letters write 76 of the 84 sums she heard
and none of the 16 she did not. Steps are not tried one by one, for every kind has its own; they are solved. A try names a
kind that rests the state and a kind after which the world says where it is. Between two rests, what is heard before the
second kind is a history and what follows it is a label, and the try claims one equation a stretch: the history's steps are
the label's. A kind's step is by its place, how far it stands before the next boundary of the try, so a numeral is the sum
of its digits' steps and a numeral never heard still has a place. The equations are kept in echelon on a ring of 2^61 − 1
places. A stretch heard for the first time whose equation the others already give was foretold, and a try is kept when what
it foretold, each label the places it takes to say one of the labels heard, is more than its name, with no two labels heard
at one place. Errors debit the saving. Where kept tries say different kinds, the one that has foretold most says.

**Non-premature matroid retirement and deferred turn admission.** An unkept try whose label collisions cannot be cleared by
dropping any single uncorroborated observation—certified either by two disjoint passage halves that each independently collide
or by empty common intersection of the uncorroborated collision supports—is permanently unmendable and retires immediately;
neither a single-label try nor an unmendably collided try can hold a pair open past the places squared. Retired unkept tries
collapse to a two-word key on their live pair (nothing on a dead pair) and recycle their slot. Turned readings wait until the
plain placed reading of their mark is retired or wrong, then prune provably unmendable turn characters whose untouched placed
collision supports have empty common intersection before replaying the pair's passages in parallel across cores. Formalized
without axioms beyond Lean core in [`MatroidPruning.lean`](../lean/HolonicsResearch/HNN/MatroidPruning.lean).

**Continuity of a place.** Adjacent segments on the input tape are each partitioned into simultaneous
places. The tail of place i in one partition and the head of place i in the next are separated by the
other places on the tape. [Athena](../src/athena/athena.c) closes the steps' open stretches, runs of
consecutive reveals and outstanding nominations at that gap. Equations and completed observations survive.
The steps neither invent a separator nor charge the tail for a label from the next partition. This also
means an observation split across two places can go unlearned. A single continuous place has no such gap.

The levels also release their active suffixes, partial spellings and open references at
the cut. The counters and sensory turns follow the original stream in order and keep
their clocks. Completed sequences stay as separate places in the [Hold](../src/hold/hold.c),
newest batch first, with an allowance of one window per lane for the older intervals
in a bounded hearing. The ordinary saved sequence lengths retain the cuts. Earlier
checkpoints contain no record of gaps already crossed.

**What a remaining label can reach.** At a single place the [steps](../src/ring/ring.c) first try the labels
they heard. To assemble an unseen one, fix its length and its first turn, including the possibility of no turn.
Each position now contributes a single column. A column absent from every equation cannot cancel a history,
since the history and the other positions use different columns. Reduce the surviving columns, subtract the
first choice at every position and ask which changes add to the remaining vector.

First put the changes into joint coordinates, starting at the rightmost place. Each new
direction has a leading one and vanishes at every earlier column. Earlier rows stay fixed.
A suffix uses only the directions it introduced, even as the basis grows. If the target
needs an absent direction, discard this shape immediately. Two coordinates might each
reach a requested value but move in lockstep, for example. The first differing coefficient
in this coordinate system must change its own pivot column, so equality of sums is preserved
in both directions.

Lift each change in its shorter direction round the ring. For each coordinate, keep the furthest reach in
each direction at one position. Across the suffix add the reaches, counting full turns, and take the common
stride of the changes. A residue r on a ring of size d must have a lift between the backward and forward
limits that is a multiple of the stride s. If g = gcd(d,s) does not divide r, the branch closes without a match.
Otherwise the [two reduced clocks](../src/number/number.c) of sizes d/g and s/g are coprime. The nearest
forward lift and its complement in one joint period suffice to test both bounds. These clocks come from a
coordinate and its possible changes. Successive places of a numeral generally share factors.

The [finite reach proofs](../lean/HolonicsResearch/HNN/LabelReach.lean) cover centering, projected bounds
and the two lifts. A failed coordinate excludes a whole suffix. Passing every coordinate still leaves holes
and dependencies between coordinates, so the original equations check the complete label. The shortest
label wins, breaking ties by the original order of the kinds at each position. There is no search quota.
An ambiguous system can still require exponentially many choices.

**Removing one observation.** Two labels can collapse to one place. The steps can test whether removing a single
observation separates them and whether the remaining equations then predict a different answer for that observation.
Each row keeps the coefficients of the observations that produced it during this test. If a dependence uses the line
under consideration, deleting it leaves the same span and cannot separate the labels.

Otherwise its coefficient p is well defined throughout the span. Take a row u with p(u) nonzero. Replacing x by
x − p(x)u/p(u) retracts that contribution. The image is exactly the span of the surviving observations. As the rows
are visited in arrival order, one pivot is missing. When a later row needs the omitted observation, its projection can
fill that pivot. Normalising the new row exchanges the two directions, leaving the later pivot missing instead.
[Removal](../lean/HolonicsResearch/HNN/Removal.lean) proves the span and pivot identities over a field.
The [implementation](../src/ring/ring.c) still checks the proposed correction against the actual labels.

One line cannot hold two conventions: a sum and a product of the same two kinds would put two labels at one place. So a try
may have a third kind, a mark, that says which line: only the stretches whose history holds the mark are its, and the kinds
before the mark and after it have steps of their own. And a try says how it reads a label: whole, as one name with a place
of its own (a product's answers are such); by its places; or by its places with one kind that turns the kinds after it (a
minus before a numeral). None of this is told. In schools, every octet a kind: of the one-digit sums she keeps the line end
and the equals sign after 1,024 octets, the equations make the digit kinds worth 0 to 9, and she writes all 16 sums never
said. With sums, differences and products of one digit together she keeps a try under each sign; under the plus a digit
after the mark is worth what it is before it, under the minus the same the other way round, and a product's line has the
primes for its directions; she writes all 16 unsaid sums, all 16 unsaid differences and the 4 unsaid products of 12 whose
answer she has heard. Of the sums of numbers below 100 she hears 335 of the 10,000 and writes 200 of 200 unsaid ones, 108
of them with an answer she never heard; with differences in the same world, 200 of 200 of those. Her letters alone write
none of any of the unsaid. (She wrote 199 and 144 until two things were set right. An answer is built, the shortest first,
from the kinds heard at each place from the right of any answer: built only from answers of its own length, `2 + 3 = `
had no `5` to build, for few answers of one digit are said. And a reading with a turn learns every stretch of its mark, an
answer without the turn read by its places, and is weighed by the answers that hold its turn alone: given only the
answers that held the minus, it never learned that a difference can come out plain, and all 56 it missed were above
nought.)

The search has to be quick in prose, and it must not end where a school lies beside prose and code. It used to end a rest
at its first gap longer than the places squared and a pair at its first stretch that held its second kind twice; so in one
world of prose, code and a school no try was kept, and she wrote none of 200 unsaid sums. Now a pair of a rest and a second
kind learns from a stretch only inside a run: where more of the rest's stretches in a row than the places have each held
the second kind exactly once. A school is such a run and a text almost never is. So nearly nothing is tried in a text (483
tries over 2 MB of code, where ending each pair as soon as it did not fit tried 379,806), a pair keeps what it learned
when the school gives way to the text, and what is heard past the places squared since a kind is no stretch and ends
nothing. A kept try asked about a line that is none of its own, one that holds a kind at a place none of its equations
held, says nothing without a search: no label's steps can be that history's. In the school beside a text of the reference
she writes all 6 unsaid sums and all 6 unsaid differences, where the old law wrote none; in the one world of 8 MB of
prose, 2 MB of code and the school, 200 of 200 unsaid sums and 200 of 200 unsaid differences, as in the school alone.
What a run costs is the first lines of each, as many as the places, and a convention whose lines lie singly among a text
is not found. One wrong label still ends a kept try: that bound has yet to become a cost, a try kept by what it foretold
less what it got wrong. And a product of longer numbers is not a step along a line.

**Kinds** (`src/kind`, until December 13; last tree `d44798f71`): classes of a level's units dealt by exchange, the number of
kinds kept where the kinds' order and their members' names take the fewest places, lent to level 1 as a second path. On 8 MB of
prose as words, kinds and places beside the words took 7.27 bits a word against 7.78; level 1 spent 1.2% fewer bits on the units
it knew; the letters gained nothing, and nothing read them.

**Wires** (a role as a wire between places, the j-th of a kind copying the i-th of the stretch before) were struck: they
saved 26 millibits a unit over 32 MB and bound none of the panel's rows, for the name heard and the name to say are not one
unit when her units glue a name to its stop.

**Binding.** Her units cannot carry a name (a unit ends where her certainty halves, and a name said twice is certain), but her
choices can. A choice is a letter heard with under half her wave; a run of them is a span, ended by the first letter she is
sure of, so a name she never heard is one span. A span is a register, and its role is its place among the spans since the last
rest (a prompt's start, or a kind the steps rest on): in "Alice gave the book to Bob. Bob thanked " the giver is the first span
whatever her name. Every register of the passage is in reach till the next rest. Where a span ends having begun a register's
letters again, the edge from that register's role to each vertex of the context the span began at is hit; wherever a vertex
comes with a register of an edge's role in reach and another letter follows, the edge is broken. An edge is kept while its
hits, each worth naming a port, outweigh naming its two ends and its breaks ([`holarchy_registers`](../src/holarchy/holarchy.h)).
At a context with a kept edge whose role holds a register, the register's own letters and the sure one that ended it are told
through the one door while she follows them. Many places learn the edges and only her own place tells (no tube learns on the
card). On the whole rung with a school of relations laid through it she names the giver after "thanked " for names she never
heard (Alice, Maria, Hannah) and the city after "south of " (London), 4 of 8 bind rows where she had none; a register born by
its symbol, as first built, lived one word after a space and bound only after a line end.

**Knowers, and one door.** The medium's state is the nearest past. A ring's phase, a figure, a hold's class, the word of what
is open and the place a sum stands at are each a state the nearest past cannot hold. The symbols act on it, by turning it,
setting and holding it, stepping it, or opening and closing it, and it has a table of what followed it. That is one kind of
part four times over, and the acts are not a loose list: every finite machine is a cascade of turns and holds, one driving
the next (Krohn and Rhodes, 1965). Her rings turned by a ring's carry are that cascade and so are her levels; a step is a
turn with no period, and the word is nesting, the one thing past any finite machine. Such a part is a knower, and what it
says is one number a symbol, a tilt τ(w): its state's share of w over its share after any state. A tilt multiplies the flow
f the contexts give. Multiplied at the mouth it acts only when she writes, at full strength, and nothing learns whether it
was right. So the wave is told instead ([`simplex_tell`](../src/simplex/simplex.h)): the knower lends a junction for the
moment whose masses are (f(w) + 1)(τ(w) − τ_min), τ_min the least tilt it said. The junction is met before the contexts and
holds H of the wave, so the flow is H Q + (1 − H) f with Q in proportion to f (τ − τ_min); with B = Σ f (τ − τ_min) / W
that is f τ exactly, made to sum to W, when H = B / (τ_min + B). H is not set: the junction's tube learns it from what the
junction gave the world's symbol, as every tube does, by the kind of the knower's state and the binary places of the mass
told, and the hold that credit settles on is the likeliest one. A knower told after another is told the flow with the
other's junction in it and is met before it, so knowers compose and none starves another. A tilt is for a part that
forbids, or chooses among what the contexts allow. A part with a whole distribution of its own, which already counts what
the contexts count, says a share instead: its shares are lent as a junction beside the contexts
([`simplex_lend_share`](../src/simplex/simplex.h)) and its tube learns how much of the wave to hold; before the tube has
learned, the junction holds what the share claims, for its masses are parts of the wave and no counts (read as counts, a
share of a hundredth was held nearly whole, and where nothing had been learned she began a raster after any digit). The
rings are such a part. A
figure's share of a pixel goes by the pixel before it and the one above, and the letters' contexts count the pixel before
too, so a tilt multiplied onto their flow counts it twice: on 2,000 digits the rings' saying as a tilt spends 197 millibits
a pixel, more than the rings alone (186), and as a share 176. (Sound's streams go the other way: a stretch's pitch told
with its kind and its voice is another stream's state, which the pitch's own contexts do not have, and as tilts the three
streams take 14.27 bits a stretch where as shares they take 14.85.) Every share is lent before any tilt is told
([`holarchy_know`](../src/holarchy/holarchy.h)): a telling holds the flow as it stood when told, so a tilt told before a
share was lent holds the wave without it and leaves the share what is over. The counters showed it. In one world of prose,
code, sums and labelled digits they keep a pair from the code and from then on tell at every moment, a picture's too,
where every pixel's tilt is one; told before the rings lent, their junction took the wave with the letters' flow alone.
As she heard it cost a twentieth of a pixel's bits. As she drew, the rings were all that knew where on the raster she
was, and her digits began right and left it (named as asked 84 times of 160; lent first, 123, and the digits alone 121).
And a knower's state may be a guess as she hears:
which class holds this stretch, whose voice this is. Its tube's hold is then how far the guess has been right. As she says,
such a state is hers to fix, and its tilt is told whole ([`simplex_tell_whole`](../src/simplex/simplex.h)): the junction
holds H = B / (τ_min + B) and the flow is f τ exactly. The class she holds says so to her letters
([`holarchy_voice`](../src/holarchy/holarchy.h)): for each next letter, its chance under the class over its chance under
the ground, over the units that go on from the run so far and, as often as the run is a whole unit, over those that could
begin; the class says which unit and the ground says where a unit ends. With it her one writer holds "I" from a hundred
words to the next by 0.29 to 0.43 over four samples (0.07 to 0.22 without it, from the same hearing; her writer from the
top level down 0.26; the world 0.5) and her words are as whole as without. What is open is no guess when she hears, and
the counters keep their tube: told whole she closes 182 of 240 open rows of code with none broken, sooner than the world's
own text, which closes 156. She hears and writes through the
same door, and she writes one bottom symbol a moment from the bottom's wave
([`holarchy_say`](../src/holarchy/holarchy.h)), every level moving on as when she hears: a unit dealt by the top level and
spelled down can be weighed by nothing the bottom knows past its first letter. The counters and the steps are knowers of
the letters. At two levels, where neither worked before: in the school of sums and differences below 100 she writes 200 of
200 unsaid sums and 200 of 200 unsaid differences, and their tube came
to hold all of the wave by itself, for they were right each time they spoke as she heard; of 240 lines of unheard code cut
where brackets are open she closes 146 within the world's length and closes a wrong bracket once, and at one level 150 and
2 (the tilt at the mouth at one level 144 and 0, her letters alone 92 and 11, the world's own continuation 156 and 0). In
one world of prose, code and the school together she closes 128 to 141 and breaks 1 to 3 (four hearings that differ only
in the steps; her writer from the top level down closed 57 and broke 9), and writes 200 of 200 unsaid sums and 200 of 200
unsaid differences as in the school alone, since the steps learn only inside a run (below). As she writes from the bottom, level 1's lendings move on with her own units, each taking one only where it holds
none that begins so (taking every one, a unit she wrote was lent the more for it and written again). Her prose so, 100,000
letters after 32 MB: a word tells the next by 412 millibits (the world 267, her writer from the top down 785), and her
rarer words come back within a hundred words 353 times in 1,000 against 30 reordered (the world 503 to 51, top down 69 to
27). Those reads moved toward the world and her sentences did not: a lending brings her last units back at the start of
any word, whatever the sentence wants, and she doubles `the the` where the world doubles marks. A second path is a sum and
asks nothing of the sentence; what forbids, and what chooses among the allowed, has to multiply.

**One moment.** Listening: the ports' flow is the guess (a hit where the world's symbol holds the most), the world's symbol's
flow returns to the tubes and its counts along the active vertices, one context divides, and its port fires the faces. Writing: the
same, except that the mouths' deal sets the symbol and nothing returns.

| Part | Nearest classical method | What differs here |
|---|---|---|
| Complex and active set | A context tree / suffix trie walked by its matching contexts (PPM) | Contexts are grown by right extension, faces fire on coincidence, and no order bound exists |
| Counts of counts and the wave | Interpolated Kneser-Ney with one discount an order (Chen and Goodman, 1998); its deterministic minimal-path form is the sequence memoizer's (Wood and others, 2009) | Nothing in the estimate; integers throughout, every split a floor whose remainder goes on |
| Tubes | Interpolation weights fitted by expectation-maximization (deleted interpolation, Jelinek and Mercer, 1980), online and by class of context, as PPMZ's secondary escape estimation (Bloom, 1998) | The credit is the world's symbol's flow returned along its path, in integers |
| Division | LZ78 and PPM context growth | One context a symbol, the shallowest missing, with no order bound |
| Mouths | Sampling at temperature 1/2, the sampler an asymmetric numeral system's decoder (Duda 2009), drawing from the counts without putting back | No draw and no seed: the decoder runs on the places its coder took in while she heard, one remainder for the ear and every mouth |
| Levels | Harris segmentation by successor variety (1955), then a word-level n-gram model over the units | The cut is the level's own certainty halving, and every level is the same medium |
| Fusion | ALERGIA (Carrasco and Oncina, 1994), CSSR (Shalizi), Myhill–Nerode minimization | The test is a description-length one, in binary places |
| Rings | A periodogram; the Bayes factor of two contingency tables under a uniform prior (Laplace's rule said one symbol at a time) | Every period tried at once over symbols, kept by what its table saves with no cost named, and cascaded by carry into a place |
| Counters | The counter of a Dyck language (a one-counter automaton); bracket matching learned as a balanced pair | Nothing says which symbols are brackets: every pair of kinds is weighed, by its span and then by what its level saves |
| The counters' word | A pushdown's stack; the polycyclic monoid | The letters are the pairs she kept, and a letter never closed is let go by the odds from how long her own letters last |
| Steps | A weighted automaton over the integers; a linear code's syndrome, by elimination over a prime field | Which kinds rest and reveal the state is tried over every pair, the steps are solved from what she hears, and a try is kept by what it foretold |
| Kinds | A class-based n-gram model (Brown and others, 1992) by exchange (Kneser and Ney, 1993); its emission a move-to-front cache within each class | The number of classes is the doubling at which the description is least; the classes' order is heard by the same medium; the second path's weight is a tube |
| Knowers and the door | A product of experts (Hinton, 1999) with its exponent replaced by an interpolation weight learned online; logarithmic opinion pooling beside deleted interpolation | The expert's share is a junction of the one wave, its weight a tube credited by the world's symbol's returning flow, by the kind of its state |
| Figures | A mixture of Bernoulli templates over a raster, fitted in one pass with hard assignment, with a causal neighbourhood (Abend, Harley and Kanal, 1965) | The raster is the rings she kept; a class is founded when none beats the ground; a figure reaches the symbol through a junction |
| Holds | A mixture of unigram topics over fixed blocks, split divisively under a description-length stop, with a Markov chain over the blocks' topics; cache and trigger models (Kuhn and De Mori, 1990; Rosenfeld, 1996) | The block's length and the number of classes are what pays in binary places, and the next class is dealt by the mouth's remainder; a block written draws its class's composition down, as from an urn |

## The readers

Around the medium stand the readers that decide what she hears and issues. Each is one rule in the code below; its derivation, with
the bounds that let it act and the comparison that chose it, is in [research/READERS.md](../research/READERS.md).

| Reader | Code | Its derivation |
|---|---|---|
| The ordered contact, the entrance clock and the second reader of comparisons | [`src/transport`](../src/transport/transport.h), [`exposure.c`](../src/holarchy/exposure.c) | [Contacts, clocks and the second reader](../research/READERS.md#contacts-clocks-and-the-second-reader) |
| What a saved learner keeps of an observation, and when a return may change a forecast | [`src/athena`](../src/athena/athena.c), [`hearing.c`](../src/transport/hearing.c) | [Preservation in a saved learner](../research/READERS.md#preservation-in-a-saved-learner) |
| The ordered receiver at a cut, and the currents that survive it | [`holarchy.c`](../src/holarchy/holarchy.c), [`crossing.c`](../src/hold/crossing.c) | [What survives a cut](../research/READERS.md#what-survives-a-cut) |
| Which distinctions survive an exchange of partners, turns or orders | measured, not a rule of its own | [Which distinctions survive an exchange](../research/READERS.md#which-distinctions-survive-an-exchange) |
| Independent responses counted on a common set of exchanges | [`holarchy.c`](../src/holarchy/holarchy.c), [`crossing.c`](../src/hold/crossing.c) | [Counting independent responses](../research/READERS.md#counting-independent-responses) |
| Completing a frame, and one allowance across a spelling | [`relation.c`](../src/transport/relation.c), [`simplex.c`](../src/simplex/simplex.c), [`crossing.c`](../src/hold/crossing.c) | [Completing a frame](../research/READERS.md#completing-a-frame) |
| When joint evidence may move a choice, and what bounds its price | bounds on the readers above | [Which joint evidence can earn a different choice?](../research/READERS.md#which-joint-evidence-can-earn-a-different-choice) |
| A boundary recovered from the two margins of a return; a scale learned late | [`exposure.c`](../src/holarchy/exposure.c), [`ring.c`](../src/ring/ring.c) | [Recovering a boundary](../research/READERS.md#recovering-a-boundary-from-the-two-margins-of-a-return), [When a scale arrives late](../research/READERS.md#when-a-scale-arrives-late) |
| The review of a register, how long a return lasts, and where disagreement goes | [`exposure.c`](../src/holarchy/exposure.c), [`holarchy.c`](../src/holarchy/holarchy.c) | [The scope of a review](../research/READERS.md#the-scope-of-a-review), [How long a return lasts](../research/READERS.md#how-long-a-return-lasts), [Returning disagreement](../research/READERS.md#returning-disagreement) |

## Concepts not yet in the machine

- **Lines, and rings in the wave.** Built for the senses outside the medium (`programs/waves.c`, README): a chain of two-port
  scattering junctions, f' = f − k b, b' = b − k f with k = (a − b)/(a + b) of two impedances' counts, passive whatever it
  learns, and its open end closed into rings. Rings, figures and counters are built beside the medium (above). Not built: a
  ring's phase, what it holds and a counter's level as ports of the medium's own wave, so that bits measure them and her code
  closes what it opens; figures of the line's impedances for sound; the k-port junction b_i = (2/Σ Z) Σ_j Z_j a_j − a_i over the complex, so waves cross and
  interfere inside it.
- **Faces as shears.** A heard symbol as an integer 2 × 2 matrix of determinant one written in L and R; her passage as a point on
  the Farey line, Euclid's algorithm giving the faces back; charts of that point (the tree, the line, the primes), glued by the
  Chinese remainder theorem. *Twin:* transfer matrices; fractal prediction machines (Tiňo and Dorffner).
- **Cells and membranes.** Farey intervals that divide at the mediant where disagreement lasts and fuse where it does not, and
  exchange across shared ends, J = −L∇μ, so a passage never heard borrows from passages that end alike. *Twin:* context trees grown
  and pruned (Rissanen, VLMC, CSSR); smoothing over a graph Laplacian of contexts.
- **Tubes as units.** Built in part as levels and lending (above). Tube conductance per path rather than per class (Tero and others,
  2007), so a path often crossed thickens into its unit, costs bits as a tube of each junction's own with its class's hold as its
  first (2.09 against 2.03 a letter at 8 MB): a junction is crossed too seldom to learn alone. Not built: level 1's contexts lent
  down. *Twin:* hierarchical context models.
- **Cilia.** Transport up and down the tower as the area a cycle of parts encloses in its shape space (Shapere and Wilczek), so a
  direction is which way a cycle is crossed. *Twin:* coupled oscillators, metachronal waves.
- **Knots.** Round a local cycle of cells the faces multiply to a matrix; a hyperbolic class is a modular knot whose linking number
  with the trefoil (Ghys) is its hand: a memory no local smoothing unties.
- **Interior transport.** Anisotropy, tension and elasticity on the paths between interior vertices, so the wave crosses more than
  the one depth chain; the card's launch timing as part of the medium's dynamics; coarse-graining as renormalization with no cap.
- **Fusion that keeps nesting.** The glue above breaks the chain of nested contexts the wave runs down (README). Pruning a vertex
  into its suffix parent where they agree keeps it.

## The ring step, retired

From December 6 to 9 the machine was a ring step in six lines (land, come, meet, go on, wear, reach), with ten experiments
derived first; it is whole at [`afa50c33`](https://github.com/brandonrdug/holonics/tree/afa50c33) with its page. On the first
megabyte of the books it named the next symbol 46 times in a hundred; its plain twin was a context tree grown a symbol a
recurrence. Beside it stood a Witten-Bell suffix trie (`programs/machine.c`, 4.7 million cells at 1 MB, writes copied 26 to 43
symbols at a time). Both left `main` on December 9 for the medium above.
