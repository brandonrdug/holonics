# Concepts, and the medium built from them

This page tracks Holonics' concepts and states the one machine built from them, the medium in [`src/simplex`](../src/simplex/simplex.h).
Each built part is written as its state and its equation, beside its nearest classical method; the concepts not yet in the machine
are listed after it. The state of the work and its measurements are in the [README](../README.md); the library is laid out in
[the network guide](NETWORK.md).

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

**The wave.** A pulse W = 2^32 enters the deepest active vertex. Vertex i is a junction: of the W_i that reaches it, it holds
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
[durations of competing choices](#preservation-in-a-saved-learner) and returns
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
[ordered receiver](#what-survives-a-cut) projects continuations witnessed at
distinct historical places through that same spelling tree.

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

## Contacts, clocks and the second reader

The original laboratory in `codex/transport` asks which distinctions survive a change of receiver.
See the [reference calculations](../reference/transport.py) and the Lean modules in `lean/HolonicsResearch/HNN`.
The saved learner now uses a specific composition of these mechanisms, described below.

**An ordered contact** ([`src/transport`](../src/transport/transport.h), `OrderedContact`). A reception is a vector of integer
increments x_t; a path of them is kept as X = Σ x_t and A = Σ_{s<t} x_s ∧ x_t, with (u ∧ v)ᵢⱼ = uᵢvⱼ − uⱼvᵢ and the join
(X,A)·(Y,B) = (X+Y, A+B+X∧Y): the antisymmetric second level of a path signature, doubled. A path and its negated reverse cancel;
reversing the order flips the area. For any a and b, abba and baab have the same X and A after any common continuation; one cut
separates them. Give one occurrence a coordinate u of its own: its row of A is the sum after it less the sum before, so a census after
it survives whole and is read by two running sums. *Twin:* path signatures; a kernel perceptron.

**The second reader.** Over a turn's grid, its contrast Z = TDx − T·rows − D·columns + total (whose kernel is a level in time plus a
channel's offset) and its areas, a polynomial kernel of contacts; each heard path leaves one balanced correction, the least integer
that closes its margin on re-presentation (a kernel passive-aggressive update). [Comparisons](../src/transport/comparison.c) keep a
covector for each pair of names, n·eᵢⱼ = sᵢ − sⱼ + cᵢⱼ with the cycle part orthogonal to every gradient (`Comparison`). In the holarchy
(`compare`) it reads the turn beside the figures and takes a share of the wave where the two disagree, earned by which was right when
one was: (wins+1)/(wins+losses+2); `frontier` also gives it the support of the unfounded figure and the silent ones.

**What earns its place** (`Preservation`). A candidate distinction (a cut across time, or two receivers for two populations) is kept
from one budget while it pays and given back when it stops; every decision at a step precedes credit for that step.

**A change of instrument** ([`relation.h`](../src/transport/relation.h)). From paired readings of two linear instruments, which
comparisons survive: the directions K = {x | (0,x) in the span} are what the second cannot see; the common reading is solved in
integers and a delay is chosen where no rank is lost.

**Exposure** ([`exposure.c`](../src/holarchy/exposure.c), `Exposure`). A tree of supplied fields at a boundary; a node with h hits in
n crossings offers (h+1)/(n+2) of U = 65,536 parts. A challenger's evidence V = m·2^e/U is multiplied by q/p at each crossing (its rate
over the incumbent's for what came), restarted when it falls below one, and takes over at e ≥ 2·bitlength(t): an online
likelihood-ratio test with restart and a universal code for its start (a start j charged 1/(j(j+1))), so p·V′(yes) + (U−p)·V′(no) ≤
U·V. The mends built on it: `earned` prices a nominated letter by such an account (`field`: by kind of nomination, depth, support,
bracket, last letter and neighbour); `anchor` counts the time since an occurrence two stretches share instead of a position, so a
clause put in front moves nothing (`review`: an upper proposal earns a change to a lower rate); `meter` puts the same clock at the
entrance to the band (the width of the time outside, the symbol before the cue, the cue); `eligible` lets no figure nothing has
followed set the names' common scale.

**Spending one budget** ([`number`](../src/number/number.h), `Apportion`). A budget B dealt by weights x over a total D from phase r:
r + B·x = D·q + r′, 0 ≤ r′ < D. A whole partition spends B exactly; merged epochs pay the same; the prefix discrepancy stays below one
unit; refining by b gives b·q + ⌊b·r′/D⌋, the residual being what the next scale sees.

**An earlier choice** (`anchor`, `interval`, `prior`, `remember`). Which earlier fields may govern a return: up to two, with a local
interval and the nearer stretch, answer every agreement and opposition of a convention taught only by example. It waits: no setting
yet wins all of its own controls, and its reach back ends at 64 lines.

## Preservation in a saved learner

An observation can pay for a distinction at one scale and leave it unresolved at another. The [instance](../src/athena/athena.c)
keeps the observation, the occasion on which it was available, and the evidence for using it. Following a proposed continuation
changes the current configuration. Only an independent return can improve the record of that forecast.

**One image of the counts.** The processor can stand in for the card. In a
read-only question the figure cells of that stand-in already occupy host
memory. The [mixture](../src/ring/ring.c) borrows those addresses for the
duration of the read. Only the stand-in owns and releases the memory.
Separate hardware still needs its own image. The packed state records each
occupied cell once in either case.

**Which time scale has a name?** The [rings](../src/ring/ring.c) see a succession of levels bounded by symbols outside the band.
They learn the inner periods by a saving in description length. Separately they measure the lengths of complete runs. The shortest
observed length is evidence for a complete turn when it divides all observed lengths and has recurred more often than the bit
length of the number of runs. This can decide whether an already paying period extends the figure or belongs above it. The
common divisor alone cannot introduce a period. The sensory encoding, including the number of levels, is supplied.

Consider a figure that has accepted N turns. Of these, B began at a boundary of the kind now observed and A ended at the
proposed symbol. The unknown number that did both lies in the exact interval

$$
\max(0,A+B-N) \leq x \leq \min(A,B).
$$

Both endpoints and every intermediate count are attainable. The four cells of a joint table are x, A−x, B−x and N−A−B+x.
Summing the lower bounds over figures preserves at least as much evidence as forgetting the figures before computing the
bound. See [the proof](../lean/HolonicsResearch/HNN/Comparison.lean) and [the reader](../src/transport/hearing.c).
This matters when several turns make up a recording. The mark after the last turn can have a large exit count and still
have no certified instance of naming one complete turn. Zero here means the marginals leave the joint event unproved.

The second reader learns all incident comparisons. To vote, it groups turns by the number of distinct levels observed. A name
links to such a group when its positive count there, squared, covers its own
count over all groups. Another name can add observations without erasing
this membership. Connected groups with competing names share evidence.
A group too small to have rivals borrows from the nearest contested groups in this count. Where at least two candidates
have certified exits, the vote uses their induced graph. A blind trial with the leading name withheld tests the figures
and comparisons before the observed exit arrives. The figures can retain their supported part of the wave while the
second reader receives the part with no evidence of a name.

When the recorded supported comparisons favour the second reader and its overall record does not win, a
disagreement can be checked against the uncertainty of the origin. Move the centre of mass to the centre of the
grid, then pool comparisons over horizontal, vertical and rectangular families of displacements from the original
frame. Use dyadic radii through the half width of a coarse cell and exclude shifts which lose a nonzero observation.
The proposed name has to win in the centred frame and in all three pools at every radius. Restore the exact
observation before learning. Translated copies contribute no observations or credit.

**Who controls the interior?** A counter can change the probability of entering the band. All its levels receive the same
factor, the sum of their conditional shares divided by the sum of their ground shares. Thus a counter that learned a
delimiter from text leaves the odds between intensities to the figure. At a first cue, with no observed preceding interval,
the entrance clock uses the marginal rate after that cue.

**When a prerequisite arrives late.** A placed reading can establish a scale after the whole lesson needing that scale has
passed. Each pair already retains distinct passages. On first obtaining numerals, its dependent product readings can
evaluate these passages once. No other organ hears them again. A try with an empty argument cannot claim a transformation.
Other lexical readings keep their own next-symbol receipts by the width of the emitted prefix. A surplus of correct
predictions beyond the bit length of the number of trials permits an odds adjustment. The context can still take another path.

**The scale and its spelling.** Two observations can share the same places and use different marks at their boundaries.
The [step reader](../src/ring/ring.c) discovers a place scale among the observed symbols. Its common frame is the prefix
shared by labels ending in a symbol of that scale, up to the first digit. A new spelling can leave the frame empty even
while the scale and the correct value stay intact. At a speaking place, suppose the answer consists of digits and the
receiver has already provided a frame. Accept it when its symbols lie outside the scale, the same frame ends the input
before the reveal, and at least two distinct digit strings have occurred both with that frame and without it. The rest
of the supplied prefix must match the computed answer. This rule recognises a boundary by recurrence. It can be wrong
about the meaning of a repeated mark. It never assigns a value to a new kind of digit.

**Which answers can reach the history?** Each equation has a pivot $i$ of coefficient one. Acting on $x$ by a row
$r$ subtracts $x_i r$. Let $L$ be the columns in which a proposed label can contribute. Start with $A=L$
and visit the rows in elimination order. When $i\in A$, include the nonzero columns of $r$ in $A$. A bit
per reached history column suffices, as every label column already belongs to the set.

Write $P$ for the composition of the row operations. For every label $y$, the support of $P(y)$ lies in the
final set $A$. Indeed a row with unreached pivot has zero multiplier, and the other rows can introduce only the
coordinates just admitted. If the reduced history $x$ has a nonzero entry outside $A$, then
$P(x+y)=x+P(y)$ still has it. This excludes the entire family of labels, including combinations never previously
observed. The converse can fail through cancellation. [ExitSupport](../lean/HolonicsResearch/HNN/ExitSupport.lean)
proves the support bound, additivity, the pivot condition and idempotence. The C check applies to linear completion.
The reading of a number from an established scale has its own route.

There are three different lifetimes here. A spelling used as an address remains live while a learned class refers
to it, even after its last occurrence has left the active sequence. Two equal equation rows can occupy one physical
array as long as the columns keep their meanings. The predictions and histories of the readings that use them remain
separate. A query needs only established readings. It can discard unadmitted candidates on load, keeping the old
addresses for earlier answers. A lesson and an adaptive test require the complete state.

**Withdrawing an observation.** A review can ask whether the previously heard equations would admit a different
label with one observation removed. Where that observation makes an independent contribution, its coefficient is
well defined on the span. If $f$ reads that coefficient, use any $u$ with $f(u)\ne0$ to project
$x\mapsto x-f(x)u/f(u)$. The remaining rows lie in the kernel. The eliminated direction can be exchanged
when a pivot moves. [Removal](../lean/HolonicsResearch/HNN/Removal.lean) states the identities. A dependence
with a nonzero coefficient at the removed observation invalidates this argument. The implementation keeps track
of which removals satisfy the independence condition.

**Speaking and remembering.** A bit per register records whether any of the spelling was composed in this passage. Such an
occurrence remains part of the context. It cannot independently authorise a direct loan of the same spelling. A separate
occurrence in the prompt retains its own authority. The class held above the letters spends its bag as units complete.
Writing a further stretch cannot renew the supply. An external observation can. For a ratio x above one, the factor
offered to the letters is 2x/(1+x). Below one the factor is (1+x)/2. These factors are reciprocals on exchanging the
two positive rates, before rounding. The held class can neither veto a letter nor more than double its weight.

**Returning a name.** At the transition to writing, [recurrence](../src/holarchy/recurrence.c) reads the retained
sequences separately at each place. A separator keeps its spelling. Each other unit is represented by the distance to
its next equal unit inside the prefix, or zero if there is none. The equality pattern survives any injective change
of names. A link to the answer itself is masked. The distance from the answer back to an equal unit is the outcome
whose recurrence is counted. The index can be rebuilt from a saved hold.

A unique leading distance must beat the uniform share over positions in the matching suffix. A longer match can
object to a shorter one. With m occurrences of the longer context of length j, it objects when the candidate has
fewer hits than m/j by more than the bit length of m. The remaining return is priced by its share among the observed
returns. Neither criterion proves a grammatical rule. In particular the price is conditional on a return occurring.

**What the writer can actually choose.** For an octet alphabet let W be the
number of places around the circle, k the number of live ports and f the
incoming flows. A port with width fᵢ is open for phases 0 through fᵢ−1.
Two distinct live alternatives can be compared while either remains open.
The union of their intervals therefore has width max(fᵢ,fⱼ). With at least
two live choices, the duration and initial drive at each port are

$$
V_i=\sum_{j\ne i,\ f_j>0}\max(f_i,f_j),\qquad d_i=f_i V_i.
$$

A sole live port receives the circle. This is one backward step on the graph
of alternatives with terminal value one. Its edges compare rivals at a single
instant. An edge does not predict which symbol follows another in a sentence.
The [proofs](../lean/HolonicsResearch/HNN/FiniteHorizon.lean) give the bounds
on the odds before rounding. For fᵢ ≥ fⱼ > 0,

$$
\frac{f_i}{f_j}\leq\frac{d_i}{d_j}\leq
\left(\frac{f_i}{f_j}\right)^2.
$$

Two alternatives keep their original odds. Changing the common unit of
measurement preserves the ratios. Refining the alphabet can change them.
Two equal widths 2 and 2 tie, while splitting the second into 1 and 1 gives
the first 8 and the other two 6 together. The [writer](../src/simplex/simplex.c)
sorts the live ports by width. The duration is the sum of the widths before
a port plus its own width times the number of ports after it. A tie can be
placed in either order. The divisions still visit ports in their original order.

Reserve one place at every live port. Divide the remaining W−k places in
proportion to the drives, carrying the remainder between successive ports. Redistribute only
the sensory band's aggregate of these shares in proportion to its original flows. Add the reserved places. Both
divisions end with zero remainder, the result sums to W and the positive support is unchanged. When the writer
supplies its own entrance cue before its first turn, the finer entrance rate is bounded by the observed phase rate.
The saved clock keeps separate bits for having crossed a turn and having composed the latest cue.

The panel records the current flow and the final interval before forcing a reference letter. Past forced letters
spend the same counts as generated letters. The arrival receives no teaching credit. For the separate price
comparison the observer gives each of the 256 octets one place and scales the original mass by (W−256)/W.
Raw zero counts remain visible. Ordinary hearing prices retain their historical zero charge of 33 bits.

**Factoring an absence.** Let G be the number of units in complete stretches, N the class size in units, g the ground count
of a path symbol, and c its local count. The [Hold](../src/hold/hold.c) stores the ordered pair

$$
(cG+g,\;(N+1)g).
$$

When c is zero, g can be shared across classes. One membership bit distinguishes a symbol on this path with no local
occurrence from a symbol outside the path, which receives the pooled rate. The ordered ground table and the positive
entries reconstruct both original numbers before either logarithm is taken. Cancelling g first would preserve the real
quotient but could change a low place when the two logarithms are evaluated separately. The factored representation is
used only when its storage estimate is smaller. The ordinary and factored forms share the same ordered iterator.

The [class identities](../lean/HolonicsResearch/HNN/Exposure.lean) give two useful checks. Over any pool of symbols,
forming the pair from aggregate counts gives the same pair as adding the individual numerators and denominators. Over
the entire alphabet the numerators sum to (N+1)G. A receiver quoting positive counts a and b with a > b offers a gain
above unity of (a−b)/(a+b). In U parts, its whole-number gain and its remainder still reconstruct U(a−b) exactly. The
normalisation is the same difference over sum that occurs at an impedance boundary.

## What survives a cut

A recorded occurrence has a past and a possible continuation. Put a distinction available
in the past on each row and an event observed later on each column. Write M for their counts,
r and c for the two marginals and Z for the total. The integer difference from independence is

$$
D_{ij}=Z M_{ij}-r_i c_j
      =\sum_{k,l}(M_{ij}M_{kl}-M_{il}M_{kj}).
$$

Each summand is the ordered area of two columns. The sum on every row and column vanishes.
On the bipartite graph with no faces, D is a circulation orthogonal to every potential difference.
Filling the rectangles changes which circulations are harmonic. The choice of faces is part of
the model. A topical identity cannot be inferred from the existence of a cycle alone.

Pooling rows or columns adds their currents exactly. A coarse receiver can see zero because
two finer currents have opposite signs. For example, in the circular word 0011 every adjacent
binary pair occurs once. The bit two steps back nevertheless determines the next bit. Equal
marginals and zero current certify uniformity at the tested resolution. They give no certificate
at every block length. No assumption about the digits of a transcendental number enters the test.

There is an exact limiting statement. In a fixed digit alphabet, let Cₙ count a word
over its first n possible starts, allowing overlaps. Let C′ₙ count the same number of
starts one tick later. The [normality criterion](../lean/HolonicsResearch/HNN/NormalPhases.lean)
says that the stream is normal precisely when its single digits have uniform limiting
frequencies and, for every digit a and every finite word w,

$$
\frac{n C_n(aw)-C_n(a)C'_n(w)}{n^2}\longrightarrow 0.
$$

The numerator is the integer current at the cut after a. Moving the right marginal
by one tick exchanges two endpoints and changes a count by at most one. This gives
the induction from a single digit to every word. It also explains why the finite
machine must retain the phase that disappears from the limit.

**What does a change of clock preserve?** Fix a rule that reads
$r+1$ consecutive letters from an alphabet of size $a$ and issues one
of $b$ letters at the last tick. Slide it one tick each time. A word
of $k$ outputs has $k+r$ input places, since consecutive readings
share $r$ places. Let $L(w)$ count the fillings of those places that
produce $w$. On a normal input its limiting frequency is
$L(w)/a^{r+k}$. The output is normal precisely when

$$
 L(w)b^k = a^{r+k}
$$

for every word through length $D=a^r$. This **finite** test assumes the
whole rule and normality of the input. It cannot establish normality by
inspecting a finite recording.

To see the bound, distribute weights over the D possible initial
contexts. Each output letter advances those weights linearly by summing
over compatible transitions. Each continuation asks for a total, hence
one linear functional on the weights. The empty continuation already
asks a nonzero question. If a whole generation of questions adds no
dimension, prefixing another letter preserves that span. Thus words of
length less than D span every question. For each letter $c$, test
$bL(cw)-aL(w)$ against these questions. Vanishing extends to every
length by linearity. This is the [weighted automata argument](https://www.cs.ox.ac.uk/james.worrell/fossacs12-journal.pdf#page=5)
applied to [the imbalance at an overlapping cut](../lean/HolonicsResearch/HNN/WindowTest.lean).

Such a rule exists **exactly when $b$ divides $a$**. Reduce $b/a$ to
$m/n$. At length D the equation requires $m^D$ to divide D, forcing
$m=1$. Conversely a projection with equal fibres suffices. For example
two consecutive base-six digits give four equiprobable pairs of parities.
No one-letter-per-tick rule with any fixed overlap can give normal
base-four output from normal base-six input. Grouping ticks changes
the question. The same test applies to the alphabet sizes of the groups
if the input groups are normal in that alphabet.

A melody gives a different result. In any finite additive group a
normal succession of notes gives **normal successive intervals**.
The first note and the intervals determine the entire passage. Even
the simultaneous pairs of note and outgoing interval have uniform
frequencies. The next note is forced, so the pair stream fails at
length two for every nontrivial group. [Sliding](../lean/HolonicsResearch/HNN/Sliding.lean)
proves this for any rule bijective in the next letter given the present
one. Uniformity of simultaneous voices and freedom of their next
joint movement are distinct observations.

There is a finite model of friction here. Mix k parts of the observed paths with b parts that
independently reconnect the two sides. The new count table is kZM + brcᵀ. Its marginals change
by the same factor (k+b)Z. Its current per squared mass is k/(k+b) of the previous one for
positive mass and nonnegative parts with positive sum. The [current identities](../lean/HolonicsResearch/HNN/CrossingCurrent.lean)
clear the denominators before doing any subtraction.

**Which part can go through the middle?** In a record of three observations X, Y, T,
let $M_y$ count the outside pair X, T when Y is y. Write $s_y$ for the
mass at y. Use just the observed middle values. Choose a common multiple d of
their masses and set $w_y=d/s_y$. The same three observations define three
two-way tables, each with total mass Z. Their currents obey the exact identity

$$
d Z D_{XT}(i,j) =
\sum_y w_y \left[ D_{XY}(i,y)D_{YT}(y,j) + Z^2 D(M_y)_{ij} \right].
$$

The first term follows two measured links. The second measures what knowing the
earlier observation still contributes once the middle is given. If the first
term vanishes at each y and the outside current is nonzero, some middle value
must hide a finer distinction. In 0011 the middle bit transmits nothing by
itself. Each of its two values leaves the earlier bit decisive. This is a
[test of the projection](../lean/HolonicsResearch/HNN/CrossingCurrent.lean)
on observed triples. A difference between two completions of the record can
still depend on an unobserved event.

**How many directions must cross?** Over a field in which Z is nonzero, the range of M splits
into the line through r and the range of D. Consequently

$$
\operatorname{rank}(M)=1+\operatorname{rank}(D).
$$

An exact linear factorization through a shared index needs at least that many values.
This is a finite, single-cut calculation. OpenAI's [Arithmetic tensor geometry](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/README.md)
prices shared indices over planar sites and allows asymptotic approximation with two kinds of error.
The [simultaneous comparison](https://github.com/openai/math/blob/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/README.md)
also accounts for the cost of changing coordinates. A local minor alone carries none of those
geometric costs. Even the encoding of an outcome matters. Replacing an indicator x by 1−2x
uses the constant channel as well as x. An invertible linear change on the two original site
spaces would preserve rank.

What if Z vanishes in the chosen field? Take any surviving entry $M_{ab}$.
The table $M_{ab}M_{ij}-M_{ib}M_{aj}$ has rank exactly one less than M.
For three labels, take every transition between different labels once. Modulo two,
every row and column sum is zero and the current defined by total mass is silent.
The minor on the first two labels is still a unit.

The [three-site calculation](../lean/HolonicsResearch/HNN/ResidualRank.lean)
uses a triangle whose edges share labels from alphabets P, Q and R. Each site
assigns a field element to its own output and the labels on its two edges.
Multiply the three assignments and sum over the edge labels. Ask the other two
sites for a common output and form the response matrix of the remaining site.
Its rank is at most the product of the sizes of its two adjacent alphabets.
Multiplying the three bounds charges each edge twice. In particular, if the
joint table is one for three equal outputs and zero otherwise, each response
is the identity. Sharing n bits this way requires at least 3n/2 bits across the
three edges in total. This covers one exact contraction on the unit triangle.
It also gives a bound from the three residual ranks with a separate visible
pivot at each site. A sum of contractions or either approximation error in the
preprint needs a further argument.

The [finite rank and pairing results](../lean/HolonicsResearch/HNN/ResidualRank.lean) apply to any
linear receiver with a reference vector e visible to a measurement l. One can remove the direction
of f(e) by taking l(f(e))f(x) − l(f(x))f(e). For a table of pairings with nonzero pivot a,
row B, column C and remaining square block M of size n, the condensed entries are aM−CB.
Multiplying their determinant by a gives aⁿ times the original determinant. This is useful when
accounting for a known period or a supplied height pairing. A [primitive Hodge source](../lean/HolonicsResearch/Hodge/HodgeFinitePrimitiveRank.lean)
still needs an actual cycle and a compatible class map. A regulator calculation still needs
the points and their heights. The [adelic comparison for Hodge filtrations](https://github.com/openai/math/blob/main/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/README.md)
and the [BSD result for low Selmer corank](https://github.com/openai/math/blob/main/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/README.md)
have additional hypotheses and conclusions outside these finite identities.

**Which distinction was needed?** In recorded data, every pair with different outcomes must be
separated by at least one retained cue if a deterministic explanation is to fit. A cue belongs
to every sufficient set exactly when some such pair agrees everywhere else. If two cues were always
equal, observations alone cannot decide which one a future change will follow. The [withdrawal proof](../lean/HolonicsResearch/HNN/WitnessSupport.lean)
also gives a different guarantee for the receiver's own monotone tests. Withdrawing dispensable
cues once in any fixed order leaves a sufficient set with no dispensable member. Different orders
can give different answers. Whether that choice helps on a later observation is an experimental question.

**How many witnesses could disappear?** A different kind of withdrawal tests
the strength of a reading once the cues have selected its observations. The
reference offers f out of F. Across the selected places the offer is V out
of N. Place s contributes xₛ to V and yₛ to N, with 0 ≤ xₛ ≤ yₛ. Keep the
sum of squares D of the xₛ, grouping repeated visits by place before squaring.
When Δ = FV − fN is positive, deleting s reduces this margin by
Fxₛ − fyₛ, at most (F−f)xₛ. By Cauchy–Schwarz the loss from any k places
is at most (F−f)√(kD). Thus the following count is a certificate

$$
R=\left\lfloor\frac{\Delta^2-1}{(F-f)^2 D}\right\rfloor.
$$

Use zero if the margin or the denominator is nonpositive. The subtraction
before division excludes equality. The remaining share after deleting any
set of at most R places still exceeds the reference when the original margin
was positive. Removing a place takes out its denominator too. There is no
requirement that the deleted places be selected in advance.

Changing the units on either side leaves R unchanged. For n equally funded
unanimous places and f < F it is exactly n−1. With two votes for and one
against, the share survives one loss against a reference of two fifths, but
R is zero. The [proof](../lean/HolonicsResearch/HNN/WithdrawalRadius.lean)
also gives a conservative budget min(V²−D, RD) measured in pairs. It scales
with the square of the historical unit. This tests preservation under
deletion from the record, with no assumption of independent sampling.

**A boundary in the future.** Given nonnegative transition counts W and terminal values v,
the recursion V₀ = v, Vₙ₊₁(i) = Σⱼ Wᵢⱼ Vₙ(j) gives an exact budget at each remaining horizon.
Normalizing the terms by that budget cancels all intermediate values along a path with positive
budgets. In the [stationary special case](../lean/HolonicsResearch/HNN/FiniteHorizon.lean)
Vₙ = λⁿv. A loop cancels the endpoint ratios while retaining the growth factor for its length.
The writer below uses observed finite continuations. It needs no stationary eigenvector.

**A return from an interval.** The [Hold](../src/hold/crossing.c) indexes where its retained
units occurred, stopping before the question. Consider the last learned separator at the
question boundary. Its occurrences are candidate crossings. A unit named f times in S
complete spans, with 0 < f < S, pays the binary width of ⌊S/f⌋ once if it occurs in the
question and in the span before a candidate. This is an address price. Correlated cues
need not provide that many independent bits.

The [bit planes](../src/planes/planes.h) add these widths and compare them against the
width of the number of candidate crossings. A block has as many lanes as a machine word
has bits. The work grows with the number of blocks, cues and occupied binary places.
At each place the strongest paid crossing wins. Ties favor the shorter reach left after
withdrawing dispensable cues from the distant end. Among remaining ties the earlier site
wins. Only then does the receiver check order. Read the matched cues newest first, once
each, assigning cue i weight w and weighted question rank wi. The [ordered contact](../src/transport/transport.c)
of these columns sums wᵢwⱼ(j−i) over ordered pairs in the earlier passage. Reversing
their order reverses the sign. A positive sum admits the passage. Individual pairs can
disagree. No following unit participates in this selection.

Every ordered cue pair witnessed in the same direction now has a single budget, initially
the number of admitted places. Divide it among those places that exhibit that pair. Count
each cue only at its latest occurrence. Thus a pair repeated in a thousand places costs the
same as a pair confined to two. Each place holds the sum of its shares. If the total is
too large to square in a register, assign one unit to each participant and apportion the
rest of a half register in proportion to the original holdings, carrying the remainders.

Each admitted place compares the response so far to the units after its cut. It offers
the next unit at its longest suffix match, preferring the earliest on a tie. Matching
back to the cut earns the cut itself. The deepest match repeated for the same continuation
in two places sets the depth for this step. All proposals at least that deep participate.
Every participating cursor advances past the occurrence it used. Its next search has one
span of room ahead, so a reliable sequence can continue past the original horizon.
The cursors can be reconstructed by replay from the saved prefix. Free writing never adds
an occurrence to this index.

The same places also measure a slower change. From the cut take one span of
successive transitions or the rest of that place, whichever ends first. One
transition contributes a spelling and the first letter of its actual successor.
This gives a tree of counts through each prefix. The initial cut itself can
therefore lead to a first letter, and a complete spelling can go on through the
next unit. The tree is rebuilt on demand from the saved histories. The current
response does not update it. If the total weight would outgrow half a span,
first apportion that much room over the transitions in their original order.

The [holarchy](../src/holarchy/holarchy.c) projects these units through the spelling tree.
At a complete spelling it looks at how the following unit began in the same place.
An active return address in the present passage can reserve the decision. When
a nominated unit has just been followed in full, this protection lasts through
the decision at its end. A mismatch releases it at once. The lower context still
chooses whether to close. Thus the ability to extend an old spelling does not
itself imply that the present name should continue. The entrance
clock and figures govern another distinction. Repeated historical turns after a digit
can support the shape of a drawing. They provide no evidence that a digit she just
wrote was a request for a drawing. Each interval in the sensory band therefore keeps
the width it had before the historical passages were consulted.

Work on the remaining ports alone. Let vᵢ be the sum of the weights w of the places
proposing letter i. Write bᵢ for the interval already issued to this port and B
for the total of these intervals.
Of the N² ordered pairs of units of weight, where N = Σvᵢ, the mass agreeing at a live
letter is aᵢ = vᵢ² − Σw², summing over those places. With unit weights this reduces to
vᵢ(vᵢ−1). Set aᵢ = 0 for a silent port and let A = Σaᵢ. Different places can have
correlated contents. Even a heavily funded place cannot serve as its own second witness.

When A > 0, the [writer](../src/simplex/simplex.c) reserves one interval at each
of the k live ports in this part of the alphabet. If B = k it keeps the first
decision. Otherwise distribute the other B−k intervals by the numerators

$$
  (B-k)a_i + (N^2-A)\big(b_i-\mathbf{1}_{b_i>0}\big).
$$

Divide by N², with the remainder handed to the next port. All disagreement
and every self-pair preserve the previously issued spare proportions.
The [budget and support proofs](../lean/HolonicsResearch/HNN/DistinctReturns.lean)
give total numerator (B−k)N², zero final remainder and exactly the original support.
They include the more general case of a prior on a different scale.
The [phase account](../lean/HolonicsResearch/HNN/Apportion.lean) explains why independent
rounding at every port loses this guarantee. The conditional change before rounding is a
minor comparing the agreeing population with the unreserved lower flow.

Apply this division first to the local tree and then to the moving suffix.
A passage's repeated moves on one edge belong to the same place. Each time w
is added to its previous weight t on that edge, the diagonal grows by w(2t+w).
Thus a single place repeating its move cannot corroborate itself. Only the
unspent fraction of the suffix decision passes to the local one. Both readings
use the same observations and can be correlated. For any prefix of the exits,
write the two carried divisions as xd+h=b and yg+k=a+rx with h below d,
k below g and r at most g. Then

$$
y(gd) + kd + rh = ad + rb.
$$

The cumulative discrepancy from composing the unrounded shares is therefore
less than two intervals, independent of the size of the alphabet. At the last
exit both remainders vanish.

## Which distinctions survive an exchange

A place records two events, one earlier and one later. The same unit
appearing on both sides is one example. The events can also be different.
Let a count places with both, b earlier only, c later only, d neither,
$N=a+b+c+d$, $L=a+b$ and $R=a+c$. The current is

$$
g=Na-LR=ad-bc.
$$

Exchanging the later observations of two places keeps both margins. It can
decrease a by one, increase it by one or leave it unchanged. The current
therefore moves in steps of N. Its residue modulo N is fixed. If $g>0$,
the exact number of arbitrary exchanges it can survive while staying
positive is

$$
k=\left\lfloor\frac{g-1}{N}\right\rfloor
  = a-\left\lfloor\frac{LR}{N}\right\rfloor-1.
$$

There are enough places with both and with neither for $k+1$ disjoint
adverse exchanges. This last assertion needs the freedom to exchange any
two places. Inside separate groups, the greatest possible decrease of a
is instead $\sum_i\min(a_i,d_i)$. For instance, insisting that a request
can only replace one of the same byte length can make it impossible for
any permitted control to erase an association. [Exchange](../lean/HolonicsResearch/HNN/Exchange.lean)
proves both sharp bounds.

**How much should survive?** Consider a positive adjustment to the
marginal forecast $R/N$ for the later event when the earlier one occurred.
Measure the adjustment x in units of $1/(LN)$, with L positive. After
multiplying the improvement in mean squared error on those L observations
by $(LN)^2$, it is $2gx-x^2$. An exchange can lower g by N. The best
worst-case nonnegative adjustment is exactly

$$
x_*=\max(0,N(a-1)-LR).
$$

It earns at least $x_*^2$ even after one exchange. For any other
nonnegative proposal x, some exchange, possibly an unchanged observation,
leaves at most $x_*^2-(x-x_*)^2$. The guarantee is empirical. It does
not identify a cause outside the observed population. Nor does its score
give the time of the next return.

When $k>0$, $x_* = Nk-(LR\bmod N)$. The integer number of exchanges
does not determine the amount to offer. To project onto H intervals,
divide $H(a-1)$ by L and $HR$ by N. Take the difference of the quotients
and borrow one when the first fractional part is smaller. Compare the
remainders by crossing their denominators. This gives exactly
$\lfloor Hx_* /(LN)\rfloor$ with two products of two counts apiece.

**Many labels.** Each trade of two partners is an outer product of
two endpoint differences. Over a field the change of current from m
such trades factors through m coordinates. Its rank is at most m.
If the total mass vanishes in that field, the entire change of current
vanishes. A different observation, such as a surviving anchored minor,
may still distinguish the arrangements. [Exchange geometry](../lean/HolonicsResearch/HNN/ExchangeGeometry.lean)
also treats the case of three positions, each allowed to keep its partner
or take the next one around a ring. The two complete assignments have
different currents. Every legal two-way trade leaves the table fixed.
The support contains a six-edge cycle and no nondegenerate rectangle.
The allowed interactions determine which circulations can be changed.

On a finite group of places a comparison with every translation of the
later events brings every earlier position across every later one exactly
once. The sum of their currents is zero, including the original alignment.
Rotations share observations and need not be independent samples.

### Withdrawing a conversation from a rotation

Each row i fixes a question's target reply. Column j supplies the
part of the context allowed to change. For example the preceding turn
can change while the final question stays fixed. On identical byte
intervals let $C_{ij}$ be the measured price. A permutation P of donors
has excess over the original assignment

$$
 A(P)=\sum_i (C_{i,P(i)}-C_{ii}).
$$

Adding $u_i+v_j$ to every cell leaves this excess unchanged. Each
target and each donor participates once. To remove i, let its
predecessor $p=P^{-1}(i)$ take its successor $s=P(i)$. Assign i
to itself, contributing zero. For the resulting permutation Q,

$$
 A(P)-A(Q)=C_{i,s}+C_{p,i}-C_{ii}-C_{p,s}.
$$

Thus all single withdrawals need only the one-step and two-step
alternatives. In a two-cycle the surviving partner returns to itself.
Deleting the two incident edges alone would leave $v_p-v_s$ in the
sum, even for a pure donor effect. The [proof](../lean/HolonicsResearch/HNN/ClosedComparison.lean)
also gives the converse on a complete table. If **every** permutation
has zero excess, the price is a sum of a row and a column price. Two
rotations cannot generally certify this. The [cycles measurement](../tools/athena_progress.py)
uses a common interval within each cycle, checks the actual donated
bytes and subtracts the two teaching histories before rounding.

### Which parts of a turn can meet?

At a parallel hearing of N bytes in M nonempty places, with line
adjustment off, the cuts are $e_j=\lfloor jN/M\rfloor$. For a request
of p bytes followed at m by a reply of q bytes, the last request byte
is at place $j=\lfloor(mM-1)/N\rfloor$. Only this place can contain
positions from both parts. It holds exactly

$$
  \min(p,m-e_j)\min(q,e_{j+1}-m)
$$

ordered pairs across the break. A break at the end of the place
scores zero. This is an opportunity to observe a relation. The
receiver still has to carry the earlier position to the later one.
Long turns can dominate the sum while losing the very start of the
question. Counters that hear the world in order have a different view.

Keep the order of each of two sources A and B. A path to (i,j)
has used i records of A and j of B. The offset is the sum of those
two prefix lengths. The last source identifies the previous row, so
one can exclude particular joins by remembering just this one extra
choice. Keep the largest area at each such state, breaking ties by
the fewest exchanges from the original order. When taking A, the
absolute difference between j and the old count of preceding B rows
counts its inversions exactly once. [Placement](../lean/HolonicsResearch/HNN/Placement.lean)
proves the local area, the score comparison and optimality of the
recurrence including unreachable states. [The C tool](../tools/athena_placement.c)
uses two bits per interior point for the return path and a row of scores.
It can alternatively keep the byte stream fixed and interleave just
the two lengths of the places. This preserves the count active at
each moment. Optimizing the two choices in sequence need not optimize
them jointly.

### The price of changing an order

Write $a_{ij}$ and $b_{ij}$ for the two edge rewards. The change on
putting B immediately before A in place of A before B is

$$
  c_{ij}=b_{ij}+a_{i,j+1}-a_{ij}-b_{i+1,j}.
$$

A vertex potential changes the price of every path with the same
ends equally. Subtract the price of all A steps followed by all B
steps to each vertex. The B edges then cost zero and each A edge
has score $f_i(j)=\sum_{t<j} c_{it}$. The equality of attainable
scores up to the endpoint difference holds even if some joins are
forbidden. The reference path need never be walked.

Let $x_i$ and $y_i$ count the B records preceding A record i in two
orders. These vectors are nondecreasing. The change in reward is
$\sum_i(f_i(y_i)-f_i(x_i))$. If each local loss must be paid in full,
the least total payment over adjacent exchanges with no excluded
joins is

$$
  \sum_i\left(\sum_{x_i\le t<y_i}(-c_{it})_+
                 +\sum_{y_i\le t<x_i}(c_{it})_+\right).
$$

Every route crosses those squares. Lower the earliest coordinate
still above the pointwise minimum, then reverse the corresponding
descent from the destination. These two walks pay exactly the bound.
With forbidden joins the lower bound survives but the walks may be
blocked. This counts accumulated losses. The largest deficit relative
to the initial score along a route is a separate quantity.
[Friction](../lean/HolonicsResearch/HNN/Friction.lean) proves the
minimum for bounded coordinates and characterizes zero payment. From
the initial count in either direction stop before the first strict
loss in that column. Within those intervals the same path calculation
gives the best score reachable without a single downhill exchange.

## Counting independent responses

OpenAI's December 19 [manuscript on the rank conjecture over the rationals](https://github.com/openai/math/blob/main/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/README.md)
reports an equality between algebraic rank and order of vanishing. The
general leading term is a further question. One idea in the
[dimension argument](https://github.com/openai/math/blob/main/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/build/main.tex#L1003-L1027)
is useful here. Measure the cost of changing two conditions together on
the **same** space. Shared changes reveal cross terms. A mean over separate
measurements can suggest directions that never coexist. The [formalization
guide](https://github.com/openai/math/blob/main/lean/docs/386.md) gives the
arithmetic scope. The following finite argument needs just the responses.

Let $F_{ie}$ be the change of observation i on exchange e. Define
$G=FF^{\mathsf T}$. The cost of varying observations i and j together,
measured by the sum of squared changes, differs from the sum of the individual
costs by $2G_{ij}$. This difference can be negative. Two separate experiments
with response columns $(1,1)$ and $(1,-1)$ have rank one each. Their mean
Gram matrix has rank two.

Assign a share to each observation and assign zero to a silent row.
For any simultaneous measurement

$$
  w_i=\frac{G_{ii}^2}{\sum_jG_{ij}^2},\qquad
  \sum_i w_i\le\operatorname{rank} F,\qquad
  (\operatorname{tr}G)^2\le \operatorname{rank} F\sum_{ij}G_{ij}^2 .
$$

To see the first bound, project the ith coordinate axis onto the span
of the rows of G. By Cauchy the squared length of this projection is at
least $w_i$. The sum of the squared lengths is the dimension itself.
Over the reals the Gram matrix and F have the same rank. Applying Cauchy
again gives the trace bound. Any number of identical nonzero responses
alone share exactly one direction between them. Mutually orthogonal
nonzero responses each have one. Rounding shares down preserves the bound.
[ResponseRank](../lean/HolonicsResearch/HNN/ResponseRank.lean) proves these
estimates. Even full rank cannot establish the utility of a prediction.

For a binary cue, let x and y record presence before and after the cut.
Exchanging the later observations at places a and b costs
$(x_a-x_b)(y_a-y_b)$ joint hits. For two cues there are four bits at each
place. The product of their changes is zero unless all four bits differ
between the places. Count places by their four bits, multiply each count
by that of its complement and give the product the sign of the four
differences. Taking only signatures where the first later bit is clear
counts each contributing pair once. Thus the full inner product can be
obtained from sixteen counts without building the quadratic list of pairs.
For restricted exchanges form these counts inside each allowed group.

**Spending a return.** The experimental [hold](../src/hold/crossing.c)
reads two successive occurrences of the separator that ends a question
and the units between them. It uses the rarest unit of this section to
find the first match with observations on both sides at each retained
place. Only an earlier part of the question can nominate a cue. Units of
the section itself are excluded. On each side take up to a span, stopping
at the edge of that place. One bit records presence on each side.
Repeated appearances within the same side count once. With unequal
lengths the event is presence in the available part of the span.

Let H be the number of units heard. For a cue take the projected increment
$\lfloor Hx_* /(LN)\rfloor$ derived above. At this resolution keep only
positive increments. Read their responses to the same set of exchanges.
Let $P_i = \sum_j G_{ij}^2$. The capacity of this direction is
$\lfloor H G_{ii}^2/P_i\rfloor$ places. The issued amount for a cue with
positive demand and nonzero pressure is

$$
  u_i = \min\left(
    \left\lfloor\frac{H x_*}{L N}\right\rfloor,
    \left\lfloor\frac{H G_{ii}^2}{P_i}\right\rfloor\right).
$$

A small demand that already fits pays no second discount. For example,
two identical responses each have room for half an occurrence. When
each has earned a quarter, the two quarters fit. When each has earned
three quarters, each receives half. The sum of the grants is bounded by
H times the response rank.

[The finite allocation proof](../lean/HolonicsResearch/HNN/Exchange.lean)
gives a second reason for this choice. On the scale of H places put
$z=u_i LN$. After an exchange with current g the rescaled score improvement
is $2Hgz-z^2$. If the demand is positive, every such current is at least
$x_*$. For any smaller feasible amount with scaled value y, the difference
in score is $(z-y)(2Hg-z-y)$, which is nonnegative. Thus the largest
amount fitting both measurements is optimal **among allocations that do
not overshoot either one**. A zero demand admits only zero.

The [calculation](../src/hold/crossing.c)
uses two planes of bits per cue and place, complement counts and a
[Count](../src/number/number.h) for the final products and division.
It needs no list of exchanged messages.

Before the first letter the [holarchy](../src/holarchy/holarchy.c) adds
each remaining lexical grant to the corresponding spelling in the held
class. Its first completion spends the entire addition. The usual class
then supplies its ordinary amount, including any earlier spending.
A unit absent from the class returns to the shared count. The existing
spelling sums and draw counts record the result across a save. The first
prompt and that class remain the only source of these additions until
another hearing. The rank bound controls how much can be added. The
conditional score guarantee concerns the presence estimate before
projection, sharing and subsequent spelling decisions. A grant says
nothing about whether a particular sentence will make sense.

## Completing a frame

A frame is a sequence of completed units followed by a cut. Keep the last
unit and cut fixed. In the retained past look for this ending at places
with enough earlier units and an observed successor. A place ends at its
own boundary. An already observed frame has no missing cell. Otherwise mark
each position for which a past frame differs there alone. Keep the frames
that agree everywhere else. The number of positions is learned. At least
two must vary, and each must have two different observed results when it
alone varies, each result at that input seen at separate places. A
contradictory result at the same input rules out the whole chart.

Give each varying position a separate alphabet. Its value marks one
coordinate there. Let $y$ be the concatenation of these indicators and
$e_i$ the indicator of a name in the alphabet of next units. Each
distinct cell contributes one $(y,e_i)$ to a rational span $R$. The loss
space $K$ comprises the $z$ for which $(0,z)\in R$. Compare the projected
names modulo $K$. The projections can have negative and fractional
coordinates. Compare them before rounding or releasing anything to a
port. Require all the names to remain distinct. If two input readings
that gave different names become identical after dropping a position,
then the smaller chart fails this test.

There are two questions to ask of a proposed name. Is it the only possible
one in the full relation? Is the pair still present after loss of evidence?
For the second, take the cells observed at more than one place and
intersect their spans after each single deletion. The [online basis
test](../src/transport/relation.c) computes this intersection. A pair in
it survives losing any whole place and any one cell at once. Uniqueness
descends from $R$ to every such surviving span. Projecting onto output
coordinate $i$ proves that at least two of the repeated cells must have
named $i$. A cell that belongs to the intersection can itself be tested
with its own answer removed. These are statements about a fixed frame
and available names. See [Completion](../lean/HolonicsResearch/HNN/Completion.lean).

The weight is the count of distinct repeated cells that pass this last
test. Their predictions share observations. The weight makes no assumption
of statistical independence. A proposal lasts through the spelling of
the first unit while the prefix agrees. The receiver also
records the unit following each tested name. Offer a common ending only
when the recorded successors agree, the current cut still makes it a
separator and more than one tested cell confirms it at separate places.
A missing successor at the edge of a record supplies no vote.

### One allowance for a spelling

The [ordinary agreement rule](../src/simplex/simplex.c) on t
unanimous observations leaves the fraction $1/t$ of self-pairs to
the lower reading. Apply that separately at each of n letters and
the guaranteed fraction of the free budget over the whole spelling
can fall to $(1-1/t)^n$. The observation was of a unit.

Give the one open case n possible positions for a first difference.
Of the tn positions, j have passed when the first j letters agree.
Use $d=tn-j$. Leave the sensory band alone and reserve one cell
per live text exit. If U cells are then free, of which O are on
other exits, let those exits keep $\lfloor O/d\rfloor$ in their
original proportions using carried division. Give the rest to
the named exit. Its free area a satisfies

$$
  da=(d-1)U+(U-O)+(O\bmod d).
$$

Since O is strictly less than the wave, capping d at the wave
changes no allocation. The lower fractions telescope. Even when
each letter has a different free budget, the volume of the cells
for the spelling satisfies

$$
   t\prod_{j<n}a_j \ \ge\ (t-1)\prod_{j<n} U_j.
$$

The bound concerns the product of available sets at the spelling
step. The actual carried remainder follows one path. A later
departure or loss of the live exit can change the path. For an
interval of width b in a wave W, the low digit r is inside **every**
contiguous placement of that interval exactly when
$W-b\le r<b$. Apply this last test afresh at every measured digit.
The [proof](../lean/HolonicsResearch/HNN/SpellingBudget.lean)
includes the prefix bound. A one-letter name and the separately
witnessed ending use the ordinary rule.

### Work required by the frame

The [search](../src/hold/crossing.c) uses one indexed marker at most
as frequent as one per learned span. The span bounds the distance to
the marker. The number of distinct input and output coordinates d
comes from all the places together. For k different input cells the
retained N units must cover $d^2\max(d,k)$. Test both d and k against
$\lfloor\lfloor N/d\rfloor/d\rfloor$ as the chart grows. Both can
only increase, so early refusal preserves every affordable frame.
[Completion](../lean/HolonicsResearch/HNN/Completion.lean) proves
the equivalence and monotonicity. This limits work in coordinates.
It does not bound the cost of a single operation on growing counts.
All scratch is discarded or rebuilt from the retained units when
a question is restored.

A sharp failure occurs on a rectangle whose outputs mark its two
diagonals. The sums of the input coordinates on the diagonals agree,
so twice the difference of the two output names is in $K$. Over the
rationals their difference is then in $K$ as well. A cyclic distinction
can disappear in this chart. The receiver declines the frame.

## Which joint evidence can earn a different choice?

An earlier crossing shows that two apparently ordinary voices can
determine a third. A stronger obstruction survives smooth weighting.
Take uniformly represented pairs $(a,b)$ from any finite group written
additively. The answer is $a+b$. Give each candidate $c$ an arbitrary
score of the form $u(a,c)+v(b,c)$. Multiply its uniform mass by the
exponential of that score, at any strength, and divide by the new
total. The **mean logarithmic price cannot improve**. This includes
every product of two strictly positive factors of the respective
pairs. A single score on the joint triple can improve it.

To see why, freeze a set of situations $s$, weights $w_s$, outcomes
$y_s$, baseline probabilities $p_s$ and offered scores $f_s$. Write

$$
R=\sum_s w_s\left(f_s(y_s)-\sum_x p_s(x) f_s(x)\right),\qquad
Z_s(t)=\sum_x p_s(x)\exp(t f_s(x)).
$$

The saving in nats is $G(t)=\sum_s w_s(t f_s(y_s)-\log Z_s(t))$.
On the live support, $G(0)=0$, $G'(0)=R$ and $G(t)\le tR$. Thus
some positive strength improves the price exactly when $R>0$.
On the group table, both $(a,a+b)$ and $(b,a+b)$ enumerate every
pair once. Each separate score contributes zero to $R$. On a jointly
normal stream the same obstruction holds in the limit even when the
two scoring functions and their strength depend arbitrarily on a
fixed window of **both** past voices. This uses the overlapping block
frequencies of [NormalPhases](../lean/HolonicsResearch/HNN/NormalPhases.lean).
It makes no assumption about the digits of any particular real number.

The obstruction extends to **any fixed finite memory**. The state
before the current pair may depend on the entire past. After scoring,
the transition may see both current cues. The two scores and the
temperature may be different in every state. On the group crossing
their mean saving per letter is eventually below every positive
allowance. Letting the first cue alter the state used to score the
second during the same step would allow a joint score. The time at
which a distinction becomes available matters.

Here is the finite calculation. Give each state $s$ a score $f_s$
of uniform mean zero and uniform second moment at most M. Let $u_i$
be the score of the actual letter, $X_i$ the length-k block starting
there, and $T_s(w)$ the sum scored over w starting from s. Bars denote
means over the same N starts. Keep the endpoint difference
$E=\overline{\sum_{j<k}u_{i+j}}-k\bar u$. Then

$$
 (k\bar u+E)^2 \le \overline{\sum_s T_s(X_i)^2}.
$$

The right side counts every possible starting state. In the uniform
mean over words each cross term vanishes by centering at the later
letter. The result is at most $|S|kM$ for state set S. On a normal
input the empirical right side tends to this uniform mean for each
fixed k, while E tends to zero. Letting k grow shows that $\bar u$
tends to zero. Conversely these tests for every finite observer, with
any fixed starting delay, imply normality. Remember the first k letters
and center any test on the next one. Induction recovers all block
frequencies. This is related to [finite-state selection](https://arxiv.org/abs/2502.12307).

For an event of duration $d_s(x)\ge1$, subtract $c d_s(x)$ from
its revenue. If the difference has nonpositive uniform mean in each
state, the total revenue per occupied tick is eventually below $c$
plus any positive allowance. [CausalMemory](../lean/HolonicsResearch/HNN/CausalMemory.lean)
proves the finite inequality, the two implications, the time bound
and the application to separate scores. There is no normal-input
hypothesis on the actual dialogue corpus. The result identifies a
control in which carrying the past cannot replace a current crossing.

The [finite test](../lean/HolonicsResearch/HNN/JointEvidence.lean)
also gives a construction with counts. For a nonnegative score let
$H=\sum_s w_s f_s(y_s)^2$. For $R>0$ take $t=R/(2H)$ and multiply
the masses by $1+t f_s$, dividing by their new total. The saving is
at least $R^2/(4H)$. All the inputs to this construction can be
rational. When $L_s$ live ports share $W_s>L_s$ intervals, give each
one first and divide the rest by carried quotients. The extra price
is at most $\sum_s w_s L_s/(W_s-L_s)$. Comparing this allowance
with the saving requires no evaluation of a logarithm. These bounds
concern the cases used to compute them. A new case can contradict the
score. Selecting it on one set and testing on another matters.

### Projection, phase and the other voices

For a map $\pi$ from fine events to coarse ones, let $\pi_*b$ sum
the ground mass $b$ along each fibre. An additional factor $r$ is
read on a coarse state by

$$
r_\pi=\frac{\pi_*(br)}{\pi_* b}.
$$

Empty fibres carry no mass. A factor of one leaves the reading
unchanged at every occupied scale. Applying a second projection gives
exactly the same factor as folding through the two at once. The residual
$r-r_\pi\circ\pi$ is orthogonal, with weights $b$, to every score
visible in the coarse state. Its squared length is precisely the part
of the squared error that a coarse fit cannot remove. If a second
reader reports a distribution, its likelihood ratio to the shared
ground provides such a factor. Multiplying two copies of the ground
distribution by each other would instead sharpen it.

In [FoldedEvidence](../lean/HolonicsResearch/HNN/FoldedEvidence.lean)
the **visible** test sums the signed residual $w_s(1_{y_s=x}-p_s(x))$
on each fibre, separately for every exit. Some score on the coarse
states can improve the empirical price exactly when one such sum is
nonzero. The required joint test has to come before a lossy projection.
Two sets of historical witnesses can project to the same next letter
even when their intersection is empty. Projection preserves every
intersection of two sets precisely when it is injective.

For a binary decision, let the two counts in each child be $u_i,v_i$.
Let $P$ sum the excesses in the first direction and $Q$ those in the
other. Deciding separately in the children gains $\min(P,Q)$ over
deciding after aggregation. This is the quantity cancelled in either
direction by meeting two opposed counts. A split pays when the children
disagree in direction. An exact tie at the parent is neither necessary
nor sufficient. This distinction also matters for carries. Among two
pure powers of two only equal leaders cause a carry. With three terms
$2^{n+1}+2^n+2^n$ has a unique leader and still carries.

The binary smooth choice with ground masses $u,v>0$ and potentials
$x,y$ has log odds $\log(v/u)+t(y-x)$. A tie concerns this whole
quantity. At probability resolution $0<\delta<1/2$ the transition
band ends at log odds $\pm\log((1-\delta)/\delta)$. If a fixed set
of exits has incoming share $q$ and its lowest supported fraction
of hits is $a$, the best guaranteed increase in binary logarithmic
score is obtained by raising the share to $a$ only when it exceeds
$q$. Membership in a set can be represented by bits. The evidence
that chose the set and the evidence that tests it must stay distinct.

### The radix inside a choice

A flat selection can be read as two successive decisions. If
$r=x\bmod W$ lies in a parent of width A starting at s, the
parent returns $z=A\lfloor x/W\rfloor+(r-s)$. A child of width
b starting at offset h inside it then returns

$$
 b\lfloor z/A\rfloor + (z\bmod A-h)
   = b\lfloor x/W\rfloor + (r-(s+h)).
$$

Hearing factors in reverse. Use the actual parent width as
the inner radix and finish both cuts before drawing a digit
from the stack. The [C mouth check](../programs/simplex.c)
tries every contiguous parent containing the chosen port on
each of 4,096 changing allocations. It compares the port,
register and remaining digit count with the flat implementation.

What if the child only gets $z\bmod W$? Even to decide whether
$z\bmod A<b$ for $0<b<A\le W$, the child needs a message from
the quotient $q=\lfloor z/W\rfloor$ with exactly

$$
   A/\gcd(A,W)
$$

distinguishable values in the smallest possible scheme. Two
quotients can share a message exactly when their multiples of
W agree modulo A. For different phases a common displacement
less than A places one in the initial interval and the other
outside. One finite register $0\le z<AW$ suffices to witness the
lower bound. Conversely the quotient modulo this number gives a
working message. A *single threshold* in radix W fails whenever
$A<W$, even when A divides W. Try z equal to b and then A.
[NestedPhase](../lean/HolonicsResearch/HNN/NestedPhase.lean)
proves the equivalence and cardinality.

For example, with W = 16 and A = 12 the three quotient classes
give offsets 0, 4 and 8. In the 1 GiB clock reading set A to the
total text width after reserving the sensory band. Of 110,683
positions, 532 had the whole wave. Among the other 110,151,
none of the widths divided the wave. The median minimum message
size was 31 bits. This describes a hypothetical refinement of
that budget with a fixed outer radix. The implementation already
has the register and can work with its original endpoints.

### Which choices have to move?

Two allocations a and b on the same wave W give a physical meaning
to a change of forecast. The low digit of the carried remainder
identifies a port i and an ordinal k counted from zero inside that
port. Repacking b in port order may disturb a port of **unchanged**
width when its neighbours trade places. At widths (3,4,1) changing
to (1,4,3), the middle port keeps only two of its original four
positions. It could keep all four.

Preserve each pair $(i,k)$ with $k<\min(a_i,b_i)$. Read the remaining
tails of a in port order and give them, in that order, to the remaining
tails of b. Their lengths sum to the same number. Reversing the tables
undoes the transfer. It changes the chosen port at exactly

$$
  W-\sum_i\min(a_i,b_i)
   =\sum_i(a_i-b_i)_+
$$

low digits. This is the least possible among all bijective placements
of the second allocation. It counts intervened cells over an entire
wave. Actual remainders need not visit those cells uniformly.

There is a second cost. At high quotient q the register before drawing
more digits narrows to $a_i q+k$. On a preserved pair, if $q>0$, the
next value is unchanged exactly when the width is unchanged. Even a
different ordinal cannot keep that register at two distinct quotients
without keeping both width and ordinal. [PreservedPhase](../lean/HolonicsResearch/HNN/PreservedPhase.lean)
proves the ordered matching, maximal agreement and this obstruction.
The distinction matters when comparing two writes. Prices on the
same prefix depend on widths alone. A preserved word may still change
the phase of the following word. The rule after the register runs
out of digits is separate.

### Which positions can two passages share?

If a cue had d units after it in the question, an earlier occurrence
at p marks L positions beginning at $p+1+d$. All times here are in
units. For a second cue let H be the separation of the occurrences
in the earlier passage and Q their separation in the question. If
the orders agree, the two windows share $(L-|H-Q|)_+$ positions
before clipping. Exchanging their ages gives $(L-H-Q)_+$. The
excess in the first direction is exactly

$$
 \min\{2\min(H,Q),\ (L-|H-Q|)_+\}.
$$

For any number of fixed occurrences in time order, assigning the
ages in decreasing order keeps **every** common position available
under any permutation of those ages. This inclusion survives the
same clipping at passage boundaries. At each cut i some age at
least as great as the ith is assigned at or beyond i. Some age
no greater is assigned at or before i. These two facts put the
ordered opening between the earliest and latest permuted openings.

For repeated occurrences take their union $M_i$ within each cue
before adding the cue weights $w_i$. On any set of allowed times T,

$$
 \sum_{t\in T} \left(\sum_i w_i 1_{t\in M_i}\right)^2 =
 \sum_{i,j} w_i w_j |T\cap M_i\cap M_j|.
$$

[DelayWindows](../lean/HolonicsResearch/HNN/DelayWindows.lean)
proves these statements. The order comparison concerns a fixed
tuple of occurrences. Repeated cues in conflicting orders can
contribute to opposite readings. More common positions alone give
no guarantee of a better continuation.

### Which cues locate one another?

Record only the set A of places in which one cue occurs and B
for another. Write J for the size of the intersection and E for
the number of places in neither set. Move at most k occupied
places of A to as many previously unoccupied places. The least
possible joint count is

$$
   J-\min(J,k,E).
$$

At most k meetings can be lost. The marginal counts also force
at least $J-E$ meetings to remain. Exchanging places in both sets
with places in neither attains the bound.

If A has no majority overall, its presence remains a strict
majority within B under every such change exactly when
$J>\lfloor |B|/2\rfloor+k$. This gives a way to identify some
predictable cues without naming any symbols. However, replacing
their entire contribution to a time window by zero can lose
essential information. Even two cues with identical sets of
places can have disjoint times. Put one at the first instant
and the other at the second instant of every occupied place.
Each still predicts the other on the coarser record if they
occupy more than $2k$ places. [SharedPlace](../lean/HolonicsResearch/HNN/SharedPlace.lean)
proves both results.

This distinction arose on 56 dialogue questions. In an exterior
test, suppressing cues with a majority overall or with such a
guarantee from another cue at k = 1 reduced the fraction from
code among selected reply positions in a mixed lesson from 66.53%
to 42.75%. Across the entire history the number of selected
positions fell from 5,184,367 to 274,949, counting a position
again at each question. On a spelling projection the
interaction between matching the lesson and matching the question
turned negative under both rotations. These are observations on
the selector and on the projected price. The test does not measure
the quality of a free reply.

### A price guarantee after a place leaves

A place may be responsible for many of a forecast's observations. Fix
the partition and the selected trials. Among $t$ trials let $h_i$ take
exit i. Suppose one place can account for at most M trials and at most
$m_i$ of the hits on i, where $m_i\le\min(h_i,M)$ and $M<t$. Even
after any one place leaves, the remaining rate $y_i$ satisfies

$$
 \frac{h_i-m_i}{t-m_i}\ \le\ y_i\ \le\ \frac{h_i}{t-M}.
$$

When the current share $p_i=r_i/W$ lies inside the interval, leave
it alone. Otherwise let $a/b$ be the nearer endpoint and put
$X=Wa,\ Y=r_i b$. In the direction of that endpoint allow at most

$$
 \left\lfloor r_i\frac{|X-Y|}{X+Y}\right\rfloor
$$

places to move. Keep the last live place. The signed fraction before
rounding is twice the posterior of the first mass, under equal priors,
minus one. It vanishes at equality. A second observer can reduce an
allowance further. Meet the total permitted increase with the total
permitted decrease and apportion the smaller amount to both sides by
[carried division](../lean/HolonicsResearch/HNN/Apportion.lean). No
exit receives or pays above its allowance.

Write q for the resulting shares. Each changed share lies between
the old one and every surviving rate. Hence, in nats per trial,

$$
 \sum_i y_i\log(q_i/p_i)
 \ \ge\ \sum_i q_i\log(q_i/p_i)
 \ \ge\ \sum_i(\sqrt{q_i}-\sqrt{p_i})^2.
$$

The first inequality holds term by term. For the second, apply
$\log x\le x-1$ at $x=\sqrt{p_i/q_i}$. The linear terms sum to zero
by conservation. The [proof](../lean/HolonicsResearch/HNN/WithdrawnPrice.lean)
includes the count bounds, the integer step and the strict gain when
anything moves. This is a certificate on fixed observations, valid
even after the specified withdrawal. It makes no prediction of the
gain on a new passage or after learning a different partition.

### A reciprocal limit on the price

On two identical pairs of saved states, changing just the reader
from 5cf38f8b4 to d00ea6b04 cost 27.155 and 25.456 millibits per byte
on 79,515 reference positions in each order. With schools last, 124
observed letters were reduced to one cell, at a cost of 31.247
millibits per byte over the entire comparison. With schools first,
110 such letters cost 27.504. These prices include the measurement
allowance of one cell per octet. A single extreme change can undo
many small gains. The upward multiplier was already bounded by two.

Let p be the original share, e the observed endpoint, and
$u=|e-p|/(e+p)$. Apply the same relative constraint in both directions,

$$
  |q-p| \le u\min(p,q).
$$

For movement toward e this keeps the upward ceiling at $2pe/(p+e)$
and raises the downward floor to $(p+e)/2$. The two limits for
exchanged p and e multiply to pe. In particular even zero observations
against a live exit can reduce it by at most half in this step.

For an exit with r cells and evidence $e=h/t$, put $X=rt$ and
$Y=Wh$. On a fall of d cells the constraint is
$d(X+Y)\le(r-d)(X-Y)$. When $X\ge Y$ cancellation gives
$2td\le X-Y$. Divide by t first, then halve. These two divisions
give the largest admissible whole debit and never exceed the old
limit. Any smaller transfer still obeys both constraints. The
[proof](../lean/HolonicsResearch/HNN/ReciprocalPrice.lean) bounds
the absolute change of log price at this stage by one bit. Other
stages and changes of subsequent choices have separate costs.

### How many distinct populations can a spelling tree hold?

Keep the names with positive ground count. Below each prefix take
the set of those names beginning there. Its child can only lose names.
If the total count stays equal, the child lost none. It can use the
same record even for a test chosen later. This includes selecting
individual occurrences by their earlier context and taking the
largest contribution from any one place. Equal totals in different
branches give no such permission.

Any two sets meeting at a name are nested, since both prefixes begin
the same spelling. Among n positive names there are at most $2n-1$
distinct nonempty sets for $n>0$. Remove a name. Its singleton may
disappear. Two sets can merge only if both the version with the name
and the version without it occurred. There is at most one such pair
with a nonempty remainder. Two different remainders would have to be
nested, but adding the name to just the smaller one would violate
nesting. This gives the bound by induction. [PrefixSupport](../lean/HolonicsResearch/HNN/PrefixSupport.lean)
proves the two possible losses and the count criterion. The bound
concerns populations, leaving the addresses and spellings themselves
to be stored separately.

### Reading delayed cues in a live passage

In the d00ea6b04 experiment the index is built from
the same retained places that the ordered receiver can see. Let L
be the learned span, N the retained unit count and $K=\lfloor N/L\rfloor$.
For a question unit seen f times with $0<f<K$, use the binary width
of $\lfloor K/f\rfloor$ as its weight. Use its last occurrence in the
question. Its age d counts completed question units after it. Every
earlier occurrence at p marks $[p+1+d,p+1+d+L)$ at that same place,
intersected with positions having a full span behind them. A position
near the left boundary can be too young for an older cue to reach it.

Each bit denotes one historical position. Unite the intervals of each
cue before adding its weight on the planes. Keep only positions marked
by at least two distinct cues. The required score is the binary width
of K or, if lower, the highest score attained in at least two different
places. If two places cannot contribute, the reader is silent.

The ground counts every eligible occurrence. On the same spelling
tree, count the selected occurrences and the most contributed by one
place. As the writer advances, open only the branches of the actual
prefix. The projection leaves separators,
the sensory band, unobserved branches and any dead exits alone. A
terminal unit has no evidence for which separator to issue. A pending
separator opens the root. A solved name or a register claiming the
address takes precedence.

On this set of live branches let W be the sum of their current widths.
Count only the trials reaching one of those branches. Both the largest
place count at the parent and the sum of the individual maxima bound
the possible loss of trials. Use the smaller bound. Require that the
nearer endpoint after withdrawal still lies in the same direction from
both the current share and the corresponding ground share. Apply the
bounded transfer after the two earlier votes
and before the departure clock. The guarantee above concerns this
individual transfer on its fixed population. Later corrections and
the accuracy of a passage remain separate questions.

The selection, populations and open projection are scratch. The
retained sequences, cut, question and written prefix suffice to issue
another reading after reload. New hearing releases the index when it
changes the retained units. No choice of policy is written into the
course or exposed as a switch.

### Recovering a boundary from the two margins of a return

Projecting an interval out of a stream can put the same exterior
symbol x on either side of the missing time. For a prospective
boundary b different from x the register keeps three relevant counts.
Let n count xx, l count bxx and r count xxb at a given resolution.
Occurrences at an exposed end may lack one neighbour. Even if the
left and right observations are paired arbitrarily, the count of
bxxb lies in

$$
 [\,\max(0,l+r-n),\ \min(l,r)\,].
$$

Both endpoints survive reversal. The bounds are sharp given the two
margins alone. Additional knowledge of the ordering can constrain the
pairing further. In counts, the lower bound is the truncated difference
of l and $n-r$, which avoids forming $l+r$.

Sum these bounds over x for each b, leaving out the constant word.
Subtract the largest contribution of any one x from the winning lower
bound. If the remainder exceeds each rival's upper bound by more than
the charge for a decision, the winner still beats every rival after
every occurrence with any one centre is removed. A different test can
retain a previously proposed boundary when its surviving lower bound
beats the sum of the other lower bounds plus that charge. This second
conclusion applies to guaranteed counts alone. [ReturnBoundary](../lean/HolonicsResearch/HNN/ReturnBoundary.lean)
proves both statements. The counts by themselves do not determine the
meaning of a boundary in a new passage.

At each cut the [register](../src/holarchy/holarchy.c) reads
the placed codes and brackets first. In the absence of a supplied
rest it asks [the two margins](../src/holarchy/exposure.c) for a
candidate. The charge is the binary width of the sum of guaranteed
counts. A previous proposal can use the retention test. A new one
must pass the comparison against every upper bound. Any bracket
on that symbol prevails. The usual agreement of consecutive cuts
is still required. The two margins and the preceding proposal
are already part of the saved register.

### When a scale arrives late

There are two different admissions. A symbol can be present in the
equations that discovered a numeral system without being disposable
at the edge of a numeral. And a stretch that was uninterpretable at
the time of hearing can become useful when a new scale is learned.

The [reader of orders](../src/ring/ring.c) admits a nonempty margin
only if that **whole** margin stood beside two different strings of
digits in labels of the scale. It can stand on either side. A copy
or a change of side of the same string buys no second witness. Each
stripped symbol still needs support in the equations. No new label
with no such numeral can enlarge the permission while the digits are
fixed. An unsupported frame declines to test the relation. It cannot
count a miss against one.

At the end of a sitting [Athena](../src/athena/athena.c) looks for
an active scale first kept during that sitting. Its rest admits
another reading of the units still held at each place. Start after
an observed rest and finish at the next one. A place boundary, a
missing unit or a stretch longer than the binary width of the count
heard breaks the interval. Only the tests of the other orders receive
the stretch. The ear and elapsed count do not advance. Already checked
stretches still have their place in the ordinary record of the test.

Fix one consistent candidate. Call its early and later sets of
eligible stretches A and B, with $A\subseteq B$. For early data E,
later data N and retained $R\subseteq E$, the available distinct
observations after the look back are

$$
  (E\cap A)\cup(N\cap B)\cup(R\cap B).
$$

Relative to having B throughout, the missing observations are exactly
$(E\cap B)\setminus(A\cup N\cup R)$. Each later duplicate therefore
removes one possible source of loss. With price p and credit c per
distinct observation in the same units, the strict test needs
$\lfloor p/c\rfloor+1$. [LateScale](../lean/HolonicsResearch/HNN/LateScale.lean)
proves the loss, the threshold and the effect of withdrawing a
numeral witness. This accounting assumes a fixed candidate. Competing
readings or the retirement of a contradicted one can still depend
on order. The look back cannot recreate missing bytes.

## The scope of a review

The neighbourhood of a register uses age, bracket, neighbour and cue,
in that order. Its reviewer also sees age and bracket. It then reads
the width of the earlier prediction, order, number shared and number
available before the neighbour and cue. Only an open prefix contributes
to a rate. Consequently the first six fields of the review do not
distinguish two contacts that differ only in their neighbours or cues.

Keep track of which fields supplied the winning rate. The review still
has to earn the right to revise it. If the review includes all those
fields it can replace the forecast. If a field is missing, let it
divide the two counts reserved for possible outcomes. With $a$ hits,
$b$ misses and a proposal $p$ on a wave of $W$ intervals, the offer is

$$
\left\lfloor\frac{aW+2p}{a+b+2}\right\rfloor .
$$

As with the ordinary [exposure rate](../src/holarchy/exposure.c),
raise a rounded zero to one. A neutral proposal recovers the original
rate. Moving the prior all the way to one side leaves every observed
count on its own side. Before raising a zero, the two opposite quotients
add to the whole wave when the remainder vanishes, and to one
less otherwise. The two remainders together supply the missing interval.

[Occupation](../lean/HolonicsResearch/HNN/Occupation.lean) proves these
facts and a distinct time-budget bound. Suppose a start inside a band
occupies $d$ ticks, an outside step one, and the band is allowed a
fraction $b/W$ of occupied time. Of $W$ starts, at most
$\lfloor Wb/(b+d(W-b))\rfloor$ can go inside. If even one position
per live inside exit exceeds this bound the two requirements conflict.
The distinction between a share of starts and a share of occupied time
matters when interpreting a measured frequency. The latter bound alone
does not justify changing a learned entrance frequency.

## How long a return lasts

Reaching a cycle and staying in it are different observations. A repeated
interval can be a valid indentation, a second item in a series, or a step
in a much longer rhythm. An earlier continuation is evidence that the
cycle survived to the next age. It provides no observation at a later age
unless that age was actually reached.

At a complete separator, compare the current unit with the unit p positions
back. Count consecutive matches since a mismatch. The first full return
requires p matches. The [holarchy](../src/holarchy/holarchy.c) takes the
shortest such period within the learned span. The first mismatch and a
complete unit from the writer must be available. Each historical place
starts a new clock. A run already present at its left edge has no known
beginning. At the right edge only decisions with known successors count.

For p = 1 the [history](../src/hold/crossing.c) measures repeated instances
of that particular unit. For longer periods it pools observations at the
same age and shortest period. A two-unit cycle cannot supply the history
of a four-unit cycle at the same position. At such a separator compare
the next letter with the one a further repetition would give. Both must
be outside the sensory band. This is a projection. Two continuations that
start alike are indistinguishable here. There is no claim that two different
cycles with the same age must last equally long. The tables are rebuilt from
the saved histories, with the longer periods read on demand.

Suppose there are N observations at this age and place i supplies $e_i$
departures. Let $V=\sum_i e_i$ and $D=\sum_i e_i^2$. The current allocation
outside the sensory band has F spare intervals after one is reserved for
each live choice. Of those, f would leave. The determinant

$$
  g = F V - f N
$$

compares the observed rate of leaving with the issued rate. An ordinary
correction is possible only for positive g. Deleting a place removes at
most $(F-f)e_i$ of this margin, because it also removes the corresponding
observations from N. By Cauchy, deleting any r places costs at most
$(F-f)\sqrt{rD}$. The greatest r certified to leave a strictly positive
margin by this bound is

$$
  r = \left\lfloor\frac{g^2-1}{(F-f)^2 D}\right\rfloor .
$$

The [deletion guarantee](../lean/HolonicsResearch/HNN/WithdrawalRadius.lean)
permits arbitrary dependence inside a place. Correlated copies in different
places still count separately. The test is sufficient and may be conservative.
It has a useful boundary case. A proposal for the repeat alone can take the
entire remaining wave before the final allocation. Set f to zero and F to one.
Then $r\ge1$ exactly when $V^2>D$. Such departures have been observed in at
least two places. Withdraw that exclusive proposal while the preceding
alternatives can still compete. This intervention can change incoming flow.

After the ordinary divisions the [writer](../src/simplex/simplex.c) gives
the present decision one share beside the r certified withdrawals. It moves

$$
  u=\left\lfloor \frac{rg}{(r+1)N}\right\rfloor
$$

intervals from the repeat to the other live, nonsensory ports in proportion
to their current full widths. Division carries its remainder across them.
The transfer needs at least one other such port. It leaves the reserved
places, all sensory widths and the total intact. With $g'=g-Nu$,

$$
  (r+1)g'=g+\big(rg\bmod((r+1)N)\big).
$$

The residue measures exactly what finite resolution left on the continuing
side. The correction cannot cross the observed rate. To keep the calculation
in two spans, write $g=qd+s$ and $qs=md+c$ for $d=F-f$. Carry $cd$ twice
into the remainder $s^2$ of the initial count $q^2+2m$ at modulus $d^2$.
Subtract one from the quotient only on an exact turn, then divide by D.
Since $g\le dV$, the square quotient is at most $V^2$, and since $D\ge V$,
the strict radius is below V. For u first retain $\lceil g/(r+1)\rceil$
and divide the remaining margin by N. [Residence](../lean/HolonicsResearch/HNN/Residence.lean)
proves the strict boundary, both divisions and the residual identity.

## Returning disagreement

What happens to the part of two readings which disagrees? [Agreement release](../lean/HolonicsResearch/HNN/AgreementRelease.lean)
conditions on equality. For a receiver that must issue one answer per turn there is a second construction. Let the lower
reading be p of total A, the other q of total B. Set C to the mass of the diagonal, the sum of the products of corresponding
entries. Keep that diagonal and return the remaining mass in the proportions of the first reading. The weights are

$$
w_i = p_i(A q_i + AB - C),\qquad \sum_i w_i = A^2 B.
$$

The readings play different roles. If a lower port has share x, its new share lies between x² and 1−(1−x)². It gains
precisely when it has positive mass and q at this port exceeds the average of q under p. A second reader can be wholly
opposed to a rare port and still leave it reachable. For p = (3,1) and q = (1,3), C = 6 and the answer is (42,22) over 64.

There is a further condition on the physical representation. With W places for k supported ports and W ≥ k, give each
one place, then apportion W−k by the weights above. In the example a budget of 16 with initial phase zero gives (10,6).
Reflecting the phase in the last cell and reversing the traversal returns (6,10). The [proof](../lean/HolonicsResearch/HNN/Diagonal.lean)
uses [the phase calculation](../lean/HolonicsResearch/HNN/Apportion.lean). It applies at any radix. The arithmetic cannot
recover support already removed upstream. This is a candidate law for writing. Its bounds say nothing about coherence.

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
