# The law: one step

This page states the machine. It was written on December 6 and accepted as the plan. The outcomes of its experiments were
derived first, by [`reference/derive.py`](../reference/derive.py), and its one build, the step in C in
[`src/step/`](../src/step/step.h), prints the same lines ([`reference/OUTCOMES.txt`](../reference/OUTCOMES.txt)). The
library it sits in is laid out in [the network guide](NETWORK.md); the state of the work is in the [README](../README.md).

## The complete build

She is not one object. She is a population of parts that grow, divide, fuse and dissolve, and each closes its cycles only in its
own neighbourhood: there is no global closure to look for. Below, each part is a mechanism on whole numbers, with its plain twin
and the difference the theory forces. The step further down this page (counts on rings, roads one per incoming road) is built,
and it is one chart of this machine: the tree chart.

1. **Faces: a symbol acts.** A heard symbol is a face, an integer 2×2 matrix of determinant one written in the two shears
   L = (1 0; 1 1) and R = (1 1; 0 1). It is held as the bit field of its word (L a nought, R a one); the matrix is that field
   read, and the field's run lengths are its continued fraction. A face is a motion of a sky seen through an azimuthal
   (stereographic) chart: it factors into a turn (spin, gyration), a boost (a Doppler dilation of widths) and a shear (Iwasawa),
   and a turn and a boost together are a screw, which has a hand. *Twin:* transfer (ABCD) matrices; fractal prediction machines
   (Tiňo and Dorffner, 2001), whose maps are fixed. *Difference:* faces are placed and moved by the return (part 8).
2. **The point is the record.** Her passage is the point the faces she crossed carry from the root. The newest face picks the
   widest Farey interval and older ones finer intervals inside it. Euclid's algorithm on the point (division with remainders)
   gives back the faces in order, so the return needs no tape, and its partial quotients are her passage's run lengths. The
   point has charts: the tree, where two passages are as near as the recent faces they share (an ultrametric: every trie,
   and the step below); the line, where Farey neighbours across lineages are near by their cross ratio; and the primes, where a
   point is read by its residues. One residue chart alone is a shear on a torus, which mixes like a hash (the cat map): charts
   are only ever glued, and the Chinese remainder theorem is that gluing.
3. **Cells: local regions with membranes.** A cell is a Farey interval [a/b, c/d] with ad − bc = 1, and its membrane is its two
   ends. It holds what followed while her point was inside it. Where flux through a cell is high and what its two halves hold
   disagrees, it divides at its mediant (a+c)/(b+d), which is a shear: fission. Where two halves agree, they fuse back into
   one: gluing, a quotient. Sections that agree on every overlap need not glue into one global section; that is
   contextuality (Abramsky and Brandenburger), and it is why closure is only local. *Twin:* context trees grown and pruned
   (Rissanen's Context, VLMC, CSSR). *Difference:* division and fusion follow her own flux and lasting disagreement, and a cell
   has neighbours on the line, not only parents (part 4).
4. **Membranes: nearness speaks.** Neighbouring cells, which share an end, exchange across it, J = −L∇μ: the flow is the
   difference of what they hold, by the membrane's permeability. A cell that knows little fills from its neighbours; one that
   knows much barely moves. Pull on one cell and the heat spreads; what remains after the fast exchange settles is what she
   remembers. *Twin:* smoothing over a graph Laplacian of contexts. *Difference:* the neighbours are the line's, so a passage
   never heard borrows from passages that end alike but began differently.
5. **Tubes: Physarum.** Where flux passes cell to cell, a tube forms whose conductance grows with what it carries and shrinks
   with disuse (Tero and others, 2007). A path often crossed thickens into a unit, which carries the whole stretch at once:
   a morpheme. Harris's branching is where a unit ends: on the novel the peaks fall at word ends and inside long words at
   their syllables, and the July engine, which founded its morphemes while reading, wrote the cleanest text on record. A
   unit's face is the product of its faces, its holonomy. The level above hears units as its symbols, and lends what it
   expects down as the prior of the finer level; words compose as faces compose, and what a reader infers is lent from the
   neighbours of a cell, never written. *Twin:* Tero's adaptive network; hierarchical context models; Harris segmentation.
   *Difference:* units are tubes her flux grew, not cuts a routine made.
6. **Cilia: mobilization.** What moves a pattern up and down the tower is a local cycle of parts beating out of phase. The net
   transport is the area the cycle encloses in its shape space (Shapere and Wilczek's holonomy; Purcell: a stroke that only
   retraces itself moves nothing). Parts in phase carry nothing between them; a lag carries one way, and the way is which way
   the cycle is crossed, so a direction needs no sign. *Twin:* coupled oscillators, metachronal waves. *Difference:* transport
   is a geometric phase, so no gradient is computed anywhere.
7. **Knots: what holds.** Round a local cycle of cells the faces multiply to a matrix: the identity where nothing is tied,
   otherwise a hyperbolic class of SL(2, Z). Such a class is a modular knot, a closed orbit of the modular flow, which lives in
   the complement of the trefoil; its linking number with the trefoil is its Rademacher number, the R runs less the L runs round
   the cycle (Ghys): its hand. No local smoothing unties it: a tied knot is a memory that holds. Its linking integer is a
   charge, its turn part a spin; a cell's inertia (what it holds, how hard it moves) is its mass, and the flux through a tube
   its momentum.
8. **The return.** When the world's symbol comes, the passage runs back through the inverse faces (Euclid on the point). Each
   cell it crosses takes in the symbol, each tube that carried toward it thickens, each membrane whose exchange would have
   helped opens, and each face moves one shear toward the faces of symbols that are followed alike. Learning happens where the
   forward pass and the return meet, and only there. *Twin:* backpropagation through time; here the path is recovered from
   the point, so nothing is stored for it.
9. **Ears, mouths and writing.** Each symbol has an ear, where the world's symbol enters, and a mouth, where hers leaves; she
   hears her mouths as she hears the world. Flux arriving at a mouth accumulates; a mouth fires when what has arrived crosses
   what it holds, firing spends one whole, and the remainder stays as a carry. So each symbol is written in proportion to its
   flux over time, and nothing is picked by the most, the first to arrive or chance. A cell speaks only where its ratio against
   what its neighbours and the level above already say is worth its cost (a contrast against the adapted ground, as Weber's).
   *Twin:* integrate-and-fire; sigma-delta modulation and error diffusion.
10. **Two surfaces.** The card holds the many cells and their membranes, one lane a membrane; the processor holds the tree,
   the tubes and the return.

**One moment.** The world (or her own mouth) sets a symbol at an ear. Its face carries her point. The cell where the point lands,
its neighbours through their membranes and the units above through their tubes each lend what they hold, and the mouths
integrate it. The next symbol comes, and the return runs back through the inverse faces: cells take it in, tubes thicken or
wither, membranes open, faces move. Cells divide where disagreement lasts and fuse where it doesn't. Listening, writing and
learning are this moment; only who sets the ear differs.

**State.** Built in the library: the tree chart (the step below). Built as the reference, in exact ratios
([`reference/machine.py`](../reference/machine.py)): faces placed by futures, the point, cells grown where it goes, the cascade
that speaks only where it earns it, membranes across one older symbol, units cut where her width peaks and heard by a level
above that lends down, mouths that integrate and spend; it keeps the held strings whole. Not built: tubes' widths beyond
counts, knots, cilia, the card's part. She is judged whole: her writes on the books beside the best
rows, and on passages she never heard.

## What exists

- **A ring.** Places in a closed stroke, and a brush that stands on one of them. The brush is the ring's own time. It moves one
  place for each arrival the ring takes, and by nothing else. A place holds the counts that lie on it, each kept by the contact
  it came by. Contacts leave a place by roads: a plain road, for counts that came by no road, and one road for each road that
  comes in and has gone on from there. A place with no road out is a rest.
- **A contact.** It leaves one place and reaches places on any rings. At each place it reaches it keeps a depth, which is a count.
  It deals in a fixed order.
- **A count.** One unit, never scaled, split or copied. Counts gather into piles, and the size of a pile is the only magnitude.

## The one step

A pile leaves a place by its contact.

1. **Land.** The contact deals the pile out one count at a time, in passes over the places it reaches, in order. A pass gives
   one count to each place that has not yet taken as many in the round as its depth. The counts wait where they land.
2. **Come.** Each ring that received counts moves its brush one place on.
3. **Meet.** Whatever lies on the place where the brush arrives has met it, whether it landed just now or has waited.
4. **Go on.** What has met leaves by the place's road for the road it came by, each road's counts as one pile, the deepest road
   first. Counts that came by no road, or by a road with no way on from here, leave together by the place's plain road. On a
   rest they stay.
5. **Wear.** The contact notes how far ahead of the arriving brush its counts landed. Where that distance is the same as the
   last time at that place, the contact is deeper by one. Where it differs, it is shallower by one, and at nothing it lets the
   place go.
6. **Reach.** A contact left holding no place reaches the place where the brush came, at depth one. A rest that holds a pile
   does the same, and so takes its first contact; so does a road that came to a place with no way on from it, for that road.

Only the one contact that carried the pile is changed by a step. Piles are taken in the order they left. There is no clock over the
whole network.

**What an implementation needs beyond the six lines.**

- A contact keeps its position in the round between piles, and the counts each place has taken in the round. When every place
  has taken its depth, a new round begins at that position.
- A distance is counted forward round the ring, from the place where the brush arrived to the place where the counts landed.
  Nought is in step. The first landing on a place only notes its distance. A place let go is forgotten with its distance.
- When one pile lands on several rings, the rings are taken in a fixed order. When several piles leave one place, the road
  whose deepest place is deepest goes first, then the roads in the order they were made.
- The boundary's brush does not step, so a landing there is judged when the world next sets the brush: in step if the world came
  to that symbol, a miss if it did not.

## Listening, writing and learning are this step

The boundary is a ring whose places are the symbols and whose brush is the world's.

- **Listening.** Between symbols her counts land on the boundary and wait. The world sets the brush on a symbol and one new count
  enters there. A count that landed on another symbol is carried to the one the world came to, keeping its road: the world bends
  her signal onto its own, and nothing is lost or made. The counts on the symbol are met with it and go on, each road by its own.
  The contacts that had landed counts are judged by lines 5 and 6. A road that came with no way on sends its counts by the plain
  road, and a symbol whose plain road reaches nothing keeps its pile; either way a road reaches the symbol the world sets next:
  line 6.
- **Writing.** The world lets the brush go, and nothing sets it. Every symbol her counts landed on meets them, each count by the
  road it came by, and they go on together as a heard symbol's do, without a new count. What she writes at a moment is her
  counts on each symbol, and none loses its road. Nothing at the boundary is judged: she does not confirm herself there. She
  stops when none of her counts lands on the boundary.
- **Learning** is lines 5 and 6, in both.

## What is kept, and where the arrow is

Counts are kept: one enters with each heard symbol, none is made or destroyed inside her, and every count is on one place.
A ring's length is kept. Landing, coming, meeting and going on can be run backward, the dealer and the brush each stepping
back: counts that came by different roads leave by different roads. The exception is the plain road, where counts that kept no
road (heard, or with no way on) merge. Wear and reach cannot be run backward. So the step has an arrow in two
places only: the merge on the plain road and the learning.

## The two surfaces

The work of one arrival is at one place: gather what waits there from every road that reaches it, road by road. Many arrivals at
once is a sweep over waiting counts, which suits the card. The piles in flight, the dealing, the wear and the reach are small
irregular lists, which suit the processor. The port between them carries lists of (ring, place, road, count). Neither surface is a
copy of the other.

## Each line beside its nearest classical method

| Line | Nearest classical method | The difference the theory forces | What it should make her do |
|---|---|---|---|
| 1 Land | A rotor walk with repeated exits (Holroyd and Propp): a pointer hands tokens to the exits in turn. Interleaved weighted round robin, which serves each queue once a pass up to its weight. Attention weights as shares. | A share is whole over one round, with no division and no draw. A place deepened for keeping step still takes one count a pass, so its agreement does not put it out of step. | A weak signal follows the deep channel; a strong one spreads. A contact that keeps step with a ring keeps every place on it. |
| 2 Come | A counter modulo d; an oscillator whose phase is advanced by each pulse. | The brush has no clock of its own. Its time is its arrivals. | A ring fed by one source counts. A ring fed by several is where their timings are compared. |
| 3 Meet | A coincidence detector; a key matched to a query; a delay line for what is late. | What is late is not lost. It waits at most one turn and still goes on. | Signals that overlap on a place compound, some at once and some a turn later. |
| 4 Go on | Integrate and fire; an odometer's carry where a ring has one way out; chip firing. A variable-order context model (a suffix trie, prediction by partial matching) that escapes to a shorter context. | Counts are conserved through every exchange. A count keeps the road it came by until a wrong turn; there is no probability and no blend of orders, and the escape is the plain road. | Carry is native: a ring with one way out passes one pile a turn. What came two back and more decides what follows. |
| 5 Wear | A phase-locked loop, which locks at a constant phase difference and not only at nought. Firing that is time-locked at fixed delays (Izhikevich's polychronous groups). Hebbian strengthening with a decrease on a miss. | Agreement is a steady distance, whatever the distance. Only the contact that carried the pile changes. | She keeps a timing that repeats, in step or at a fixed gap, and lets go of one that drifts. A loop can hold. |
| 6 Reach | Hebbian wiring of events that coincide. The nearest thing here to back-propagation: a correction that returns one contact back, along the road actually taken. | No gradient is passed through the network. The map is corrected by where the brush was found. | A wrong guess leaves a new road from the same junction toward what happened. |

The family is token networks: Petri nets, chip firing, rotor networks, the abelian networks of Bond and Levine. At the boundary
line 5 is, plainly, a count predictor; with no other ring the six lines keep, for each road into a symbol, the symbol that last
followed it: a variable-order model whose context grows by one symbol with each hearing (experiments 8 and 9). Not found in the
twins: time as a ring's own arrivals, waiting counts as the stored tension of a contact, and one rule that does the wiring, the
learning and the birth.

## The geometry

The ring is the smallest closed stroke, and the complex is built from it: places are points, a step along a ring is an edge, a
contact is an edge between rings, and a path through contacts that comes home is a cycle. Several rings read together are one
point moving on a torus; when their lengths share no factor the point draws one closed line through every place before it repeats
(`lean/Holonics/Geometry/PairResonance.lean:79`). A ring has no endpoints. Tension is applied where rings bear on each other, at
the contacts, and it is a count: the counts a contact has waiting. Where two rings cross, which brush came first is the direction
of the contact; no sign is written. The mechanisms and their checked statements are on the [network page](NETWORK.md).

## The experiments and their derived outcomes

Each isolates one mechanism, on the processor, with no training run. An implementation prints the lines of
[`reference/OUTCOMES.txt`](../reference/OUTCOMES.txt).

| Experiment | Set up | Outcome derived |
|---|---|---|
| 1. Two rings | Rings A and B are each moved one place a tick. Once a turn A sends one count to B by a contact of depth one. | Where B makes a whole number of turns between one count and the next (lengths 6 and 7, 13 and 7, 9 and 5), the counts land the same distance ahead every time and the contact is deeper by one each turn: depth 600 after 600 turns. Elsewhere (5 and 5, 5 and 7, 4 and 6, 7 and 5) the distance changes every turn and depth never passes one. Every count is still met. |
| 2. Carry | Three rings of ten, each with one way out and nine rests. Learning off. N counts enter. | The brushes read the last three digits of N. For N = 347 the rings take 347, 34 and 3 arrivals and hold 313, 31 and 3 counts: none is lost. |
| 3. Deposit | A thousand contacts; piles go through one. | Depths change on that one contact and on no other. Measured in C: 26 to 38 ns a step from a thousand contacts to a million (before roads were kept; [the build's order of work](https://github.com/brandonrdug/holonics/blob/8d019d50/law/README.md), step 9). |
| 4. Address | A clock ring of 35 rests hears a start mark and a string. Then the clock is set back, the boundary is let go, and the clock is ticked. | Each rest takes a contact that reaches the next symbol. A string of 31 symbols is written whole, and reversed when the clock is ticked the other way. After 40 symbols the first five places hold the 36th to the 40th. A string heard twice survives one hearing of another; heard once, it is replaced. |
| 5. A loop | Rings in a loop, each moved one place a tick, each with one way out. One count is put on the loop. | Rings of equal length hold the count from most starting positions (three of seven: 44 of 49; two of ten: 10 of 10; four of six: 183 of 216), each contact deeper by one a lap. Rings of 5, 7 and 9, or of 4 and 6, never hold it. A loop holds its count where every ring on it turns a whole number of times a lap: it comes back in phase. |
| 6. The boundary | One contact and the boundary alone; its first guess is a symbol the world never says. Each turn a pile goes through it and the world says the script's next symbol. | The world says b four times, then c eight: 7 of 12 counts are met and the contact ends on c at depth five. b six times, then c six: 5 of 12, ending on c. b three times, then c and b in turn, piles of two: 12 of 24, holding b. b twice for each c: 11 of 18, holding b at depth six. |
| 7. In step | One ring, and one contact that reaches each of its places at depth one in the order the brush comes to them. A pile of one count goes through it each turn, and nothing else moves the ring. | Every count lands where the brush comes. After fifty laps on rings of 2, 7 and 35 places the contact holds every place, each at depth fifty. |
| 8. Listening and writing | The boundary alone. She hears a string some times and a prompt, then writes, as the section above states. | A road is born for each road that comes to a symbol with no way on, so the roads grow one symbol longer with each hearing. Heard four times, "ab" gathers all 9 counts into one pile, and she writes all of them on "baba...". Heard three times, "abcb" from "a": all on "bcbabcba...". "copy this string whole, please." from "c": heard once, all on "ole.cole."; twice, all 63 on "oplease.coplease."; eight times, all 249 on "o", then 93 on "py th" and 156 on "le, please.", and over 31 moments 1,500 of her 7,719 counts stand on the string. Heard twice, 17 of 63 symbols were expected against 1 of 32, and the largest pile is 63. Every count heard is kept on a place. |
| 9. Two back | The boundary alone hears "abcdbe" four times, then "ab" or "db", then writes. | After "ab" 304 of her 312 counts stand on "cdbeab...": b keeps a road for each road into it. After "db" 160 of 312: all 26 write "e", then 25 "d", the prompt's own "e d" taken with its road. |

In experiments 1 and 5 "moved one place a tick" is the experimenter's device. It stands for a steady stream of arrivals from
elsewhere, and it is not a seventh line.

**Why line 5 reads as it does.** `python3 reference/derive.py rules` runs the law beside five rules set aside. Under the first
wording (deeper only where the counts and the brush arrive together) no loop holds from any start: the returning pile lands where
the brush has just left, waits one turn, and the wait costs the contact its place. Under the classical count table (the place
where the brush came is deeper every time, and nothing is ever shallower) a contact spreads evenly over a ring it does not
resonate with, the oldest string is never let go (after one hearing of another, each rest holds both symbols), and the loop
still fails. A wait that is the same on every lap is a rhythm
and not an error.

**Why the boundary is judged at nought.** The world's brush jumps, so a distance there carries no time. Counted in symbols round
the boundary (`places`), a guess wrong the same way every time grows deeper; counted in symbols heard (`heard`), a guess the
world never comes to is never judged. Either way the first wrong guess of experiment 6 is never corrected (0 of 12 met), and
under `heard` a string heard once is not replaced in experiment 4.

**Why line 1 deals in passes.** Until December 7 a place took its counts of a round one after another (rule `runs`). In
experiment 7 the contact then keeps step for two laps, which deepens every place to two. From there it hands a place two counts
in a row; the second lands one place behind the brush, the miss wears the place away, and the contact ends holding one place
that it points somewhere new every turn. Its agreement undid itself: on a ring of two, 93 of 100 counts land where the brush did
not come; on 35 places, 1,677 of 1,750. Dealt in passes, no line of experiments 1 to 6 changes; the two readings differ only for
a contact that holds several places.

**Why counts keep their road.** Until December 7 whatever met at a place left as one pile by its one contact (rule `merged`):
nothing two back changed what she wrote, only the latest successor of each symbol round a cycle ("ole.cole." from "c", "eab..."
after both "ab" and "db"). Until December 9 a count that landed where the world did not come lost its road there. On prose three in
four miss, so her context was cut nearly every symbol: on the books' first million symbols she named the next 24 times in a
hundred, between a table of the last successor after one symbol (17) and after two (32). Carried to where the world came, a
count's context is the world's path, a symbol deeper each time it recurs: 46, between the table after three symbols (43) and four
(47). The plain twin is a context tree grown a symbol a recurrence (LZ78, PPM), with a table and an order bound she has not. Lower:
experiment 9's "db", experiment 8 heard eight times, experiment 10's bar with neighbours reached.

**Why line 6 holds one continuation.** Letting a miss also reach where the brush came, beside the places held (`several`),
leaves experiments 1, 5 and 7 as they are. In experiment 4 a string heard twice no longer survives one hearing of another. In
experiment 6 it follows a change sooner (10 of 12 met after b four times and c eight, and after b six and c six; the law, 7 and
5) and loses a steady mixture (8 of 24 where c and b come in turn, 6 of 18 where b comes twice for each c; the law, 12 and 11),
ending with b and c at one each: each miss on one place is the other's hit, so neither deepens. One continuation keeps what was
confirmed until misses wear it away.

## What this does not settle

- **Whether prose comes, and writing a record whole,** are the complete build above: its membranes, tubes and knots are not built. Her first run on the
  older engine's world records wrote 0 of 1,249 panel rows whole: a record needs rings the step cannot yet bring into being (a
  passage, a carry on a ring of its own length, a word). The rows that modules beside the step wrote, task routines handed to her
  in parts, are in the State section of the README: a ceiling beside hers, not hers.
- **Dying.** Counts are conserved, so a pile on a loop fades only by being held on rests, by merging, or by leaving at the
  boundary. No decay rate was added, because a rate is a picked number.
- **Waiting and going back.** A count that lands where the brush does not come waits there. That is what gives a ring its memory
  in experiment 4 and its carry in experiment 2. How a count goes back across the places a passage
  left, forward in time, is not derived on the step.
- **A wide boundary.** The world sets one brush a tick, so the step moves about one pile at a time (`reference/WIDTH.txt`).
  Setting many receptors at once gives the media width, about 60 piles a frame on eight receptors (experiment 10, proposed,
  `reference/WIDE.txt`). Writing by the first count to land takes the receptors' order as a direction (a bar moving right is
  written in 7 frames of 8, moving left in none). Writing that picks nothing, after 8 laps with neighbours reached, puts 58 of 142
  of her counts on "#" where a bar moving right is, 32 of 119 for its mirror and 121 of 226 for two bars crossing: a pass's
  remainder still follows the receptors' order. Dealing places reached at one moment together (chip firing) gives a stream and its
  mirror the same lines. Line 1 keeps the order places were taken in; places taken in one instant are still open. Writing picks
  nothing on every boundary (December 9); the first count and the most counts stay in experiment 10 as the picks it is set
  beside.
- The cost of the card's sweep.
