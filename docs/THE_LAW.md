# The law: one step

This page states the machine. It was written on December 6 and accepted as the plan. The outcomes of its experiments were
derived first, by [`reference/derive.py`](../reference/derive.py), and its one build, the step in C in
[`src/step/`](../src/step/step.h), prints those counts exactly ([`reference/OUTCOMES.txt`](../reference/OUTCOMES.txt)). The
library it sits in is laid out in [the network guide](NETWORK.md); the state of the work is in the [README](../README.md).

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
  enters there. A count that landed on another symbol has lost its road and waits there as a plain count. The counts waiting on
  the symbol the world came to are met with it and go on, each road by its own, so a symbol she expected enters as a larger pile.
  The contacts that had landed counts are judged by lines 5 and 6. A road that came with no way on sends its counts by the plain
  road, and a symbol whose plain road reaches nothing keeps its pile; either way a road reaches the symbol the world sets next:
  line 6.
- **Writing.** The world lets the brush go. The first of her counts to land sets it; her counts that landed elsewhere lose their
  road. That symbol then goes on as a heard symbol does, without a new count. The brush did not come to her count, her count set
  it, so nothing at the boundary is judged: she does not confirm herself there. She stops at a symbol whose pile stays.
- **Learning** is lines 5 and 6, in both.

## What is kept, and where the arrow is

Counts are kept: one enters with each heard symbol, none is made or destroyed inside her, and every count is on exactly one place.
A ring's length is kept. Landing, coming, meeting and going on can be run backward exactly, the dealer and the brush each stepping
back: counts that came by different roads leave by different roads. The exception is the plain road, where counts that kept no
road (heard, lost on a wrong turn, or with no way on) merge. Wear and reach cannot be run backward. So the step has an arrow in two
places only: the merge on the plain road and the learning.

## The two surfaces

The work of one arrival is at one place: gather what waits there from every road that reaches it, road by road. Many arrivals at
once is a sweep over waiting counts, which suits the card. The piles in flight, the dealing, the wear and the reach are small
irregular lists, which suit the processor. The port between them carries lists of (ring, place, road, count). Neither surface is a
copy of the other.

## Each line beside its nearest classical method

| Line | Nearest classical method | The difference the theory forces | What it should make her do |
|---|---|---|---|
| 1 Land | A rotor walk with repeated exits (Holroyd and Propp): a pointer hands tokens to the exits in turn. Interleaved weighted round robin, which serves each queue once a pass up to its weight. Attention weights as shares. | A share is exact over one round, with no division and no draw. A place deepened for keeping step still takes one count a pass, so its agreement does not put it out of step. | A weak signal follows the deep channel; a strong one spreads. A contact that keeps step with a ring keeps every place on it. |
| 2 Come | A counter modulo d; an oscillator whose phase is advanced by each pulse. | The brush has no clock of its own. Its time is its arrivals. | A ring fed by one source counts. A ring fed by several is where their timings are compared. |
| 3 Meet | A coincidence detector; a key matched to a query; a delay line for what is late. | What is late is not lost. It waits at most one turn and still goes on. | Signals that overlap on a place compound, some at once and some a turn later. |
| 4 Go on | Integrate and fire; an odometer's carry where a ring has one way out; chip firing. A variable-order context model (a suffix trie, prediction by partial matching) that escapes to a shorter context. | Counts are conserved through every exchange. A count keeps the road it came by until a wrong turn; there is no probability and no blend of orders, and the escape is the plain road. | Carry is native: a ring with one way out passes one pile a turn. What came two back and more decides what follows. |
| 5 Wear | A phase-locked loop, which locks at a constant phase difference and not only at nought. Firing that is time-locked at fixed delays (Izhikevich's polychronous groups). Hebbian strengthening with a decrease on a miss. | Agreement is a steady distance, whatever the distance. Only the contact that carried the pile changes. | She keeps a timing that repeats, in step or at a fixed gap, and lets go of one that drifts. A loop can close. |
| Navigator (proposed, experiment 11) | A pointer set at the last occurrence of a mark and advanced one token a step (an induction head; a queue for a copy, a stack of fixed-width tokens for a reverse). The Bombe, which keeps the rotor settings whose loops close over a crib. Choosing which pointer writes: weighted majority over experts (Littlestone and Warmuth), each expert one feature of the context voting for a rule. A substitution key learned from known plaintext, one pair at a time (the moved hand). A key carried to letters it never moved by conjugation, g⁻¹fg: through another learned substitution and back by its inverse (the adjoint). | No mark: the turn, where the world lets the brush go, is a trigger and a landmark. Nothing is matched or searched: a navigator covers the passage between where the ring's brush stood when its landmark came and where it stands when its trigger comes (inner: between where its landmark was first and last heard since the world let go), set at one end in its hand, reading a place an arrival on its own clock, and ending where it meets the other, so a reverse is the same object in the other hand. A landmark is a symbol, or a symbol known by the road it came by (the symbol heard just before it), as line 4 knows a place's continuations by the road a count came by; among walks that close alike the deeper road wins, so "se" closes a reverse where an item holds an "e", and a hand over "close" does not walk the "c" of "cat". Its twin in the moved hand walks the same passage with landings every walk of it wears, so a map other than the unit (a mirror, a case) is learned before anything enters it; the unit hand wins where it closes. The meeting's read holds no road until a walk that comes to it founds one where the world came (line 6); a walk whose meeting's read is then right has closed. No setting is chosen: every landmark, trigger and hand is set at its trigger and dies at a miss. Its clock ticks after a place whose symbol's pace ticks; it carries from unit to unit in its hand and reads each unit on. A pace is the navigator's own store, ticking until worn: at a unit's first read the tick before it is one deeper where the world came to the read, one shallower where it came to the place before (lines 5 and 6). One at a time is entered and carries her count, and only its landings wear. The entry is read from her state at the trigger: the navigators one arrival of it sets are an instance, resolved when it is heard again, its winner the walk that closed right longest; each read beside a landmark's place is a contact to the last winner it saw (line 6) with a depth at the trigger, one more where the navigator it reaches closed and one less where not (line 5), so every read is judged on the same instances; the reads deal their depths onto the navigators their confirmed contacts reach, and the largest pile enters and keeps the entry while it lands. Nothing is multiplied, and an expert is a contact founded where it saw a winner. The adjoint, at read-out: where the entered navigator is a moved hand and reads a unit it never read where the world judged it, one other moved hand carries every such unit of the passage, each through it, the entered hand's own move, and back by its deepest landing on what that gave; the hand whose loops' weakest leg is strongest, then with the most loops, carries them. | She writes back items she never heard, forward or reversed (by symbols, or by units such as a space and a letter), after a dozen lines, at any length the ring holds, if the world gave her the turn while she learned. Where two kinds of line share a trigger, a read that tells them apart enters a navigator for each. A move learned on one class is written on a class it was never shown on, where another learned move maps the two classes. |
| Places (proposed, experiment 12) | An adding machine's wheels: Pascal's, a wheel a place and a carry where a wheel passes nought; Leibniz's, a product by passes. A card sorter's passes (Hollerith's: a column a pass, the lowest first). A text search's count of matches, left to right and none overlapping, and a linear search's first index. The operation picked by fit from a fixed set (program induction), kept while no answer contradicts it (a version space). | The wheel is not given. At each line the world answers, every landmark heard before the turn keeps a family: for the symbols just before the turn and just beyond the landmark, one landing, the answer's last symbol, worn by line 5. A unit is a symbol whose landings move nothing they hold; a full cycle is one whose moves lead from the unit back to it through every symbol the unit holds; the first family with both is the class, and the step is the full cycle whose ring the heard answers missed least ("3", "7" and "9" close the ring of ten too, but their carries miss). A symbol's count is its steps from the unit. Places are read back from the turn, a place a symbol, so they align with no mark. A landmark holds no symbol of the ring; it separates its stretches (runs of the ring's symbols: one between it and the turn, the rest wherever it recurs right beyond them) or heads them (every one between it and the turn, on its own line). They meet in one of the ring's own moves, turned, turned back (the stretch with the landmark beyond it dealt the other way round, counted apart, never signed) or scaled (each count of a place passes the whole other stretch, shifted by its place), or they are swept: laid on the rings by their counts and met in the order the brush comes to them, ring 0 first, each lap keeping the order the last left (or the last of them is taken). Or it encloses a passage (any symbols between the one just beyond it and that symbol's last place on its line), whose symbols arrive on the ring one count each, the ring's own time, or which the ring counts each time it lies where the passage that symbol enclosed first on the line arrives (line 3: whatever lies where the brush arrives has met it). Or it follows its stretches (the one between it and the turn, then those before it on its line, in the order heard), and the ring counts those that arrive before the first that meets the one it follows. A way is kept while it agrees with every answer its reading was tried on; the counts on ring k lap onto ring k + 1 as in experiment 2, those dealt the other way lap back, and she writes the rings from the top down, with what the world wrote before and after its answers' stretch. | Sums, differences and products of lengths and pairs she never heard, in a radix and a script she was never given. |
| Pieces (proposed, experiment 13) | Head-driven grammar: the head of a phrase decides the agreement and a relative pronoun opens a clause, with a lexicon of each head's forms. A substitution key learned from known plaintext, one pair at a time. A key kept while no answer contradicts it (a version space at each key). | No word is given a class. Pieces are the runs between places of the symbol the brush meets most. Each piece that starts a clause keeps keys: for a later piece, one landing, set at its first wear and let go for good at the first answer that contradicts it. A determiner or an adjective is skipped because its key was contradicted; the first later piece whose key stands is the clause's slot. A piece splits a line where the clauses it starts number the answer's pieces on every line it was heard on. The clauses are read back from the turn, so the last clause's verb comes first. A family's way is the slot (one piece a clause) or each (every piece), whichever agreed most. | A verb agreeing with a head noun across any phrases after it, a tense set by an adverb, clauses nested deeper than any heard, and a whole line moved to the plural. |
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
[`reference/OUTCOMES.txt`](../reference/OUTCOMES.txt) exactly.

| Experiment | Set up | Outcome derived |
|---|---|---|
| 1. Two rings | Rings A and B are each moved one place a tick. Once a turn A sends one count to B by a contact of depth one. | Where B makes a whole number of turns between one count and the next (lengths 6 and 7, 13 and 7, 9 and 5), the counts land the same distance ahead every time and the contact is deeper by one each turn: depth 600 after 600 turns. Elsewhere (5 and 5, 5 and 7, 4 and 6, 7 and 5) the distance changes every turn and depth never passes one. Every count is still met. |
| 2. Carry | Three rings of ten, each with one way out and nine rests. Learning off. N counts enter. | The brushes read the last three digits of N. For N = 347 the rings take 347, 34 and 3 arrivals and hold 313, 31 and 3 counts: none is lost. |
| 3. Deposit | A thousand contacts; piles go through one. | Depths change on that one contact and on no other. Measured in C: 26 to 38 ns a step from a thousand contacts to a million (before roads were kept; [the build's order of work](https://github.com/brandonrdug/holonics/blob/8d019d50/law/README.md), step 9). |
| 4. Address | A clock ring of 35 rests hears a start mark and a string. Then the clock is set back, the boundary is let go, and the clock is ticked. | Each rest takes a contact that reaches the next symbol. A string of 31 symbols is written whole, and reversed when the clock is ticked the other way. After 40 symbols the first five places hold the 36th to the 40th. A string heard twice survives one hearing of another; heard once, it is replaced. |
| 5. A loop | Rings in a loop, each moved one place a tick, each with one way out. One count is put on the loop. | Rings of equal length hold the count from most starting positions (three of seven: 44 of 49; two of ten: 10 of 10; four of six: 183 of 216), each contact deeper by one a lap. Rings of 5, 7 and 9, or of 4 and 6, never hold it. A loop closes when every ring on it makes a whole number of turns in a lap. |
| 6. The boundary | One contact and the boundary alone; its first guess is a symbol the world never says. Each turn a pile goes through it and the world says the script's next symbol. | The world says b four times, then c eight: 7 of 12 counts are met and the contact ends on c at depth five. b six times, then c six: 5 of 12, ending on c. b three times, then c and b in turn, piles of two: 12 of 24, holding b. b twice for each c: 11 of 18, holding b at depth six. |
| 7. In step | One ring, and one contact that reaches each of its places at depth one in the order the brush comes to them. A pile of one count goes through it each turn, and nothing else moves the ring. | Every count lands where the brush comes. After fifty laps on rings of 2, 7 and 35 places the contact holds every place, each at depth fifty. |
| 8. Listening and writing | The boundary alone. She hears a string some times and a prompt, then writes, as the section above states. | A road is born for each road that comes to a symbol with no way on, so the roads grow one symbol longer with each hearing. Heard four times, "ab" gathers all 9 counts into one pile and she writes "baba...". Heard three times, "abcb" from "a" writes "bcbabcba...". "copy this string whole, please." from "c": heard once, "olease.colease."; twice, "oplease.coplease."; eight times, the string whole. Heard twice, 30 of 63 symbols were expected against 6 of 32, and the largest pile is 32. Every count heard is kept on a place. |
| 9. Two back | The boundary alone hears "abcdbe" four times, then "ab" or "db", then writes. | She writes "cdbeab..." after "ab" and "eabcdb..." after "db": b keeps a road for each road into it. |
| 11. The return (proposed, [`RETURN.txt`](../reference/RETURN.txt), [`KEPT.txt`](../reference/KEPT.txt)) | Experiment 4's clock of 64 places with no experimenter's hand: navigators stand beside its brush. Twelve lines, each heard once: the world says an item, lets the brush go, then says the item again (or reversed) and a line's end. Then an item she never heard, and the world lets go. No symbol marks the turn. | All ten unheard items are written whole, forward or reversed, from "q" to "whisk", longer than any line heard. Each is entered at the turn as the navigator over the passage from the line before's end to the turn, on or back, whose meeting's read has founded a road to the line's end: its stop. Heard unbroken (the world never letting go until the prompt): none. Walks that never meet: nothing written, since no walk closes and none is entered. The clock alone writes nothing, and the boundary alone writes no item whole. Heard mixed ("c:" and "r:" lines), 10 of 10 forward and 10 of 10 reversed: reads beside the landmarks' places at the turn tell the kinds apart. A navigator reads what lies on the place it comes to (the count the last lap left there, replaced each lap, nothing deepened): heard two, four and eight times, 10 of 10 both ways, on the 64-place clock and on a 97-place one. Reading the place's reach instead (set aside), heard twice on the 64-place clock: 3 of 10 either way, because a clock place that met one symbol on two laps is deeper and holds it against the new passage; on the 97-place clock, coprime to the lines' 92 symbols, forward holds 10 of 10 through four hearings and reversed falls to 1 of 10. With every count kept, the entered navigator's landing is the count lying on the place it read, lent: the world's next arrival sends it back, right, wrong or let go, and only her writing moves it, to the place the clock stands. Every row and the panel are written alike, the ledger kept every arrival (twin: a Petri net's read arc). Left lying where it landed, it drains the panel: on a miss none whole, on a hit 22 of 32 reversals. On the older engine's 32 lowercase copies and 32 reversals ([`MOVES.tsv`](../reference/MOVES.tsv); line L wrote 25 and 30 whole), after 24 lines of both on digits, the world letting go after each item: 32 copies whole (items 136 of 136; a walk on is set where its landmark was first heard since the world let go, so a "y" in the item does not move it) and 32 reversals (162 of 162; by one-place units none, 19 of 162): the world reverses units of a space and a digit, and the walk back from "reverse" wears its pace at the space on the first reversal line, so it walks back across those units, each read on; four of them hold an "e", which moved a bare "e" landmark into the item, and are written whole since the landmark "se" (the road "e" came by) closes as long and is deeper (28 before, December 8). Reading the reach, none whole. |
| 12. A number's places (proposed, [`PLACES.txt`](../reference/PLACES.txt)) | Sums, differences and products in radix seven, its digits seven letters whose byte order is not the ring's: every pair of one place each way (no difference below nought) and 21 pairs of two places, then 24 lists of two to four numbers as `sum(...)`, `max(...)` and `asc(...)` (answered `[...]` in order), then 24 words of 1 to 20 letters (none the ring's) as `span('...')` answered by their length, 24 words of 3 to 12 of the letters "acd" as `'...'.tally('x')` answered by how many times x lies in them, and 24 lists of two to six numbers as `[...].find(x)` answered by the first place x lies at, each line the prompt, the world letting go, a space, the answer and a line's end; heard twice. Then prompts of three and four places, lists of four two-place numbers, words of 21 to 28 letters, tallies over 15 to 22 letters and finds at the 8th to 12th place, she never heard. | The class is located at the 109th line, the road " +" its family and "q" its unit; the ring qbwejoh (step "b") at the 112th, where the five other full cycles miss 66 to 79 of about 95 answers. " +" turns (96 of 96), " -" turns back (76 of 76), " *" scales (97 of 97); "s", "u", "su", "um" and "m(" head a list and turn (48 of 48); "x(", "ax", "ma", "x" take the last swept and "c(", "sc", "as", "c" sweep (48 of 48); "n(" encloses the word and counts its arrivals (48 of 48); "y(" encloses the letter and counts where it meets the word arriving (48 of 48); ".", "d(", "fi", "in", "nd" and the rest of "find(" follow the number and count those arriving before it is met (48 of 48). The unheard prompts: 8 of 8 sums, differences, products, list sums, maxima, sorted lists (two-place numbers: the sweep crosses two rings), lengths, tallies and finds (indices of two places). With any other full cycle as the step, or the ring given by the letters' byte order (an adding machine's wheel taken as given), no landmark keeps a way and nothing is written. |
| 13. A line's pieces (proposed, [`PIECES.txt`](../reference/PIECES.txt)) | A made-up language: six nouns with their own plurals, each noun's verb (two nouns share one) in the singular, plural and past, and its verb on another; determiners "ko" and "ta" singular, "mu" and "ri" plural; three adjectives; "ad" and "ib" before a phrase. A phrase with up to two phrases after it, answered by its noun's verb; "pa" (past) or "nu" (now) before it, answered in that time; a phrase with one or two "xe" clauses after it, answered by each clause's verb on another, the last clause first, then the first noun's verb; "plo" before a phrase, a verb on another and a phrase, answered by every word moved to the plural. 144 lines, heard twice. Then prompts she never heard: three phrases after the head, two after a tense, three clauses, plural pairs never heard together. | Pieces cut at " ", the symbol met most. "xe" alone splits. The determiners and adverbs map by the slot, "plo" by each; 42 keys kept, 27 contradicted (the determiners' and adjectives'). Agree, tense, nest and plural 8 of 8 each. Keys worn by line 5 instead of kept while uncontradicted (let go at nought and set again): the slot falls on a determiner or adjective, agree 2, tense 3, nest 0 of 8 (plural, a key a word, 8). Every line one clause: nest 0 of 8, the rest 8 of 8. Pieces cut at the second symbol met most: agree 3, tense 4, nest 0, plural 0. |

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

**Why counts keep their road.** Until December 7 whatever met at a place left as one pile by its one contact (rule `merged`, which
prints every earlier outcome). A brush moves for every arrival whatever sent it, so once the meeting merged the roads, nothing two
back changed what she wrote: on the boundary alone, the latest successor of each symbol round a cycle, however often she heard the
string ("ole.cole." from "c", "baba..." from "abcb", "eab..." after both "ab" and "db"). Roads are born only on the boundary while
listening, so no line of experiments 1 to 7 changes. A count keeps its road back to its last wrong turn, and no further.

**Why line 6 holds one continuation.** Letting a miss also reach where the brush came, beside the places held (`several`),
leaves experiments 1, 5 and 7 as they are. In experiment 4 a string heard twice no longer survives one hearing of another. In
experiment 6 it follows a change sooner (10 of 12 met after b four times and c eight, and after b six and c six; the law, 7 and
5) and loses a steady mixture (8 of 24 where c and b come in turn, 6 of 18 where b comes twice for each c; the law, 12 and 11),
ending with b and c at one each: each miss on one place is the other's hit, so neither deepens. One continuation keeps what was
confirmed until misses wear it away.

## What this does not settle

- **Whether prose comes.** Counts keep their road, so what came two back and more changes what she writes (experiment 9), and a
  string heard often enough is written whole (experiment 8). A ring's brush still moves for every arrival whatever sent it, so
  an inner ring keeps a phase, not a road. Roads are born only on the boundary; how two roads that share a symbol are compared,
  and how one is let go, is open (a picked rate is not used).
- **Births.** Which way a rest on an inner ring first reaches (a rest on the boundary reaches the next symbol heard; in
  experiment 4 the clock's rests reach the boundary by fiat), contacts between inner rings, new rings, and what sets a ring's
  length.
- **Writing a record whole.** Her first run on the older engine's world records wrote 0 of 1,249 panel rows whole, and so did the
  same run with counts keeping their road (step 8 of the README). Those records set a literal `=` between a question and its answer
  and every prompt ended on it, a sign of the task's notation standing where the turn falls; no world or panel of the law carries
  one (December 8). She turns from listening to writing where the world lets the brush go, and nothing else marks it. Experiment 11
  (proposed) gives a record back by navigators (the navigator row; the turn itself is a trigger and a landmark). Its landing is a count
  the world brought, lent by the place it read. On her first run's world, the world letting go where its records set "=", it
  writes 1,163 of 1,185 rows: copies and reversals of digits, capitals and brackets (96 and 96 of 128); of lowercase letters, a
  class no line of that world copies or reverses (32 and 32 of 32); terrain's
  (32 of 32); code's slices (`"ilwrm"[::-1]`, 32 of 32), each walked back from the item's closing quote to its opening one by an
  inner navigator, set at its trigger over the passage between where its landmark was first and last heard since the world let
  go; close of digits, capitals and brackets (96 of 96: the item reversed, each unit's mirror in its class) and code's upper
  (`"fbly".upper()`, 32 of 32), by the moved hand; close of lowercase letters, a class whose mirror that world never gives (27 of
  32: "close q x" " c j"), by the adjoint; every sum, difference and product, plain, terrain and held (432 of 432, every prompt unheard), by a
  number's places (experiment 12: the ring of ten located at her 3,773rd answered line of 54,000, unit "0", step "1"; " +",
  " -" and " *" agree with every answer after it), and code's sums (`sum([9, 9, 3])`, 32 of 32: "u", "su", "um" and "m(" head the
  list and turn, 2,790 of 2,790) lengths (`len("csiecc")`, 32 of 32: "n(" encloses the quoted word, its letters arriving on
  the ring of ten), sorted lists (`sorted([9, 5, 2, 8, 1])`, 32 of 32: "d(" and the letters of "sorted" head the list and sweep)
  maxima (`max([7, 2, 9, 2])`, 32 of 32: "x(", "ax", "a" take the last swept), counts (`"vkkv".count("k")`, 32 of 32: "t("
  encloses the letter and counts where it meets the quoted word arriving) and indices (`[3, 6, 2].index(6)`, 32 of 32: "ex",
  "nd", "de", "in", "." and "]" follow the number and count those arriving before it is met), each 2,790 of 2,790: all 256 code rows,
  where the older engine wrote 226 to 230; and all 64 sentence rows (older engine 29 to 44), by a line's pieces (experiment
  13: pieces cut at " ", "that" splits (two pieces cut in the first lines, before " " was the symbol met most, count as
  splitting too and are never heard again), each determiner and adverb keys its clause's first standing piece, "plural"
  keys every piece): a verb agreeing with its head noun across the phrases after it (16 of 16), in the time its adverb sets
  (16), one verb a nested clause, the last first (16), and a line moved to the plural (16); no terrain close. The adjoint (December 8): the case map learned on
  code's upper lines carries close's capital mirror to lowercase and back; one hand carries a walk's whole passage, chosen by its
  weakest loop, since a hand that moved a few letters deeply, or a scatter of shallow ones, carries single letters elsewhere (3
  of 32 letter by letter). The five lost hold "s" or "e", or one unread letter: close's hand, set at "cl" (the road "l" came by),
  reads "ose" back while the world writes the next record's "clo" forward (records come in runs of six), so its own store moved
  those letters. It needed the landmark known by its road: close's bare "c" walked the "c" of "cat" on sentence lines and moved
  each subject's last letter to the verb's space ("n" 1,489 deep), so no lowercase letter was one it never read. Known by its
  road, the landmark multiplied the hands that close on a close line, some meeting a landmark in the line before's answer and
  reading "close" backward as the next record writes it forward, so the winner flipped and no junction to close confirmed (close
  96 to 0); a junction confirmed where the navigator it reaches closed, not only where it won, kept it (her first run at 1.59
  million lanes and 10 minutes, was 25 seconds). The moved hand (December 8): beside each navigator stands its twin over the same passage,
  on its unit twin's pace, whose landings every walk of it wears (line 6: worn to nought a landing reaches where the world came,
  the unit itself included; a landing on its unit holds no depth, so an item that comes back unchanged teaches it nothing), and an
  instance's winner is a walk of the unit hand if any closed, else of the moved hand (fewer moves first). Before it the map could
  not be learned: only an entered walk wears, only a walk that has closed is entered, and close shares the reversal's navigator by
  its "e". Its moves are a substitution learned from cribs, keyed by the symbol read (twin: a known-plaintext attack on a
  substitution cipher); with every walk of the moved hand counted as long as it ran, one that ran past a toy reversal's line end
  learned the next line's first letter and won (moves panel 28 to 16 of 32), hence fewer moves first. The two products by "* 0",
  the item's last digit, were an accident and are gone. It wrote 4 before four rules
  traced there (December 8): a navigator is set only over a passage that crosses no turn and holds a place, a read deals its own
  junction's depth onto the navigator it reaches (one depth for a read's position was worn by every kind), and a meeting's road
  is worn by every walk that comes to it (one founded on a sentence and worn only when entered never let the reversal close). It
  wrote 224 before a fifth: a landing that lies on its unit is the navigator moving what it read, one move for every unit, held
  by the navigator's own depth (twin: one counter tied across a substitution's unmoved entries). Each held a depth of its own from
  one, so a wrong entry at a code line ("py" in a string reads as in "copy") moved a lowercase landing that no line moved back. With
  every count kept (her landing lent by the place it read) she wrote the same 444 rows whole before the adjoint, the ledger holding at each of 1.55 million
  arrivals; the C keeps it too (`experiments kept`). A walk that reads a place's wiring goes stale once the ring laps (what agreement deepened is a rhythm); one
  that reads what lies there, the last lap's count, does not. Not yet derived: a passage longer than a lap
  (order across coprime rings would be residues); telling two kinds of line apart that share a trigger by more than a read beside a
  landmark (sums, agreement); a pace worn back to ticking; a walk that stops at its record's end rather than reading into the
  next (the five lowercase closes lost); a map that carries to a class with no learned move into a class that has one (the adjoint
  needs the case map; each class a ring, the mirror its half-turn, the November 17 digits' wheel, would need none). Depth chooses only among stores judged on the same events: one depth a
  navigator, or the deepest of many junctions, let a read judged at every place outvote one judged once a line, and one contact
  dealing a turn's one count picks by its rotor's place, not by depth (three derivations of December 8 failed so); the entry is
  judged on instances, as December 3's walkers chose by survival. The stop (December 8): a walk back set at its landmark ran past
  its item, its misses on the next line wearing landings never confirmed ("tusk" came back "khut"); one meeting its landmark at the
  line before's end loses on hits alone to one meeting a letter further back, and with every landing worn the forward walk wears on
  the reversal lines (mixed 7 and 8): so the winner is a closed walk, and the meeting's road is founded by any walk and worn only by
  the entered one. A miss sent back to lie where its road leaves, the returned share in counts, holds reversed items at 7 of 10 from
  two to sixteen hearings and loses forward ones as hearings grow (7 to 1 of 10).
- **Dying.** Counts are conserved, so a pile on a loop fades only by being held on rests, by merging, or by leaving at the
  boundary. No decay rate was added, because a rate is a picked number.
- **Waiting and going back.** A count that lands where the brush does not come waits there. That is what gives a ring its memory
  in experiment 4 and its carry in experiment 2. Going back would be a navigator's hand (experiment 11): forward in time, back
  across the places a passage left. A count going back to its sender is derived only for a navigator's
  landing (experiment 11): left lying where it landed, it drains the passage.
- **A wide boundary.** The world sets one brush a tick, so the step moves about one pile at a time (`reference/WIDTH.txt`).
  Setting many receptors at once gives the media width, about 60 piles a frame on eight receptors (experiment 10, proposed,
  `reference/WIDE.txt`). Writing by the first count to land takes the receptors' order as a direction (a bar moving right is
  written in 7 frames of 8, moving left in none). Writing that picks nothing, every landed count going on, does not: after 8 laps
  with neighbours reached, about half her counts on "#" stand where the bar is, moving either way and for two bars crossing (a
  quarter by chance), but a pass's remainder still follows the receptors' order (100 of 186 moving right, 86 of 165 for its
  mirror). Dealing places reached at one moment together, a remainder too few for them waiting at the contact (chip firing),
  makes a stream and its mirror give the same lines, but over 128 laps it freezes about 7 of every 8 counts entering as
  remainders on roads seldom fed again, while the listed order reaches the same share on the truth (77 to 79%) and its two
  directions draw together. Line 1 keeps the order places were taken in; places taken in one instant are still open.
- **A number's places** (experiment 12). The eight ways are given, as the ring's own moves and its own time; she finds the
  ring and which way each landmark takes. One ring is located, the first class found; a ring for letters (close's mirror is a
  turn about a class's centre) is not. The families read the world's answer to its line's end, which writing, a heading and an
  enclosing landmark also stop at. A way is kept only while no answer contradicts it: a share of agreements kept "m" (sum and
  max lines) and " s" (sum and sorted) by coincidences where the sum equalled the answer, and they wrote sums on max and sorted
  rows. So a world with noise in its answers keeps no way. Sentences (a verb's form by its head noun, a noun's by its
  determiner, a tense by its adverb) are none of the ways: what agrees there is a class of words, not a number. A
  product of two stretches of several places is derived (each count passes the whole other) and never heard. A lead longer than
  eight symbols is not kept.
- **A line's pieces** (experiment 13). Pieces are cut at the symbol met most, so a script with no such symbol (or one whose
  words run together) has none; a word whose forms depend on two others at once (a verb by its head noun and by a tense) is
  keyed by whichever piece starts the clause, so a tense keys its nouns afresh rather than combining the noun's verb with its
  past. A key is let go for good at its first contradiction, as a way is in experiment 12, so a world with noise in its answers
  loses its keys. The two ways (one piece a clause, every piece) are given.
- The cost of the card's sweep.
