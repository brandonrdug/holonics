# The network as a library

The machine is one C library with a half that runs on the card. [The concept page](CONCEPTS.md) states the medium and its plain
twins; this page states how the library is cut into modules and what each owns. The machines that came before it are whole at
their commits: the Rust engines at [`8d019d50`](https://github.com/brandonrdug/holonics/tree/8d019d50/crates), and the ring step
(`src/step`, its store and its experiments) with the Witten-Bell machine (`programs/machine.c`) at
[`afa50c33`](https://github.com/brandonrdug/holonics/tree/afa50c33).

## The modules

Each module is a directory of `src/` holding one header and its C; a module's kernels sit beside its C. Programs in `programs/` are
not part of the library: each runs the library and prints lines that a file holds. `reference/` holds the slow, obvious arithmetic
that derives those lines first.

| Module | It owns | Its mathematics | Used by |
|---|---|---|---|
| `number` | A value as a class on a graph of places: its width, widened by need; closing edges (a path Z/2^n, a ring Z/(2^n - 1), a twisted ring Z/(2^n + 1), coprime rings), each reduction returning its winding; release with its remainder; a refusal for a value that does not fit; pools grown to the next Fibonacci number. | Positional and mixed radix (Knuth, vol. 2) | everything |
| `planes` | Plane k holds place k of each count. The Hold compares candidate positions in blocks on the processor. The same arithmetic runs over strided planes on the card. | Parallel carry, a + b = (a XOR b) + 2(a AND b) | `hold`, `programs/numbers.c` |
| `card` | The card's half: the driver opened at run time, memory, copies that wait or do not, launches, and the stand-in that runs each kernel's C on the processor (`card=here`), so the card's lines are checked on any machine. | | `simplex`, `hold`, `ring` |
| `cores` | A crew of threads, one pinned to each physical core, that runs a phase's parts at once, each part owning what it touches. | Bulk-synchronous phases (Valiant) | `hold` (a length of stretch on each core) |
| `simplex` | The medium: the complex of contexts, its counts of counts, the wave, division, stretches of what it last heard and what the level above lends as junctions of their own, the writer's one carried remainder at the mouths, places of a world heard at once in moments, each its own wave through the one medium and its own stretches; and on the card the face sweep, hearing in moments (the medium laid there with each place's stretches and what is lent it; a lane a place, a chunk of a junction's edges, an asked edge, a count met against its vertex's top; the tubes in rows as long as their junctions need; a run outgrown let go for the next of its room), and, while she writes, the deal over every port, its drives and the mouth's running sums. The one door for what the nearest past cannot hold: a knower's saying, a tilt a symbol, told to the wave as a junction lent for a moment (the flow as it stands by the tilt less the least tilt), met before the contexts, the last told first, its tube learning how far the saying is trusted (on the cores; not on the card). Distinct historical places can support the same exit through the [spelling path](../research/READERS.md#what-survives-a-cut). | Interpolated Kneser-Ney over a data-grown context set; a cache model of the recent window (Kuhn and De Mori, 1990); an asymmetric numeral system's coder and decoder as the mouth (Duda, 2009) | `holarchy`, `hold`, `ring`, `programs/simplex.c`, `programs/waves.c` |
| `holarchy` | Levels of the medium: a unit of a level ends where its certainty halves and is one symbol of the level above; the units named in a tree of runs; writing dealt by the top level and spelled down, level 1 tilted by the class its hold keeps and weighed by what the letters expect of each unit's first letter, and every level above the bottom by stretches of what it last heard; level 1 lending those stretches down to the letters as junctions of their own. Places at every level: each place's run, units and lendings its own, the units a moment's places close the next moment above, every level laid on the card, and the places' lendings worked on every core at once. Knowers of the bottom level, which hear what her place hears and whose sayings are told to its wave; and saying: one bottom symbol a moment from the bottom's wave, lent and told as when she hears, every level moving on and nothing learning, the lendings moving on with her own units. The class held as she says, a knower of her letters told whole: each next letter's chance under the class over its chance under the ground. Binding: registers of her choices (a span of letters each under half her wave), each by its role (its place since the last rest), edges from a role to the context where a span begins its letters again, kept while worth their names, and at a kept edge the register's letters told at her place, learned at every place beside the card's moment. | Harris segmentation (1955); hierarchical context models; a word cache over a letter model | `programs/holarchy.c`, `programs/rings.c` |
| `ring` | State that turns, state that holds a count, and a class held across a whole turn: counters, every pair of kinds weighed by its span and then by what its level saves, the kept pairs sharing one word of what is open, a letter of it let go by the odds that it never closes; steps, every kind stepping a state on one line by an amount of its own, solved from what follows a kind that reveals the state and kept by what they foretold; rings of every period tried at once, each kept when its table of counts says what it counted in fewer places than without its phase, cascaded by carry into a place; what each ring holds under its head; figures, classes of whole turns founded and joined by score, their shares reaching a symbol through a junction; rings kept above the turn, whose phases deal the figures; the mouth's carried remainder taking what she hears and picking what she writes. The counts lie on the card and whole turns are scored there at their carry, a batch a launch where the world is heard unsaid. The counters, the steps and the rings as knowers of a medium's symbols: the first two tell a tilt, the rings lend a share; the steps learn only inside a run of stretches that each hold the revealing kind once. Names: a symbol that is no kind of the rings' rests them, each figure counts the symbol its turns began after and the one that followed, and the rings' second saying forbids a pixel or a name where her counts never saw one. | Periodicity by description length; a mixture of templates over a raster | `programs/rings.c`, `programs/holarchy.c` |
| `hold` | A class spans successive units of one interval. A description-length competition selects the span and its partition. Path membership can be stored as bits over a shared ordered alphabet. Growth uses the cores or the card. The [ordered receiver](../research/READERS.md#what-survives-a-cut) uses the same saved intervals to test proposals from distinct places. | Divisive clustering under MDL, Markov chain over block classes, conditional successor counts | `holarchy`, `programs/hold.c` |
| `athena` | [The saved learner](../research/READERS.md#preservation-in-a-saved-learner) owns the two levels, Hold voice, counters, steps, binder, rings, comparison reader, entrance clock and gate. The instance supplies one wiring. The laboratory can supply alternative knowers. Each state walk visits the ledger and every organ. The panel measures the answers separately. | | `programs/athena.c`, `programs/holarchy.c`, `programs/panel.c` |
| `transport` | [Ordered contacts and the second reader](../research/READERS.md#contacts-clocks-and-the-second-reader). The instance reads comparisons beside the figures, tests them blind, and scopes the vote by observed entrances and exits. Other transport studies retain their laboratory interfaces. | Second path signature, margin updates, prequential likelihood ratios | `athena`, `programs/transport.c`, `programs/holarchy.c` |

Beside a module's own C, some modules hold files of their own:

| File | It owns | Used by |
|---|---|---|
| [`holarchy/exposure.c`](../src/holarchy/exposure.c) | Local time and the cost of changing a forecast: the entrance clock, its review of a register, and a boundary recovered from the two margins of a return | `holarchy`, `ring` |
| [`holarchy/recurrence.c`](../src/holarchy/recurrence.c) | A unit read by its distance to the next equal unit, so equality patterns are compared apart from the names in them | `holarchy` |
| [`holarchy/prerequisites.c`](../src/holarchy/prerequisites.c) | Compression on an earlier configuration: a constant table against one or two earlier bits | `holarchy` |
| [`holarchy/actions.c`](../src/holarchy/actions.c) | Local changes and the conditions under which they compose | `prerequisites.c`, `programs/transport.c` |
| [`holarchy/runs.h`](../src/holarchy/runs.h) | The ordered run trees the levels, the registers and the exposure clocks share | `holarchy`, `hold` |
| [`hold/crossing.c`](../src/hold/crossing.c) | Conditional evidence on either side of a level-one unit: the frame a crossing completes | `hold`, `holarchy` |
| [`hold/impedance.c`](../src/hold/impedance.c) | Measurements of directed neighbors, role bits on both sides and the following units of an open phrase | `programs/hold.c` |
| [`hold/columns.c`](../src/hold/columns.c) | Occupied classes at a word, a prefix or a transition from another class. The [address](../lean/HolonicsResearch/HNN/ClassAddress.lean) is the number of earlier occupied columns. | `hold`, `holarchy/locale.c` |
| [`holarchy/locale.c`](../src/holarchy/locale.c) | Current divisions of the hold projected through distinct spelling supports, with a separate account for endings | `holarchy`, `simplex` |
| [`transport/comparison.c`](../src/transport/comparison.c) | An edge holding one comparison and its opposite, read at once; the most widely preferred label wins | `hearing.c`, `cohort.c` |
| [`transport/hearing.c`](../src/transport/hearing.c) | The second reader's grant: a share of the other reader's only where it has paid for the distinction | `athena` |
| [`transport/relation.c`](../src/transport/relation.c) | A reduced basis on paired charts with one positive denominator; the lost directions spanned by the second chart's pivots | `hold/crossing.c` |
| [`transport/live.c`](../src/transport/live.c) | The row of the area at an occurrence, A_i(b) = #(b after i) − #(b before i), scored against its neighbouring contacts | `programs/transport.c` |
| [`transport/alignment.c`](../src/transport/alignment.c) | Delay as a hypothesis about which observations can constrain one another | `programs/transport.c` |
| [`transport/cohort.c`](../src/transport/cohort.c) | Ownership of a recently learned update changed for future responses only | `programs/transport.c` |
| [`transport/recall.c`](../src/transport/recall.c), [`voice.h`](../src/transport/voice.h) | Receivers clocked by a crossing of the holarchy: the part of a context's future that depends on when a symbol last occurred | `programs/transport.c`, `programs/holarchy.c` |
| [`card/kernel.h`](../src/card/kernel.h) | What a kernel sees on the card, and the same file compiled for the processor's stand-in | every `<module>.card.c` |

## The library's nouns and the elementary objects

[agent-inferred, December 17] [The elementary objects](ELEMENTARY_OBJECTS.md) were stated against the Rust engines; the C library
has been written since December 9 in nouns of its own. This table reads each of them as a chart of an object. It is a reading, not
a proof: no Lean statement ties the C library to the objects yet, and the last column names the Lean owner of the object alone.

| The library's noun | Module | The object it charts | The object's Lean owner |
|---|---|---|---|
| port: a symbol's vertex; the ports hold all of the pulse | `simplex` | Port, an interface carrying flow; the pulse is the flow, kept whole at every junction | [`Holon/Port`](../lean/Holonics/Holon/Port.lean), [`Holon/Dirac`](../lean/Holonics/Holon/Dirac.lean) |
| complex of contexts; a face firing where both its legs are active | `simplex` | the oriented complex and its incidence; a coincidence is a pair contact | [`Holon/Complex`](../lean/Holonics/Holon/Complex.lean) |
| counts of counts and their discount | `simplex` | Constitution: what an element stores | [`Holon/Element`](../lean/Holonics/Holon/Element.lean) |
| tube: what a class of junctions holds of the wave, credited by the returning flow | `simplex` | Deposition: the constitution changed by the covector that reached that locus | [`Objects/Deposition`](../lean/Holonics/Objects/Deposition.lean) |
| the wave from the deepest context to the ground | `simplex` | a motion the law admits | [`Holon/Law`](../lean/Holonics/Holon/Law.lean) |
| the mouth's carried remainder, its place on the circle and its quotient | `simplex`, `ring` | Navigator: phase, winding and carry | [`Geometry/PhaseCarry`](../lean/Holonics/Geometry/PhaseCarry.lean), [`Holon/Navigator`](../lean/Holonics/Holon/Navigator.lean) |
| hearing and writing: one map crossed two ways, the boundary clamped or free | `simplex` | Source and Receiver joined at ports | [`Foundation/Holon`](../lean/Holonics/Foundation/Holon.lean) |
| unit and level: a run cut where certainty halves, one symbol above | `holarchy` | Grain; restriction to a coarser grain; tower | [`Holon/Restriction`](../lean/Holonics/Holon/Restriction.lean) |
| lending and telling through the one door: a share or a tilt | `simplex`, `holarchy` | a Receiver's reading returned at a port; a tilt is a Comparison, a ratio | [`Objects/Ratio`](../lean/Holonics/Objects/Ratio.lean) |
| hold: a class kept across a stretch; stretches of the units last heard | `hold`, `simplex` | Retention: a quotient that suffices for what is yet to be received | [`Objects/Retention`](../lean/Holonics/Objects/Retention.lean), [`Foundation/Standing`](../lean/Holonics/Foundation/Standing.lean) |
| ring: a period, a phase and a carry into the next ring | `ring` | Parametron ring; cycle; a place in mixed radix is a winding | [`Objects/Parametron`](../lean/Holonics/Objects/Parametron.lean) |
| figure: a class of whole turns | `ring` | Face: a receiver's reading of a cycle, with what it leaves unresolved | |
| counter and step: a count two kinds move, a state every kind steps | `ring` | Navigator of a count: winding with no period given | [`Holon/Navigator`](../lean/Holonics/Holon/Navigator.lean) |
| binder: register, edge and cut | `holarchy` | key and lock; address | [`Compression/KeyAndLock`](../lean/HolonicsResearch/Compression/KeyAndLock.lean) |
| place and moment | `simplex` | a receiver's section; epoch within an aeon | [`Aeon/Clock`](../lean/Holonics/Aeon/Clock.lean) |
| the card and the cores | `card`, `cores` | two realizations of one law | |

## The two media

The processor and the card are both parts of her: a few cores with deep caches, and thousands of lanes in warps of 32. The library
is C23 and clang builds both halves: a module's `<module>.card.c` becomes PTX that the driver loads at run time.

Today the medium's step is sparse: about twenty active vertices a symbol, a few thousand operations, 3.6 microseconds a symbol on
one core. Its one kernel, the face sweep (a lane a face, firing where both legs are active), checks that the card computes what the
processor does, and it is slower than the processor at this size, because it crosses the port every hop. The card's proper part is
the dense work that grows with the whole complex, not with one symbol: many places of a world heard at once. Three dense parts are: the hold's growth, every symbol of
every stretch at every length counted, squared, tested and scored on the card's lanes while the processor makes the fission's few
choices; her writing, where each letter a level writes deals the wave over every port it has. There the ground's and the stretches'
discounted counts before each port are laid on the card once, every port's share is a lane, the processor deals only the few
contexts on the wave's path and what is lent, and the mouth reads back a block's sums and then one block of drives; and hearing in
moments. Every place reads the medium as the moment began and their changes meet at its end in the places' order, so the medium is
laid on the card once (each vertex and edge packed in the binary places its fields need, laid again where one outgrows them, its
edges and faces in runs as on the processor, the tubes in rows) and each moment
is a score of launches: a place's path a lane, each chunk of a junction's edges a lane dealing them from the counts before it, each
place's stretches met before the ground, the counts added where edges were, each edge asked for placed by its own lane in the order
of the first place to ask, each face of a vertex's new run a lane merging its old and new faces, each count met against its
vertex's top, the new vertices numbered as the processor numbers them, and two reads back: how many chunks there are, and the room
the runs need and the mouth. A run a vertex outgrows is let go for the next run of its room, and a tube's row it outgrows is grown
there. Every level is laid so, and the cores work each place's lendings and runs at once between.
Either surface gives the same classes, writes the same letters and hears the same complex.

## What the Rust taught

Seven maps read the five crates on December 7, each claim at a line of `8d019d50`. What carried over: one number owner for both
media, sums whose results never hang on their order, refusals OR'd into a status word, and a port that does not make the card wait
on a readback. What did not: random draws and seeds, hashes that place an address, signed differences and sign gates, and silent
narrowing from 128 to 64 bits. The gate's `bounds` step reads the library for floats and draws.
