# The network as a library

The machine is one C library with a half that runs on the card. [The law](THE_LAW.md) states its one step; this page states how the
library is cut into modules, what each module owns, and what the older Rust machines taught about each part. Those machines left
`main` on December 7; they are whole at [`8d019d50`](https://github.com/brandonrdug/holonics/tree/8d019d50/crates), with the
page this one replaced ([the network, each mechanism once](https://github.com/brandonrdug/holonics/blob/8d019d50/docs/NETWORK.md))
and their two guides. A new idea changes a line here or nothing.

## The modules

Each module is a directory of `src/` holding one header and its C; a module's kernels sit beside its C. Programs in `programs/` are
not part of the library: each sets up an experiment, a world or a reading, runs the library and prints lines that a file holds.
`reference/` holds the slow, obvious arithmetic that derives those lines first.

| Module | It owns | Its mathematics | Built |
|---|---|---|---|
| `number` | A value as a class on a graph of places: its grain and its width, widened by need; closing edges (an open ray, a path Z/2^n, a ring Z/(2^n - 1), a twisted ring Z/(2^n + 1), coprime rings), each reduction returning its winding; release with its remainder, by one named rounding; a refusal word for a value that does not fit. One limb carrier for both media. | Positional and mixed radix (Knuth, vol. 2); the place complex and Smith normal form | [`src/number`](../src/number/number.h), December 7 |
| `planes` | Values held bit-sliced: plane k holds place k of 64 values on the processor, 32 on a warp. Add, compare and release run on every lane at once. | Carry as a boundary step, a + b = (a XOR b) + 2(a AND b); adders as bracketings of one carry (Kogge and Stone; Brent and Kung) | [`src/planes`](../src/planes/planes.h), both media, December 7 |
| `group` | Rings Z/d with a step that keeps its winding; products of rings and the Chinese remainder theorem with mixed-radix reconstruction; the dihedral reading of a ring (a rotation is the brush, a reflection the return); the twisted ring; shears. | Cyclic and dihedral groups; Krohn and Rhodes for machines; [`RadixItinerary`](../lean/HolonicsResearch/Mathematics/RadixItinerary.lean), [`ResidueStacks`](../lean/HolonicsResearch/Mathematics/ResidueStacks.lean), [`PairResonance`](../lean/Holonics/Geometry/PairResonance.lean) | |
| `graph` | Rings, places, contacts and reaches in pools linked by index and addressed by place, never by a hash; roads as the line graph; loops; classes by future; growth that maps the old shape onto the new. | Incidence structures, path algebras, Nerode classes, causal states (Crutchfield) | |
| `step` | The six lines: land, come, meet, go on, wear, reach; listening and writing. | [The law](THE_LAW.md) | [`src/step`](../src/step/step.h), December 7 |
| `navigator` | The return: navigators (trigger, landmark, hand) that walk a ring's passage between the landmark's place and the trigger's, one place an arrival on clocks whose paces are their own stores, units on or back, each read on, judged by lines 5 and 6 at the boundary, one entered; a navigator to a lane, the same lane steps on both media. | A pointer that moves by one (a queue read forward, a stack of fixed-width tokens read back); the induction head; key-finding by loop closure (the Bombe); weighted majority | [`src/navigator`](../src/navigator/navigator.h), both media, December 7 |
| `places` | A number's places: a ring located from what she heard (each landmark's family of the answers' last symbols, the unit that moves nothing, the full cycle whose ring the answers miss least), stretches read back from the turn, separated, headed or followed by a landmark, or a passage it encloses, its way (turned, turned back, scaled, swept in the brush's order or the last swept, the passage's arrivals, the times it meets another arriving, or the stretches arriving before one meets) kept while no answer contradicts it, laps carried place to place, the rings written from the top; a landmark and a candidate to a lane, the same lane steps on both media. | An adding machine's wheels (Pascal; Leibniz's passes); a card sorter; a text search's count and a linear search's index; the affine moves of Z/n; program induction over a fixed set | [`src/places`](../src/places/places.h), both media, December 8 |
| `pieces` | A line's pieces: runs between places of the symbol met most, held in a tree of their symbols; each piece that starts a clause keeps keys (a later piece's landing), kept while no answer contradicts them; a piece splits a line where the clauses it starts number the answer's pieces; per clause the first piece whose key stands (the slot) or every piece mapped, read back from the turn; a split, a way and the wear to lanes, the same lane steps on both media. | Head-driven grammar with its lexicon; a substitution key from known plaintext; a version space at each key | [`src/pieces`](../src/pieces/pieces.h), both media, December 8 |
| `cores` | The processor's half: a crew of threads, one pinned to each physical core, that runs a phase's parts at once; each part owns what it touches (a contact, a ring), so the result is the same on any number of cores. | Bulk-synchronous phases (Valiant); owner computes | [`src/cores`](../src/cores/cores.h), December 7 |
| `card` | The card's half: its kernels, the driver opened at run time, the port, the schedule that keeps both media busy, and the parity harness that holds the two halves equal. | | [`src/card`](../src/card/card.h): the port and its stand-in, December 7 |
| `store` | The state on a drive: tensors of counts with their shapes and their widths named in a header, written new and never over; each tensor packed at the width its largest value needs, none kept as nought; packed and unpacked on every core. | A value in the binary places it needs: a packed integer sequence, the first step toward succinct structures (Jacobson, 1989) | [`src/store`](../src/store/store.h), December 7 |

## What the Rust taught, part by part

Seven maps read the five crates on December 7, each claim at a line of `8d019d50`.

- **Numbers.** The older engine held a full number owner ([`number/`](https://github.com/brandonrdug/holonics/tree/8d019d50/crates/engine/src/number)): widths as needs, closing edges with windings, presets and a release with remainder. No code outside that directory called it. The field computed on raw `i32`, `i64` and `i128` with literal shifts, and the card on `__int128` and multi-limb carriers chosen per launch. Every module is written against `number`: one carrier for both media.
- **Rings and clocks.** Four families of period stood apart (fixed rings of 7, 9, 11 and 13; dyadic and triadic towers; pairs of primes; word periods). The navigator's clock kept its winding as an unreduced sum and reduced only to look up a phase, and it stepped by one plus a learned rate. `group` holds the one ring with its winding; a step size is a value, not a literal.
- **Carry.** A sequential scan over a strand on the host, a 128-bit atomic made of two 64-bit atomics on the card, and the closings' end-around carries are one operation. Nothing in the Rust was bit-sliced; `planes` is new.
- **Sums in any order.** The card kept its results exact by making every final sum order-free and every refusal an OR into a status word. The library keeps both rules.
- **The port.** Every transfer drained the one stream; the host read four words back each tick to choose a kernel; host passes inside a batch left the card idle. The library's port moves lists of ring, place, road and count in both directions while both halves work, and no step waits on a readback.
- **Storage.** States were text (the older engine's learner, with 128-bit moments) or raw words with a check over the stores alone (the recomposition), and no file named its tensors' shapes. `store` names them.
- **What is not carried over.** Random draws and seeds (a keyed draw in the writer, a SplitMix mixer in the corpus cut and the bank, a linear congruential generator in a card ruler), hashes that place an address (the recomposition's sites), signed differences and sign gates, two rounding rules, and silent narrowing from 128 to 64 bits. Each breaks a bound in CLAUDE.md, and the gate's `bounds` step reads the library for floats and draws.

## Where the C is rigid

The step in `src/step` is the law exactly, and it is also narrower than the law needs:

- **Carriers.** Since step 2 a brush keeps its ring's winding (`ring_on`), a gap is counted forward round the ring (`ring_ahead`); depths and piles are registers whose sums are checked: one too wide is refused, never wrapped. `CARRIERS.txt` holds the widths reached.
- **Step sizes.** A depth moves by one, a brush by one place, and a new reach starts at depth one. The law page fixes these, and each is a choice a line could make otherwise: a step of s places on a ring of d runs on the subgroup of d / gcd(d, s) places, and the older engine's rates moved by whole octaves, which on a graph of places is the place a unit lands at. Any change here is a change to a line of the law, derived first.
- **Structure.** Pools double, a contact's reaches are found by a scan and let go by a move of the rest. `graph` replaces them with addressing by place.

## The two media

The processor and the card are both parts of her, with different numbers of channels: a few cores with deep caches, and thousands of
lanes in warps of 32. The same step runs on both, and experiments are read on both, because the distribution of channels changes
what is fast and what waits. The library is C23 and clang builds both halves: a module's `<module>.card.c` becomes PTX that
the driver loads at run time; a machine without a card checks the rest.

Regions work at once in the order `derive.py regions` derives: piles a segment at a time (no contact twice), each contact dealt
and judged alone, each ring meeting its piles alone in the order they left; every outcome is the same. The C runs it too
(`experiments regions`), with every segment as the reference counts it (`WIDTH.txt`). On a wide boundary a segment averages 48
piles at 8 receptors, 680 at 32, 10,000 at 128 and 40,000 at 256 (`SCALE.txt` to 32): the cores pay from tens, the card from thousands.

## The order of the build

1. `number` and `planes` on both media, held to the reference and to each other (built December 7).
2. The law's quantities as values of `number`; every outcome line the same, plus the lines a word dropped: windings, widths
   (built December 7).
3. A wide boundary (experiment 10): the world sets many receptors at once, which gives the media width, about 80 piles a frame on
   eight receptors against 1.3 a symbol of text. Built December 7; the C prints `WIDE.txt` in 0.1 s, the reference in 2.
4. The step on every core and on the card: regions in the derived order, a core group a half; the sweep over waiting counts at
   arrivals, with the port and the parity harness. The cores built December 7: a segment's deal and judging split by contact,
   its waits and meets by ring, a frame's judging by contact and its meets by ring; every line the same on any number of cores.
   The bookkeeping between phases is split too: each core takes a run of the queue, of the boundary's pending and of a frame's
   births, placed where the runs before it end; a boundary landing, and on a frame a count that loses its road, goes to the core
   that holds its ring; a contact that outgrows its room is moved by the core that judged it; the grouping by contact is a radix
   sort on every core; and a run of dealing or wear is of equal work, not of equal count. The PC's 12 cores, 256 receptors:
   1.05 s, against 5.5 s on one.
   For the card, a contact is two halves: its wiring (lines 1, 5 and 6: reaches, depths, its place in the round, in one pool;
   [`step/wiring.h`](../src/step/wiring.h), plain C both media run), which lives on the card, and its road record (lines 2 to 4:
   the segment, the counts carried, its wiring as last told), which stays with the rings on the cores. The card deals a segment's
   piles, judges them where their rings' brushes came, and wears a frame's landings, a pile or a contact to a lane
   ([`step.card.c`](../src/step/step.card.c)); the cores keep each contact's room and the view the meets read, and send what the
   rings ask of the wiring as orders. The wiring is on one medium at a time and comes home whole only when the processor reads it.
   On the card the wiring and the reach pool each grow where they lie: address room as large as the card is reserved once, and
   memory is mapped at its end as it is asked for, at least an eighth more each time, so nothing is copied or held twice.
   `card=here` runs the same kernels with the processor standing in, so `make check` holds the card's half on any machine.
5. `group` and `graph`, with the experiments of December 7 (loops, classes by future, merging on an agreeing lap, colour through a
   crossing) as programs.
6. `store`, then her first run again on both media. The store is built December 7: every pool of the network as it lies, each field
   a tensor ([`step/stored.c`](../src/step/stored.c)), so a run read back goes on as if it had not stopped; `make check` sends every
   network of every experiment to a store and back after each pile, symbol and frame, and every line stays the same. After the bar
   has crossed 256 receptors twice (3.8 million contacts, 19 million reaches) her state takes 190 MB packed against 932 MB in the
   words it was kept in. In memory too since December 8: a reach lies in the binary places its fields need, each field whole in
   one word ([`step/wiring.h`](../src/step/wiring.h)), two words at 256 receptors against eight. A field is widened before a step
   could pass it (no depth grows by more than one a segment), the pool laid out again on whichever medium holds it, and places taken
   at one moment are one bit, not a counter that grows. A contact's wiring lies the same way, two words against eight; the count of
   its judgings, and of the counts it carried on, are kept only where an experiment reads them, and the rings read a contact's places
   and deepest from its wiring, not from a copy. The reach pool is on one medium at a time, and a contact holding no place takes room
   for exactly the places it takes. The bar at 256 receptors peaks at 267 MB against 812, at 512 at 1.8 GB against 5.9; at 1,024
   (1.3 billion piles) the PC's cores and card take 108 s, 8.8 GB on the card, and the cores alone 130 s.
