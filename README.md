# Holonics

Holonics is Brandon's research programme: a mathematical, physical and computational framework for how situated things exist, interact,
change and become observable. It starts from the reality of difference: nothing is observed except as a difference that some receiver
can read. Its ambition is one account of those dynamics that holds from number theory and physics through to living tissue, and a
machine built from it that is useful on ordinary hardware. The **HNN** is that machine and **Athena** is its learner.

Brandon works on it with AI agents (Claude, and earlier Codex) that write most of the code, proofs and records under his direction. The
work is public so that anyone who finds it can see what we think, how far it has come and where it has failed. Nothing here is for
sale.

## State (December 17, 2026)

This section is the one place the state is kept; it is rewritten in place.

**Where she stands** (December 17; the whole rung's world with the spoken digits as rasters, `kinds=8`, the panel's defaults,
main `af592de59`). The first two rows are this page's own; the rest were measured on the same reader that day by Neon's audit and
by the control arm of Astra's branch `codex/transport`, which agree where they overlap. That branch is merged here (December 17) with
every option of its own off: the mends named below are its options and not yet her defaults.

| Asked of her | She gives | Beside it |
|---|---|---|
| 500 written digits kept back, named | 490 | the nearest heard digit on the same pixels 476 |
| 500 spoken digits of a speaker never heard, named | 355 | a table of counts a name 343 |
| each of six speakers kept back in turn, named | 2,170 of 3,000 | Astra's second reader beside her figures 2,352 |
| sound alone, six speakers: asked, then taught in turn | 1,946, then 613 of 3,000 | the table of counts 2,031; Astra's reader 2,412 |
| 160 written digits drawn, named by the outside judge | 126 | |
| unsaid sums and differences | 800 of 800 | |
| open rows of code closed | 145 of 240, none broken | the world 156 |
| kept-back prose, millibits a letter | 4,311; 1,781 where she gives its letter any flow | Astra's shares 1,960; 1,796 |

**What is broken**, each found by a reviewer on December 17 and not yet mended here:

- A raster begins inside her prose and code: 93,023 raster octets in the six worlds' 816 free writes (Astra's clock at the
  entrance leaves 3,075).
- A telling can take the whole wave: 1,758 of 21,698 kept-back letters get no flow at all, 2,674 of the 4,311 millibits.
- Taught in turn she loses the figures she had (1,946 asked, 613 taught): a new figure nothing has followed sets the common
  scale and rounds the rest to nought (Astra's `eligible`: 1,540).
- Her figures name fewer spoken digits than their own twin, a table of counts a name (1,946 against 2,031).
- The binder's second word is a place, not a role: with a clause before the exchange she answers 24 of 768 over the six
  hearings (Astra's contacts 768).
- Word sums 0 of 6 without `units` (6 of 6 with it).
- [`programs/waves.c`](programs/waves.c), the ear with it, holds no line in the gate.
- No Lean module states the medium (the formal library, below).

- **The machine is one medium**, [`src/simplex`](src/simplex/simplex.h), with its equations on [the concept page](docs/THE_LAW.md).
  Contexts are vertices of a complex that grows a face a symbol heard; each vertex counts what followed it, and shallower
  vertices count the distinct deeper contexts a symbol came through (counts of counts); a pulse of 2^32 runs from the deepest
  context to the ground, each junction holding what its tube has learned, and the ports hold all that entered. Twin: interpolated
  Kneser-Ney over unbounded contexts, in integers. A pure-integer reference derives its test lines first and the C prints them.
- **On web prose** (mixed case: answers, articles, papers), one core, bits a letter beside PPMd of order 32, xz and zstd: 32 MB
  1.917 (1.934, 2.142, 2.188) in 2 minutes, two levels 1.895 in 8 minutes, 2.6 GB; 128 MB 1.802 (1.822, 2.044, 2.076), two
  levels 1.784 in 54 minutes and 8 GB; 256 MB 1.750 (1.783, 2.024, 2.041) in 21 minutes and 7 GB.
- **Tubes.** When the world's symbol comes, its flow returns along the junctions it came through and credits each class of junction
  with what it gave against what reached it, the part of the theory its twin lacks. Classes split also by depth and by the top
  successor's count take 0.8% off the bits at 32 MB; a tube of each junction's own is crossed too seldom to learn alone.
- **Her writes** are words in runs of a clause. One carried remainder serves every mouth, and which mouth fires is a division of it
  keeping quotient and remainder: hearing pushes the world's places into it, writing draws them back, one map crossed two ways,
  exactly. After 256 MB of web prose, given " said ": "that he would
  suggest that many of these solutions worked for me and I didn't think about looking at the machine in the new company security
  context with SDL2 for the memorial considerations in the sa". Her longest run copied from the world is 30 to 36 letters in 200.
  Twin: a Kneser-Ney letter model sampled at temperature 1/2 by an asymmetric numeral system's decoder.
- **Holds** ([`src/hold`](src/hold/hold.h)). A class kept across a stretch of the units level 1 hears: one class holds every stretch
  and splits where a split pays in binary places, its first sides cut by the symbol whose count varies most from stretch to stretch,
  and the stretch is the length whose splits pay most. On 32 MB of web prose it keeps 288 classes of 128 units, about a paragraph
  each. Writing, the held class is a bag its stretch draws down, and each unit written spends a count from every context it came
  through, given back when she hears. Of 100,000 letters written at 32 MB (twin: a unigram mixture over blocks with a Markov chain
  over their classes), 96% of the 30-letter windows are distinct, the longest run of spaces is 96 letters (the world's 148), her
  rarer words come back within a hundred words 231 times in a thousand against 42 in her words reordered (the world's 585 to 54),
  and ([`tools/reads.py`](tools/reads.py), millibits above an orderless floor) a word tells the next 252, the eighth 20 and the
  sixteenth 17 (the world's 149, 25 and 18). The class moves on as a junction deals (Witten and Bell): at 256 MB "I" holds from a
  hundred words to the next 0.37 and "you" 0.30 (the world 0.46, 0.41; one count more each class, 0.31, 0.22).
- **Levels** ([`src/holarchy`](src/holarchy/holarchy.h)). A unit ends where its level's certainty halves, and a medium above hears
  units as symbols. On text she has not heard the units are words and morphemes: "|re|ason|ing |is |re|lation|al". Writing from the
  level above (twin: word-level Kneser-Ney over Harris's units) is no better than the letters alone; weighed by what the
  letters expect of each unit's first letter, doubled spaces fall from 167 to 3 in 100,000 letters (the world 4). **Stretches** of the units each level above the bottom last heard (4, 16, 64, ...) are junctions whose tubes
  learn their weight: level 1 spends 4.0% fewer bits on units it knew at 32 MB. They hold what she heard, not her unlearned writes;
  over places each place keeps its own, grown while some place has heard two.
  Level 1 **lends down** what it last heard, each stretch a junction of the letters, its units that begin the run she is hearing
  lent as the letters that would come next: two levels take 1.2% fewer bits than one at 32 MB (1.895 against 1.917 a letter).
  A stretch that holds no more units than the stretch below it is the same units and is not lent (on 12.1 MB her words never
  heard fell from 4.9 to 0.8 in 100, doubled words 1.4 to 0.5). Traced letter by letter (`trace=`), they lend nothing at a
  unit's first letter, whose cut is not yet known, and after "Bob thanked Al" give "i" 4% of the wave.
- **Fusion** (gluing contexts with one future) glued "th" and "wh" on a small world and cost 9 to 17 points on the stream; it
  left on December 14 (last in `b747cbd2f`).
- **The card** holds the face sweep, the hold's growth, her writing and her hearing at every level. Growing, every count, square,
  test and score of every stretch at every length is a lane. Writing, every port's share is a lane: at 32 MB 100,000 letters take
  36 seconds, where one core took 9 minutes. Hearing, many places of the world are heard at once, each its own wave through the
  one medium at every level; each place, each chunk of a junction's edges and each asked edge is a lane, and the cores work each
  place's lendings at once. Over 4,096 places one level hears 32 MB in 15 seconds (one core 230), two levels in 114 (one place on
  one core, 8 minutes), 128 MB in 4 (one core, 54) and 256 MB in 11, in 8 and 13 GB of the card.
- **Sound and sight** ([`programs/waves.c`](programs/waves.c)). One passive line of two-port scattering junctions hears sound and
  pixels by the same code (twin: the gradient adaptive lattice, its reflections the PARCOR coefficients of MPEG-4 ALS), closed
  past its 32 junctions into rings to 320 (twin: CELP's pitch predictor); one medium hears the place, one the coarse residual,
  mixed by fading tubes. On eight LibriSpeech speakers she spends 8.95 bits a sample (FLAC 9.33); on 2,000 MNIST digits 1.37 bits
  a pixel (context tree 1.39, xz 1.42), finding the row above with no width given. Since December 15 the two media hear
  beside the line, each on a core of its own a run of 65,536 places at a time (nothing they hold goes back to the line while
  the world is heard), a bore keeps its form's meetings with itself, and the holds' classes are read on every core: ten
  million samples of speech in 63 seconds (101), every line the same. With a card the coarse medium hears the world laid out
  as 16,384 places on a card context of its own: ten million samples in 42 seconds, the whole sound world (50.6 million) in
  four minutes, its hearing in 187 seconds (638), at 8,251 millibits a sample as before.
- **Rings and figures** ([`src/ring`](src/ring/ring.h)). State that turns, and a class held across a whole turn. Given 2,000 MNIST
  digits as a bare stream of lit-or-not pixels, with no width, she keeps a ring of 28 after 2,048 pixels and a second ring of
  28, turned by the first one's carry, after 65,536: every period is tried at once and one is kept when its table of counts says
  what it counted in fewer places than without its phase. A figure is a class of whole turns, founded when no figure scores a
  turn better than the ground and held while a turn is written. Her 256 squares written free are digits: 13.8% lit (the world
  13.1%), each differing from the nearest square she heard in a median of 44 pixels (25 to 61 from the tenth to the ninetieth
  in a hundred; the world's own squares 47, 24 to 70). She spends 0.194 bits a pixel against 0.204 without figures (PPMd of
  order 16 on the second half, pixels packed: 0.194). She also kept a ring of 2 above the squares: the file alternates two kinds of digit. Twin: a mixture of
  Bernoulli templates. A kind is said a band at a time, its Gray code's places coarse first, each band's cells two counts:
  two kinds are one band, and the same 2,000 digits in sixteen greys (`kinds=16`) keep the same rings, found on the coarse
  band, 437 figures holding it and the ground the finer bands, a finer band read beside the neighbours' coarse places, and
  name 376 of 500 kept back as black and white does, in 49 MB of counts for every figure where one cell of sixteen kinds
  held 411 MB a figure. The figure she holds for a turn she says is hers to fix, and its share holds the whole wave as
  she draws. Her mouth met each grey's flow by itself, so ink spread over fifteen greys lost to nought (123 inked in 1,000,
  the world 179); drawn a band at a time, the flow met by itself at each band, 186 and 179 over two samples, drawn as asked
  128 of 160 and 112 of 150 (121, 113), named 376 and 370 (386, 370: naming moves 16 between samples). It now shares a
  pixel's drive by its kinds' flows (December 16, Brandon): on the sixteen greys 190 inked (by bands 185), drawn as asked 127
  (123), named 376 (375); in black and white, where two kinds were one band each met by itself, a figure averaging many digits
  gave its faint strokes to nought. **Rings that name**
  ([`rings_name`](src/ring/ring.h)) were, until December 16, a tier of the rings that draw, over the same rings (since December 15, Neon's Phase B2;
  each found its own rings before; on the whole rung drawn as asked 145 of 160, 142 before, named 458 of 500, 459): a figure a name, each turn joining the figure
  of the symbol it began after, its cells counted at zones about the turn's own centre (the place less the centre, the
  centre the mean place weighed by grey, in steps of 4 on a ring of 28), so a figure moved is the same figure; they name a
  whole turn heard, shown or drawn, and the rings that draw then say nothing after a turn. 2,000 labelled digits alone, the
  first 500 kept back: 461 named, 461 moved two right and one down (367 and 238 before, the nearest heard digit 422 and
  215, one table a name over these cells in a scratch count 461); her drawings, read by the rings that name, 121 of 160 as
  asked, 129 lit in 1,000 (the world 131). One figure a name drew blocks, its turns averaged at coarse zones, and named 463
  alone: so it names and the figures of whole turns at each place draw. The search over 49 shifts left with it. A whole
  turn is scored on the card at its carry, a lane a figure, and the card writes the same squares
  as the processor standing in for it (2,000 digits heard and 256 written in 11 seconds; 32 standing in). On all 60,000 digits, in 12 minutes on
  the card: the same rings, 2,139 figures (342 holding one square), 0.159 bits a pixel against 0.196 without figures, and her
  squares a median of 47 pixels from the nearest heard (the world's own 34). Heard in order beside the card, whole turns wait
  and are scored a batch a launch against the figures as they stand: the whole rung's rings 243 to 76 seconds, named 451 and
  asked 135 (453, 138). A ring is kept above the turn, not in it, where half the whole turns or more began right after a
  symbol of none of the rings' kinds (a name before each digit): with fewer figures founded (245 on the whole rung, a new one
  once the turns pass the square of the figures) a ring of two digits saved more than they did, went into the turn, and no
  figure closed a turn again; held above, those 245 name 460 given and 462 taught (461 and 462 with 1,772), but the outside
  judge names 76 of 160 drawings as asked (114) and they hold 82 inked in 1,000 (113): her mouth meets the flow with itself, and
  a figure averaging many digits starts few strokes. **One set of centred figures** (Fable's plan, work 2; on `main` since
  December 16, Neon's audit and Brandon's word) now draws and names in place of the tier: several figures a name, each turn
  joining the one of its name that scored it best, or founding one where that one codes it worse than an unfounded figure by
  more than the places of the name's turns, squared; their cells at a fine place and a coarse zone about the turn's own
  centre, held above the turn by the ring rule. On the whole rung 291 figures name 477 of 500 shown and 477 taught (the tier
  459 and 462), 477 of the 500 moved two right and one down (459), name their own drawings 159 of 160, and the outside judge
  names 126 of 160 as asked, 135 inked in 1,000 (the tier's 1,772 figures by flow 120 and 131, by the squared mouth 109 and
  111), her letters at 861 millibits as before,
  the rung in 217 seconds. By the squared mouth the same figures drew 87 and held 83 inked. Founded each time a name's turns
  double, 130 figures drew 58 (by the squared mouth); by more than the places of the name's turns times the places of those,
  920 drew 88, so their count was not what held them down; by more than those places alone, 4,560 and past 20 GB. Sight is in her one wave: the rings are a knower of the
  medium's letters ([`rings_knower`](src/ring/ring.h)), the figures' weights kept as a turn is heard, their mixture's
  share lent beside the contexts. On the 2,000 digits' second half her letters alone spend 0.223 bits a pixel, the rings
  alone 0.186, her letters with the rings beside them 0.176; and from the one writer, a symbol a moment as she says prose,
  she says digits a reader can name: 130 pixels in 1,000 lit (the world 131), a median of 34 from the nearest digit heard
  (the world's own 47). It is lit-or-not, and the 60,000 have not been heard so.
- **Text and sight are one stream** ([`rings_knower`](src/ring/ring.h), `rings_gate`). A symbol that is no pixel rests the
  rings, so a raster begins where the text beside it ends; each figure counts the symbol its turns began after and the
  one that followed them. The figures are dealt by the name just heard, and after a turn they say its name, as shares.
  Whether a pixel or a name may come at all is certain from her own counts and is a second saying, a tilt that forbids,
  inside a turn and after one; after a symbol that is no pixel the contexts know what follows, and it is silent.
  On 2,000 MNIST digits with their labels, a line a digit (its name, 784 pixels, its name): asked for each digit 16 times
  she draws it, and names what she drew as asked 118 times of 160; shown 500 digits kept back, with no name before them,
  she names 376 right (263 before the forbidding saying, when a third of the time she said a pixel). The nearest heard
  digit on the same pixels names 422. In the reference's squares she draws 6 of 6 and names 16 of 16.
- **Prose, code, sums and pictures in one world** (`holarchy panel … sight`). The 8 MB of prose, 2 MB of code and the
  school, with those 2,000 labelled digits laid through them: 12.1 MB heard once by one medium at two levels, one core,
  318 seconds, the counters, the steps, the rings and their forbidding saying all knowers of her letters. She writes 200
  of 200 unsaid sums and 200 of 200 unsaid differences; closes 135 of 240 open rows of code and breaks 1 (the world 156
  and 0; over this night's hearings 135 to 142); draws each digit when asked and names it as asked 114 times of 160 (114
  to 123); and names 380 of 500 digits kept back: what each world alone gives (119 and 379 from the digits alone through
  this program). A pixel costs 0.177 bits there, 0.182 alone. A digit also begins 15,915 lines of text, so one is asked
  for by its name and the dark corner every raster has; on the name alone she begins a raster 96 times of 160. A share
  is lent before any tilt is told (told first, the counters took the wave with no rings in it: fragments, 84 of 160). The voice in this world is not
  settled: in four passages of 3,000 letters she doubled 4 words in 100 with it (1.5 without) and one passage went into
  long division; in sixteen of 1,000 letters, 1.1 against 0.6 and no more mathematics than without it.
  **On the card** the world is heard as 4,096 places, the knowers hearing it in order on a core, their junctions unlearned:
  12.1 MB in 92 seconds with every question (318 on one core), the unsaid sums and differences 200 of 200, 148 rows of
  code closed and none broken, 112 of 160 digits drawn and named, 376 of 500 kept back named. That needed a share to hold
  what it claims before its tube has learned ([`simplex_lend_share`](src/simplex/simplex.h)): its masses are parts of the
  wave and were read as counts, so an unlearned share of a hundredth was held nearly whole, and she began a raster after
  any digit and closed 110 rows. With the world's last 400,000 octets heard at one place, the knowers telling (`tail=`),
  148 rows, 120 of 160 and 380 of 500. With 32 MB of prose in place of 8, 37.3 MB: 172 seconds, the unsaid sums and
  differences 200 of 200, 148 rows closed and none broken, 122 of 160 and 373 of 500. Her naming grows with what she
  sees. Of the 500 kept back she names 373 with 2,000 labelled digits in the world, 422 with 10,000 (43.6 MB, 388
  seconds) and 450 with all 60,000 (82.9 MB, 1,108 seconds), where the nearest heard digit on the same pixels names
  422, 452 and 476. From that last hearing she also draws and names 139 of 160 digits asked for, writes the unsaid sums
  and differences 200 of 200, and closes 156 of 240 open rows of code with none broken, as the world does. Asked, she
  now learns nothing from a question ([`holarchy_ask`](src/holarchy/holarchy.h)), and names 458 of the 500 (453 taught).
  With the steps a place each, told on the card, and a school of products and eight quotient lines laid in, that world
  takes 697 seconds: 8 of 8 one-digit products (7 never said) and 8 of 8 quotients (none heard), the sums and differences
  200 of 200, 156 rows closed and none broken, 451 of 500 named. The rings score each whole turn on the card (`unsaid`).
  With the steps on every core, the counters and knowers beside the card and a try's lefts read once, the 12.1 MB
  places take 23.4 seconds (72.7), the whole rung's 229 (527), every row kept; the card a third busy. After the hearing
  each question begins where the hearing left her, over 24 processes (the same answers from one): the whole rung's
  questions and rasters asked take 35 seconds, and she closes 169 open rows of code (the world 156), 452 of 500 named.
  With the card's moment over lanes of their own, 16,384 places, the taught pass's rings on the card and the rings
  hearing in order beside the places on a card of their own, the whole rung runs in 274 seconds, the steps' readings
  the same, 461 of 500 named and 156 open rows closed. **The cores** (December 15): the crew takes each core's second
  thread before it doubles up on one, spins as long as the last wake took, and leaves the second threads to the work
  beside it; each placed knower hears the places in order on a thread of its own; a new stretch's tries learn, and the
  doubling's tries are weighed and mended, on every core. The 14.2 MB world's places at 16,384 take 13.1 seconds (19.5),
  every line the same; on all 24 threads 18.6, for then the work beside shares the crew's. The whole rung with the rings
  that name: 241 seconds (places 149, sight 59, questions 33), 461 of 500 named, drawn and named as asked 145 of 160,
  every other row as before; of the card's 115 seconds of moments a third had gone to one lane reading each vertex's asked
  edges against each other, now a lane an ask. A name's 16 asks are one process, each drawing beginning where the one
  before left her remainders: begun alike, they had been one drawing 16 times. With the binder (below), whose cut once
  brought the whole medium back from the card and laid it again for each read, and now reads its pairs where it is laid: the
  whole rung in 207 seconds (230), places 130 (142), every row and drawing the same.
- **The bounded medium** (December 15, Neon's scaling specification, Phase A). With `budget=V` the bottom medium keeps at most
  V vertices: where it passes, its leaves held by no wave are let go on the card where it lies, those crossed in one epoch
  alone first (Neon's first-order jet: an epoch a byte's places of moments), then the deepest, then the fewest places of
  counts, whole bins, and the kept numbered anew; the levels' runs, the places' lendings and the hold's units are bounded
  with it. Letting nothing go leaves every output the same, and the cores' compaction gives the card's byte for byte. On 16 MB
  of prose kept to 80% of its vertices: 1,846 millibits a letter against 1,843 whole. The holarchy is saved and loaded between
  moments (`save=`, `load=`): hearing to a moment, saving, loading in a fresh process and hearing on gives the panel byte for
  byte, with the medium letting go after the save and without. A gigabyte of prose is heard in 11.5 minutes at 16,384 places
  kept to 7 million vertices, the host's memory at most 7 GB and the card's 12; on the four copies of web256m that make it, the
  places that heard the same text in the same moment broke her prediction (6,278 millibits a letter where unique prose gives
  1,823). The reference medium does the same with two places: every count then arrives in pairs, no edge holds one count,
  and the discount a depth keeps for what was never seen, its edges holding one count over those holding one and two, falls to
  nought (two places hearing one megabyte alike: 7,092 millibits a letter; apart, 2,084). Now one count is held back where no
  edge of a depth holds one (Neon's floor, taken at one count, not his half): 2,164 alike, 2,085 apart. A level's runs were let go one
  child at a time, and level 1's root has a child for each unit it begins with: one pass a parent takes a 64 MB bounded hearing
  from 62 seconds to 45, every bit the same; and the top level, whose units no level hears, keeps no runs (level 1's held a
  node for nearly every unit it heard): 39 seconds, every bit the same. Unique prose, a gigabyte of the web at 16,383 places
  kept to 7 million vertices, is heard in 10.3 minutes at 1,661 millibits a letter over its second half, each sixteenth as long
  as the one before (36, 34, 34, 32 seconds ... 43, 35, 35, 35; the kernels timed one at a time), the host's memory at most 5.4
  GB and the card's 13.2. It took 25.8 minutes, each sixteenth longer than the one before (45 seconds, then 61, ..., 156): level
  1's contexts after a frequent unit keep some 100,000 units that followed them, and every place standing there summed them all
  (1.2 billion edges a sixteenth at first, 5 billion by the fourth). A vertex's edges now lie in their ports' order, each edge
  holding its node of the running sums (Fenwick), and a place reads what a junction deals below the symbol, the symbol's share
  and its path's tops' shares by halving (the reference deals them in that order too: the least port is the top among equals);
  new edges wait on a tail no longer than the square root of the run, read whole, and are merged in past it, the sums laid again
  a binary place a launch (merged every moment, the merging cost more than the summing had); and the pools are packed an edge a
  lane (a run a lane, level 1's compaction took 3.5 seconds a sixteenth at first and 29 by the last). A unit's number let go at
  level 0 is named again only once nothing of level 1 holds its port, no edge to it and no context ending in it (Fable's plan,
  work 1.3: named again at once, a new word took up what level 1 had learned of the old). Held so and nothing more, no number came
  free: every port vertex kept an edge to each unit that ever followed it, and by the tenth sixteenth 13.6 million units had filled
  the card. Above the bottom, compaction now lets go an edge still held once an epoch after it was made: the gigabyte ends with 1.5
  million units (1.0 at its first sixteenth), a third of a million waiting, in 10.0 minutes at the same 1,661 millibits, the card
  at most 12.0 GB; the sanitized build counts level 1 afresh at every number named again (65,536 on a bounded 2 MB, none held). A
  run taken again laid its children at the end of their pool, whose room let go was never taken again: it is packed as runs are
  let go.
- **The cores and the card** (Fable's plan, work 5; open). The whole rung in 289 seconds, the card busy some 40% of it and the
  cores 3.7 on average, the busiest thread 92%. Of the 188 seconds of its places, level 0's moment takes 90, 85.7 of them the
  host waiting on the card, and level 1's 15.2 (13.0); the rest is the host's own on one thread (the hold and the lendings
  above 10.8, the ends of the runs 10.5, the knowers telling 8.0). The path lanes' kernels now stride over the lanes the card
  counted, across a launch the card holds at once, so the moment no longer reads their count back (every line the same). A
  moment is begun (its kernels launched up to the asks) and ended apart (simplex_moment_begin, _end), and level 0's is begun,
  the host's own work done, and then ended where every place's cut is by separator; on the whole rung nearly no moment is so
  (some place is always in a raster, whose runs end by certainty, which the card's answer gives), and its time is the same
  (286 seconds, every row the same). The hold's classes grown at each doubling took 37.8 of its seconds, 25.9 at the last, where
  the card has no room left and a span went to each core: 22.1 seconds alone on that doubling's units. Now every class waits in
  one pool, each core taking the largest, its sides scored in one pass: 16.4 seconds, the same classes (bound by memory: every
  thread instead of every core gives nothing more; the card's classes and the cores' are the same at every doubling from 131
  thousand units to 8 million). The top level's moment is begun and ended once the bottom's own work is done (its runs and
  lendings need nothing of it), and whether each place's run ends is found on every core. The whole rung in 244 seconds, the
  places 155, the card 46%, the cores 3.9, every row and name the same. The counters finish before the places do, so composing
  them across places would gain nothing here. A crowded machine changed main's rows (named 140 for 142, judged 116 for 111):
  the binder, at its doublings, read the counters' brackets as their own thread stood, and the steps' rests while their parts
  were being heard. Now what the counters learn reaches the binder on her own clock: a letter they kept when they had heard
  h symbols is seen once the binder has heard h (counters_letter_as, waiting where they lag), and the binder asks its brackets
  and rests again only as the moment ends. The whole rung alone, crowded, and beside the gate gives the same rows each time:
  named 143, judged 109, shown 464, the open rows 10 exact (main's lone run 3) and 148 closed (154). Two ways past the chain
  of a moment (level 0's answer, its cuts, level 1, the lendings and tellings of the next) were tried. The next moment launched
  as soon as this one's cuts are found, its lendings a moment late: 264 seconds, the card 40%, her letters 882 millibits (861),
  not kept. With `masked` a run no separator ends ends where the certainty halved a symbol before, so no place waits on the
  card's answer to cut and every moment of many places is begun and its own work done while the card works it (Neon's
  per-place masking): 228 seconds against 251, the places 144 against 155, the card 48%, the cores 4.1; her letters the same,
  the outside judge 115 (109), the open rows 5 exact (10). With every moment so begun, what is left of each moment's wait is the
  card's own work on it: its end reads back what each place heard and the lists that size the kernels after them, and then
  whether a row outgrew its room. The next moment's lendings and tellings need none of that (the lendings are her units heard,
  the tellings the knowers that heard beside the card), so they alone could be made while the card works (some 8 seconds of
  the places' 144); the cores' own work, 150 of the rung's 228 seconds and most of it on one thread, is what the card waits on.
  Timed part by part on main: the places 171 seconds (level 0's moment 99 with its wait; level 1 42, the hold 31 of it; the top's
  end 9; the ends of runs 8; the knowers' telling 7), the sight 49 (her teaching, a raster after another: twelve askers instead
  of six change nothing) and the panel 29. The hold's classes are now grown on the cores' pool at every doubling where a crew is
  given (the hold 25 seconds against 31, the card's launches 467 thousand against 818), and the closing units' counts through
  their runs, and their lendings begun again, on every core: the rung 230 seconds against 251, every row and name the same.
  The counters heard as the places (Neon's leftover on the binder's clock), each place its own word, a pair's span composed
  over the places laid end to end and followed only for the pairs whose counts stay within the bound of each other: on 8 MB of
  the rung's world as 1,600 places they keep ( ) and [ ] (in order: ( ) [ ] { }), but on the whole rung none: every place's
  frontier holds what it opened and has not yet closed, so the places' prefixes laid end to end wander as the root of the
  places, past the bound, and no pair balances. The binder lost ( ) [ ] { } as separators, and closing 0 of 8 for 3, names 1
  of 4 for 3: not kept; the counters hear the world in order, read as of what the binder has heard.
- **The card while she hears** (December 17). Every kernel timed on the whole rung with the spoken rasters: the card is not idle
  while she hears. The levels' kernels take 122 seconds and the rings' 69, on the one card, beside the places' 159; it is idle
  while she is asked and taught, on the cores alone. Of the rings' 69 their shares took 60: a lane walked each kind's path down
  the tree of bands from the coarse band, so the nodes kinds share were worked again for each (24 steps for 8 kinds). Now the tree
  is walked once (`ring_kinds`, 7 steps): the rings hear in 67 seconds (125), the places in 128 (159), every row of the panel byte
  for byte the same and every name. The hold's growths take 25 of the places' seconds; a large class's rows shared with the idle
  cores changed none of it (memory bound), and was not kept. The questions are asked in processes forked from hers, so a question teaches nothing,
  and the card's state does not follow a fork: asked one after another in her own process, 150 shown rasters are named the same
  every one, and three fifths of a raster's 290 ms was the rings scoring the whole turn again on the cores. Now a question's
  process puts each whole turn it heeds in a room shared with hers, and hers, holding the card, names it there (`rings_named`):
  the asking 70 seconds to 60, the panel byte for byte the same and every name. Each process of questions took every 24th, so a
  name's 16 drawings, one question of 5.6 seconds, fell 20 of 20 to three processes, which ended 13 seconds after the rest. Now
  the questions past the rows are taken by whichever process is free, each forked before that process asks its rows: a raster
  asked after a row had read what the row left in its process (the rings' phases and weights), so its answer hung on which
  process asked it. The asking 60 seconds to 51, the panel byte for byte the same and every shown name, two runs alike; the
  drawings named as asked 315 of 320 (314), judged 126.
- **An utterance's holder** (`lines`; Fable's plan after Neon's December 16 work, work 5). With `lines` the hold's stretches lie
  against the ends of lines, so an utterance and its name are one stretch. On the whole rung with the cells laid, holding the
  class her line's units score best as she begins to say names 30 of 500 spoken digits (36 without), with stretches against line
  ends 15, and her drawings break (14 of 160 named as asked): the line ends also part the rasters. On the 2,500 spoken lines alone
  a line is some 11 of her units (the cells' runs), and a split must pay a place a stretch: one or two classes, 46 to 48 named.
  Each cell a unit of its own, the hold grows 112 to 123 classes and names 56 to 62 (48 with no class held); stretches of 128,
  221 classes and 76; its splits seeded by the unit before a line's end, 39 to 46 classes and 60 to 77. Its classes are of the
  sound: the name is one unit in some 120 of a line and cuts no side. The lattice's own kinds put to the plain table of counts a
  name name 108 to 126 of 500 (the cells 208, overlapping charts 219). Not kept.
- **Queued moments** (`masked`, `carry`; Fable's plan after Neon's December 16 work, work 6). A moment of many places is begun on
  the card while the cores go on only where every place's cut needs nothing the card answers. On the 2k rung that held for 1 of
  2,048 moments: a raster's units ended where her certainty halved. Cut at the first ring's carry (`carry`: a unit of pixels
  ends at each carry of the first ring the rings have kept, read as of what the rings had heard in order) 1,906 of 2,048 begin
  apart and the whole rung takes 196 seconds against 232 (the card waited on 62 against 84), but the judge names 93 of her 160
  drawings (126): a row of a raster is a unit nearly never heard twice. Cut where the certainty halved a symbol before (`masked`,
  known as the moment begins) every moment begins apart, 5,197 of 5,197, the rung takes 216 seconds and the judge names 129;
  both carry and that, 101. Timed kernel by kernel (each launch waited on), alone on the machine with that cut the hearing took
  122.5 seconds, some 92 of them the card's kernels: the flows 21.9, the tellings 17.5, what each place heard 11.1, the paths
  10.8; the four kernels that launch a lane for every place's room (46 billion lanes) 4 together. The tellings were a lane a
  place walking every junction and every port; in three (the wave walked a lane a place, the sums a lane a place and port, the
  told junction laid a lane a place) the same sums come in 111.3 seconds of hearing, the cores waiting on the card 37.2 seconds
  for 56.6, every row the same, and with main's cut the rung's every row and name the same.
- **Classes of units** (Fable's plan, work 4; open). Half a megabyte each of prose and of code kept back from the whole rung's
  world and heard after it at her place, level 1's own bits a unit: prose 16.51 after a pair of units level 1 never heard,
  3.97 after one it heard; code 16.42 and 3.27. With `classes` each unit keeps which hubs (units heard so often that their
  count's square passes all heard) it stood beside before and after; at each doubling the units are parted by the hold's rule
  (a split stands where its sides code their units' hub bits better than the class by more than a place a unit and half the
  places of the count a feature), 18 classes over 191 hubs on that world, and a medium of the classes hears each place's units
  as their classes. Lent to level 1 at her place, as a share of the units of the class it foretells by their counts, before
  the contexts it costs 0.3 bits a unit after a pair heard and gains nothing after one never heard (16.61, 16.46); met at the
  escape (simplex_lend_escape, after the contexts, beside the stretches, on the cores) it costs nothing after a pair heard
  (3.98, 3.27) and still gains nothing (16.61, 16.46): the one class foretold seldom holds the unit, and a unit beside no hub
  has no class. Every class lent there by its flow, over the units holding half each one's count, costs 12.9 bits more
  (29.38, 30.27): the classes' foretelling is no sharper than level 1's own escape. Her letters' bits are the same either way:
  level 1's flow does not reach them. The binder's edges fall back to a key of the hubs' classes (with `classes`, a second
  tree of edges learned beside the units' own; an edge its units never hit is read by its classes'). On the whole rung with
  `units`, binding rows right, main, then `units`, then `units classes`: Neon's twelve (`bind`, `name`) 10, 10, 11; the twelve
  beside them (`xfname`) 9, 9, 10; the 33 of December 14 20, 19, 24; and a set of both kinds (`xbind3`, 16 rows) 7, 7, 10. In
  that set the answer is a later name than the first in 8 rows (4, 4, 6), the first name but not the line's start in 4 (0, 0,
  0: she writes the line's first word, "After", "Yesterday", "Last"), the line's start in 4 (3, 3, 4). The school's four
  relation shapes all put the answer at the line's start, and the binder's edges hold the register's place in its stretch: it
  learns place, not role. Her 35 word writes (`prose`, `word`, `bind`, `xbind`, `xbind2`) fall into a run of marks 0, 0 and 1
  times (tools/logic_panel.py `writes` prints them whole). The units and the classes cost 42 and 21 seconds of the places'.
  December 16, after Neon's audit: lent level 1 at its escape as a share, the whole mixture over every unit (none left out, the
  units of no class a class of their own) claimed all of the escape and cost 5.8 bits a unit; told as a tilt (each unit by how
  much more its class is foretold than heard, her wave times it, its tube learning the trust) it gains nothing: 16.58 bits after
  a pair never heard against main's 16.52 on prose, 16.54 against 16.43 on code. The binder's fallback to classes costs her
  letters on kept-back prose (6,253 millibits a letter against 4,976) and is now asked for alone (`bindclasses`). Carried down
  to her letters (`letters`: each next letter tilted by the class mixture over the units it begins) the tails' letters fall to
  3,539 and 2,449 millibits (4,976 and 3,642); every class alike, her units' counts alone (`lexicon`), 3,479 and 2,647: the
  gain is level 1's units reaching her letters, the classes adding 7% on code and costing 2% on prose. From the counts she keeps
  of the units through each run (`spelled`), 3,216 and 2,961. It helps where she hears: told at every place as the world is
  heard her letters cost 1,326 millibits for 861 over the places' second half; told as she says, her mouth fell into one line
  of markup again and again; as a share of its own at every place, nothing; among the knowers' junctions, nothing.
- **The gauge** (`holarchy panel`, `gauge=`; `tools/logic_panel.py starts`, `gauge`; Fable's plan after Neon's December 16
  work, work 1). A writer is judged by each count of her write beside the world's own count of the same thing, never by an
  energy it lowers. Each free write's row is heard back by her after its prompt, a process each once the rows are answered, and
  the world's own going-on after the same prompt beside it. On the whole rung (main's c7), 36 sentences' first five words from
  half a megabyte of text she never heard, her writes after them read over 600 octets: heard back, the middle write costs her
  777 millibits a letter and the world's going-on 4,215; of every thousand tokens she says a pair again 211 times (the world
  81), marks 185 (207), distinct tokens 507 (639); 8 of the 36 fall into a run of marks (4); the middle write's longest run
  standing verbatim in what she heard is 38 octets (29). She is five times surer of her writing than of the world's, and says
  a pair again two and a half times as often. Every row the panel asked before is the same.
- **Walls that send their flow back** (`walls`, [`holarchy_walled`](src/holarchy/holarchy.h), `simplex_flow_after`; Fable's plan
  after Neon's December 16 work, work 3). On her own units of kept-back text, a unit known 1 to 5 units ahead takes 0.43, 0.52,
  0.12, 0.05 and 0.00 bits off the next: a wall reaches two words. Where the counters hold a mark open its closer is a wall whose
  place floats: at a unit's start level 1 draws the next unit by each candidate's flow met by the closer's flow back to it, as
  near as the counters say the closer is (its share of the next letter while its mark is innermost, over a unit's letters, now
  or next) and by the candidates' mean as far, each weighed by what the counters say of its first letter; her letters spell it.
  On the whole rung 6 of 8 close rows close (3), 4 of 4 blocks (3), 182 of 240 open rows (148; the world 156) and none breaks;
  her free writes say a pair again 139 times in 1,000 (184; 81), distinct tokens 562 (525; 639), heard back 848 millibits (777),
  longest copied 35 (38; 29), runs of marks in 11 of 36 (8; 4). Pinned to come within a unit it broke 14 open rows; floating
  without the counters' first letters it overrode their veto on a closer not innermost and broke 15; told nearer (within a unit
  only), 3 close rows and 225 pairs again. Paired with the plain mouth the gauge goes further again. Off unless asked.
- **Role, not place** (`tools/logic_panel.py openers`; Fable's plan after Neon's December 16 work, work 4). The school's relation
  shapes all put the answer at the line's start, so her binder learned a register's place in its stretch. Laid again with an
  opener before three of ten relation lines ("At noon, ", "Once ", "That evening "; none of the panel's own), on the whole rung
  the rows whose answer is the first name but not the line's start rise from 0 to 2 of 4, `xbind3` from 7 to 9 of 16, `xname2`
  from 7 to 8 of 12, and every binding row stands at or above main; with the binder falling back to the classes (`bindclasses`)
  `bind` 8 of 8, the later names 6 of 8, the line's start 4 of 4, `xbind2` 12 of 17 (8). Seven openers in ten, four of them with
  a comma, left her cut unsettled ('.' left the separators) and every binding row fell to nought. Every world laid so moves her
  open rows to 126 closed of 240 (148): any change of world or cut moves those rows between 126 and 149, the spread they are
  read beside.
- **The dissection** (`holarchy dissect`; Brandon and Neon's Part IV, December 16). No verdict from outside counts alone: a
  traced row is read letter by letter, her flow parted into what the contexts give alone (with the ground's escape and the
  deepest context), what level 1's lendings add and what the knowers' tellings add, each telling's own tilt on each letter, and
  where she leaves the world's letter, what each organ gave it and hers; with each organ's power over the row, the fold (how long
  her units run, level 1's units parted into a core, hinges and interfaces) and the margins of what she learned (level 0's cut,
  the hold's spans, the rings' periods). On the whole rung level 0's cut takes 5 of 196 separators, '.' the last, at 16,028
  bits (1.2%) less than one fewer; with seven relation lines in ten given an opener, 2,107 bits (0.15%) and one more costing
  nothing, so successive cuts disagreed and '.' was never agreed: why every binding row fell there. On a spoken "two" the class
  her hold holds tilts 't' by 2.0, 'z' by 3.0 and 's' by 0.93, the way of the name, but the contexts alone give 's' 378 of 1,000
  and 't' 84, and her mouth's square makes that 553 and 105: the class is drowned, not wrong. Read as each cut is read, every
  cut before 8 million letters stands at the most its search tries (16 separators, vowels among them): a world whose two such
  cuts agreed settled there on 'a', 'e', 'i' and 'o' and never read again, so a cut at the edge of its search now settles
  nothing (every row of the whole rung the same). With sight the seven-in-ten world's '.' enters at 8 million, leaves at 16 and
  returns at 33 by 0.15%, where reading ends. On the spoken lines most of the hold's classes tilt "six" by 3 to 19: they part the
  sound, and "six" is the one name the sound parts. Plain's first pixel after a name has 199 of 1,000 of her flow, and the pixel
  band drawn as a closed turn weighs it by the band's flow (some 0.3): the square kept it (its drive 542 of 1,000). Plain's full
  stops are drawn at the contexts' own share at a word's end (12% to 30%, some 8 letters of context): no organ adds them.
- **Sound as a raster** (`waves ear`, `fine`, the rings' keeping; Fable's evening plan of December 16, work 1). An utterance is
  heard as windows of 256 samples a quarter apart, turned by a radix-two transform in whole numbers (its turns found by halving an
  arc), its power in 28 bands read in quarter places below its loudest moment, the moments dealt into 28 equal parts: a raster of
  a written digit's 784 places (the codex/transport branch's instrument, byte for byte). Laid as the written digits are (a name,
  the raster, the name; 8 levels on one scale; a written digit's ink at the top kind; the spoken named apart), in the whole rung's
  world: she names 281 of 500 spoken digits of a speaker never heard (main 36, its table of counts 346), the written 474, sums 200
  of 200, drawings judged 125 of 160. Sound alone, each speaker held out in turn, every one keeps a turn of 28 by 28: 161, 257,
  264, 232, 282, 189 (her lattice's raster kept one for three of six). The rings had kept their first period after 256 pixels, a
  third of the first raster, a sound's: 7, and the turn came out 7 by 4 by 28, whose centred zones left a turn's second and third
  places unknown, the rings' share told whole and even over the kinds there (salt in every written drawing: 20 of 160). Where
  other symbols part the runs of kinds a period is now kept once a run has ended and where the doubling before agrees (held, the
  best went 7, 14, 28); the reference keeps the same rule and its small named worlds keep their rings a doubling later and draw
  worse. With `fine` a figure holds the band below the coarse one too, a sound's level and not loud or quiet alone (203 named
  without it); founding a figure only where the figures misname the turn named as many and drew 120, and was taken back. On main's
  own world the rule keeps the written 478 and drawings 127 (129), every kind's score within one. Told coarse first (work 2:
  `waves ear DIR 1,2,4,8,13`, the whole, its halves, quarters, eighths and thirteenths stacked as 28 rows), sound alone names
  147, 339, 333, 236, 269, 247 (1,571 of 3,000); that sound's first raster gave 14 over one raster, so a ring now waits for two
  runs to end (the reference's lines the same), and on the whole rung she names 301 of 500, the written 480, sums 200 of 200,
  drawings 124 of 160. With no ends given (`waves ear DIR PARTS stream`: the 3,000 recordings as one stream, a unit a run of
  moments loud against the loudest of the second before, ending where that kind changes) the ear finds 3,928 units: 2,078
  recordings hold one, 828 more than one (a stop's silence inside a word), 94 none; the speaker never heard's 641 units are
  named 204 (its table of counts 322), against 236 of 500 with the ends given. With `fine masked` (the lagged certainty cut, so
  every moment of many places is queued: on main's own rung all 5,226, hearing 123 to 114 seconds, the cores' wait on the card
  67.5 to 43.3, drawings 127 to 131, a few rows moved: open exact 6 to 3, closed 142 to 148) the whole rung with the spoken
  digits as coarse-first rasters meets work 1's marks: spoken 304 of 500, written 477, drawings 128 of 160, sums 200 of 200, every
  arithmetic row exact. Cut at the ring's carry instead, every row the same but drawings 100. Since December 17 `fine` and
  `masked` are the panel's ways (`coarse` and `unmasked` the old ones), and the whole rung's world is the prose, code, sums and
  written digits with the 2,500 spoken digits laid as coarse-first rasters in place of their cells ([`tools/sound_raster.py`](tools/sound_raster.py)
  `lay` on `waves ear DIR 1,2,4,8,13`, the written ink at 7, the spoken named A to J; its shown and judge's rasters by `ink`), the
  spoken shown apart (a second `shown=`) and the panel's spoken rows of cells gone. Against main's rung before, rows moved: open
  exact 6 to 3 (place 233 to 221, closed 142 to 148), close exact 3 to 4, word place 80 to 120, tag 222 to 259, prose 7 to 12,
  xfresh 589 to 602; every sum, count, bind and name row the same. Shown one after another and taught as she goes (the whole
  rung in 358 seconds, past the run watchdog on Brandon's word), the spoken fell from 304 to 243 (her lattice's raster fell from
  201 to 87): a shown raster has no name before it, and its turn founded a figure of the line end, 198 of them, holding the
  speaker never heard. Now a turn with no name heard with it joins the figure that scored it best (founding one only where none
  beats the ground, 24): taught in turn she names 332 of 500 spoken, more than asked, and 474 written. One figure a name, with
  `fine`, names 297 and draws 97 of 160: several a name stay; figures holding every band of a sound's 8 levels name 291 at 20 GB.
- **Two frames** (the rings, zoned; the figures' smoothing dissected against the table of counts, December 17). Her figures
  counted each turn at zones about its own centre (its places weighed by their kinds), so that a written digit moved is the same
  digit; a sound's raster so moved loses where it lies among the bands. The table of counts on the spoken rasters (8 levels, each
  speaker held out) names 2,031 of 3,000 as heard and 1,478 moved so (along time alone 1,951, along the bands alone 1,514). On the
  whole rung with every turn as heard she named 343 of 500 spoken (the table, for that speaker, 343) and 472 written; moved, 305
  and 477. Now each turn is scored by every figure both ways and counted in the one its figure codes it shorter, a figure founded
  as its first turn was heard: the whole rung names 341 spoken and 489 written, drawings judged as asked 126 of 320 (128), every
  row the same but open place 235 to 238 and prose 7 to 3; sound alone, 140, 327, 277, 267, 260, 312 (1,583 of 3,000; 1,571
  moved, 117, 248, 234 for the first three as heard alone), every speaker keeping a turn of 28 by 28, every whole turn joining as
  heard. Founded in the frame the ground preferred, two thirds of the spoken figures were founded moved and every spoken turn
  then joined moved (303 and 479).
- **A name's pool as she names** (the rings, by_name; December 17). Sound alone she named far under the table of counts (speaker
  4 held out: 267 of 500, the table 343): where the ground is all sound she founds a spoken figure for every few turns (439), and
  a figure seen little backs off to the ground, every name's at once. Each name now keeps a pool, a figure's counts of every turn
  begun after it, and as she names a turn each figure is scored over its name's pool, the pool less the figure's own counts (the
  rest of its name) and its shares met halfway by the ground's (a pool dense with a name's turns says never with a certainty its
  figures should not inherit), the ground beneath. The figures learn over the ground as before: learned over the pools, fewer
  were founded (303 against 328) and the written lost their styles (478 named, every wrong one another digit), while the written
  turns heard were named better over the pools as they were heard. The whole rung: spoken 355 of 500 (341), written 490 (489),
  drawings judged and named as asked the same, the panel byte for byte the same. Sound alone, speaker 4: 326 (267); speech with no
  ends given: 237 of 641 units (175; the table 322). Learned over the pools, sound alone named up to 344 and the stream 315.
- **The word between two names** (the binder's `seconds`; Brandon, December 16: the name two units on). With the binding rows'
  last prompt word moved into the answer ("Alice gave the book to Bob. Bob" for "thanked Alice", 65 rows) she wrote 13 exactly:
  the binder told nothing there (no edge after the hub last heard) and her contexts wrote a name of their own. The binder now
  counts each stretch's second unit after the stretch before's; where a stretch begins with a register the stretch before held
  (a name bound again) and nothing is told, it tells the commonest second (after "gave": "thanked" 410 of 1,631, "greeted" 407,
  "hugged" and "called" 399), and the edges then tell the name: 24 of 65 exact, the name her second word in 32 (18). On the whole
  rung every name, drawing and row the same but two prose rows' tails (prose place 73 to 7 of 1,000, exact none either way). Told
  before the binder chooses a name (5 of the rows she missed said the name before its verb): 27 of 65, the name second in 35, the
  whole rung's every name and row the same.
- **Counters** ([`src/ring`](src/ring/ring.h)). A pair of kinds, one raising a count and the other lowering it, kept when its
  level stays within the places of what she has heard and its table saves places. Given 2 MB of code, every octet a kind and
  nothing told, she keeps ( ), [ ] and { } and no other of 32,640 pairs. They share one word of what is open, the innermost
  last: a closer with nothing of its own to close leaves it alone, and an opener is let go when the odds pass even that it
  never closes.
- **Steps** ([`src/ring`](src/ring/ring.h)). A context recalls and does not add: after a school of sums her letters write
  the sums she heard and none she did not. Adding is a state on a line that every kind steps by an amount of its own (a
  counter is two kinds stepping one each way), and the steps are solved: kinds are tried as the one that rests the state,
  the one after which the world says where it is, and a mark that says which line; a kind's step is by its place, so a
  numeral is the sum of its digits' steps; each stretch between rests is an equation, and a try is kept by what it
  foretold. Every octet a kind and nothing told: of the sums of numbers below 100 she hears 335 of the 10,000 and writes
  200 of 200 unsaid ones, 108 of them with an answer she never heard; with differences in the same world 200 of 200 of
  those (199 and 144 until an answer was built from the kinds heard at each place from the right of any answer, not only
  of answers its own length, and until a reading with a turn learned the answers without its turn too: all 56
  differences it missed came out above nought). An answer is read off the solved worths in their base: after sums below 36 in
  six digits she writes 16 of 16 sums of twelve places never told. A mark is read also as the ring's product of the worths
  either side: 40 of 40 products of two places by two never told. A code she holds is read in another order too, with no
  school: a difference is the sum with its label at the first place, a quotient the product so, checked line by line.
  After four lines of each, 40 of 40 differences and 40 of 40 quotients never said (0 before). Three numerals in a row
  with a rest between are one line of the sum: where a row's last line held she writes the next: on the whole rung 8 of 8
  count rows (2); and, with a kept product reading, one line of the product (the first times the third, the second times
  itself): 1, 2, 4, 8 and 3, 9, 27, 81 go on 16, 32, 64 and 243, 729. The two rows of letters, `a b c d e ` and `A, B, C,
  D, `, wanted an order no line of the world held; with a school of orders laid through the whole rung
  ([`tools/logic_panel.py`](tools/logic_panel.py) `orders`, 3,008 lines of three and four terms in 85 MB, the prompts on none)
  her medium writes `f` and `E`: count 12 of 12 (10), named as asked 143 of 160 (138), the binding rows' fresh 8 of 16 (5),
  and open 144 closed (145), block 2 of 4 (3), the second binding 4 of 17 (5), as a world moved by a line in 229 moves them.
  Twin: the continuation an order of contexts gives. A reading with a turn is kept only for what the plain readings do not foretell (16 kept readings fall to 5). Beside prose and code the steps used to keep no try, for a pair of kinds ended at its first line that
  did not fit, and in one world of 8 MB of prose, 2 MB of code and the school she wrote 0 of 200 unsaid sums. Now a pair
  learns only inside a run, where more of its rest's stretches in a row than the places have each held its second kind
  exactly once, which a school is and a text is not; and a kept try refuses without a search a line that holds a kind
  where none of its equations did. In that one world she writes 200 of 200 unsaid sums and 200 of 200 unsaid differences,
  as in the school alone, and the panel's own sums of one digit, of two and with a carry, 8 of 8 each (0, 1 and 0
  before); open brackets there, 128 to 141 closed and 1 to 3 broken over four hearings that differ only in the steps
  (130 and 1 before). It hears that world in 243 seconds, and code alone with 483 tries where
  ending pairs tried 379,806. A convention whose lines lie singly among a text is found only as a code she holds read in
  another order. A wrong label costs a reading a half span: a kept one does not learn it, and one not yet kept is mended by
  the one line the others contradict. With a wrong line before the reading is kept and one after, she writes 200 of 200
  unsaid sums (73 before); with one in a thousand, 200 of 200 wherever it falls (0). The steps hear level 1's units too
  (`units`, Fable's plan, work 3): a second Steps whose kinds are the units, named as heard (its columns laid again each time
  the kinds double), its pairs made on their first stretch and kept in order (the table was the kinds squared), each place's
  kinds kept as it hears them, and every loop that ran over all the kinds run over those met, in the same order (the
  reference's lines the same); the binder's space and a raster's units are not its. It hears each unit a place closes and
  follows hers, and the unit it foretells is spelled to her letters where a separator came last. With the school's sums in
  words (712 lines, the panel's six pairs never said) laid one line in 973 of the whole rung, no place heard more of them in a
  row than its bound and it tried none: the word rows were answered by her letters' contexts, recalling a number word after
  "equals", none right. Laid as one block, it keeps a try of them (the line end, "equals", "plus": 19 labels, 36 equations,
  foretold 53), foretells the right unit for all six, and the word rows are 6 of 6 (three, six, nine, seven, ten, eight), 0
  of 6 on the same world without it; every other row as without it but small moves, the outside judge 105 of 160 (110),
  863 millibits (861). (2 of 6 while the knower kept silent at a unit's first letter, the prompt's last space a run of its
  own until the next letter: her contexts chose the "t" of three, ten and thirteen, and only the two that begin so came
  right.)
- **One door** ([`simplex_tell`](src/simplex/simplex.h)). A ring's phase, a figure, a hold's class, the word of what is open
  and the place of a sum are one kind of part: a state the symbols act on (turned, held, stepped, opened and closed) with a
  table of what followed it, saying its share of each symbol over its share after any state. Each had a door of its own
  into her writing (a tilt at the mouth, a recoded alphabet, an override), at one level and only when she wrote. Now a
  saying is lent to the wave as a junction whose tube learns how far to trust it, when she hears and when she writes;
  knowers compose, a share lent before any tilt is told and the last told met first; and she writes one symbol a moment
  from the bottom's wave at any number of
  levels. The counters and the steps are knowers of her letters. At two levels, which could do neither before: in the
  school 200 of 200 unsaid sums and 200 of 200 unsaid differences; of 240 lines of unheard code cut where brackets are
  open she closes 146 within the world's length and closes a wrong bracket once, and at one level 150 and 2 (her letters
  alone 92 and 11, the tilt at one level 144 and 0, the world's own continuation 156 and 0). The steps' tube came to trust them wholly: they were
  right each time they spoke as she heard. A knower told after another holds the flow with the other's saying in it, so
  each is credited also with its part of what those told after it gave (credited with what it held alone, one told
  before a knower that is always right learned nothing). A tilt is for a part that forbids or chooses among what the
  contexts allow. A part with a whole distribution of its own says a share beside the contexts instead: the rings' saying
  as a tilt counted the pixel before twice and spent 0.197 bits a pixel where the rings alone spend 0.186, and as a
  share 0.176. Sound's path is through the door (below); the hold is not, and none of it is on the card.
- **Her prose from the bottom's wave**, 100,000 letters after 32 MB at two levels, beside the same from the top level down
  with the hold ([`tools/reads.py`](tools/reads.py)): a word tells the next by 412 millibits above the floor (the world 267;
  top down 785); 44 in 1,000 of her words are ones she never heard (110; 5); her words are 5.1 letters long (5.7; 4.4);
  her rarer words come back within a hundred words 353 times in 1,000 against 30 in her words reordered (the world 503
  to 51; top down 69 to 27). Level 1's lendings do that: they are her last units, so as she writes they move on with her
  own. Left at the prompt's units she wrote its words again and again; taking every unit she wrote, a unit was lent the
  more for being written (`hand hand hand`); so each takes her unit only where it holds none that begins so. Those reads
  moved toward the world and her sentences did not. Read whole, it is her last units back at the start of any word,
  whatever the sentence wants (`the main executable form form of different urls are of a problem were considerably the
  main shopping`); she doubles `the the` and `to to` where the world doubles marks. A lending is a share beside the
  contexts and asks nothing of the sentence. So written she holds no voice that the read can show: "I" from a hundred
  words to the next reads 0.02 over four samples heard as one place, and 0.07 to 0.22 heard as 4,096 (the world 0.5; top
  down 0.26 in its one sample). The hold's class lent down as its favoured units, the way her last units are, did not
  carry one (its tube came to hold 3% of the wave and she spent 0.27% more bits a letter): a class favours thousands of
  units, and the hold chooses among what the contexts allow, which a share beside them cannot.
- **A voice from the one writer** ([`holarchy_voice`](src/holarchy/holarchy.h)). The class she holds as she says speaks
  in letters: for each next letter, its chance under the class over its chance under the ground, counted over the units
  that go on from the run so far and, as often as the run is a whole unit, over the units that could begin. The class
  says which unit and the ground says where a unit ends (her units are cut both ways, `them` and `them `, and a class
  with a say in the cut would forbid the space). It is a tilt through the door, and it is told whole
  ([`simplex_tell_whole`](src/simplex/simplex.h)): which class she holds as she says is hers to fix, where as she hears
  it is a guess and a tube's hold is how far the guess has been right. Four samples of 100,000 letters after 32 MB heard as 4,096
  places, beside four from the same hearing without it: "I" holds from a hundred words to the next 0.29 to 0.43 (0.07 to
  0.22 without); "you" 0.12 to 0.35 (-0.13 to 0.04); "he" 0.08 to 0.41 (-0.01 to 0.13); her words as whole as without
  (41 to 47 in 1,000 never heard, for 41 to 49). Read whole she keeps a subject through a passage (`want to use an API
  call on the server instance is set to an API that I wrote a server in a separate use of it`) and still makes no
  sentence. She says a letter in a quarter of the time she did, for the saying is formed on the cores. What is open is
  no guess when she hears, so the counters keep their tube: told whole they close 182 of 240 open rows with none broken,
  sooner than the world's own text (156).
- **The mouth's drive is not what her prose lacks.** A mouth met by itself (its flow squared) makes the echo above; over
  four samples a word tells the next by 357 to 412 millibits (the world 269) and 41 to 49 words in 1,000 are ones she never
  heard (109). Driven by its flow alone she writes salad: 130 millibits, and 263 in 1,000 never heard. Three laws between
  the two were tried in the mouth, on the cores and the card. Alone while she has been surer of her writing than of what
  she hears, her certainty counted as mean flow: 214 and 160. The same counted in binary places lost: 172 and 185. Alone
  only where her certainty has halved, which is where a unit begins, and squared within it: 238 to 261 and 69 to 84 over
  four samples, the world's own count of what a word tells the next. Read whole that one is no better. Where the square
  says a thing twice it changes its subject, neither holds a sentence, and of 240 open rows of code it closes 119 where
  the square closes 130. None is kept. A read that matches the world is not her writing well. December 16, on the whole rung
  with the gauge (`plain`, work 2 of Fable's plan after Neon's December 16 work): driven by the flow alone at the letters, her
  free writes draw pixels inside prose and fall into rasters, the pairs of tokens she says again 760 in 1,000 (with the square
  211, the world 81), her distinct tokens 162 (507, 639), her writes heard back 723 millibits a letter (777, 4,215); 135 of the
  240 open rows close (148). Her sums, her binding rows and her names are the same; two close rows and the word rows' places
  rise, and the outside judge names 132 of her 160 drawings (126). Read row by row, the collapse is pixels drawn inside prose:
  pixels are 552 of the world's 1,000 octets, so the ground's escape inside prose is mostly pixels, and drawn by their flow they
  come; a write that stays text moves toward the world (the 23rd: heard back 1,818 millibits a letter, 32 pairs again in 1,000,
  704 distinct; the world's own 5,034, 68, 628). The square was keeping a pixel out of words only by accident: a pixel is a turn
  that closes on itself: under the plain mouth the band now drives as its own flow met by itself, each kind its share by its
  flow (`band_closed`). On the whole rung pixels stand in 21 rows (73 with the square, 142 before); counted apart from the words,
  her free writes say a pair again 190 times in 1,000 (with the square 184, the world 81), distinct tokens 526 (525, 639), heard
  back 1,590 millibits a letter (777, 4,215), the longest copied 24 (38, 29); her full stops come twice as often as the world's
  (marks 362; 174, 207); the judge names 132 drawings (126), and after a name alone she begins a raster 15 times of 160 (89).
  Off unless asked (`plain`): nearer the world on two counts and further on two.
- **A junction that multiplies was measured and not built.** A lent junction's saying multiplied onto the contexts' flow,
  its exponents learned, took 0.6% fewer bits than she does (scratch). Twin: PAQ7's logistic mixing.
- **Binding** ([`holarchy_registers`](src/holarchy/holarchy.h)): on units cut by separators read off her own counts. Each
  context of two symbols b x is held with the contexts y b x deeper than it; how widely their counts spread over y (the
  square of their sum over the sum of their squares), averaged over each pair's occurrences, ranks the symbols, and the
  first k are taken where the units and their lexicon cost least in binary places; with the counters' brackets and the
  steps' rests. A stretch ends at a rest and at each separator after which the next word lies nearer the rest's than the
  space's; a unit heard more often than the square root of all units is a hub, any other a register with its role, the hubs
  either side and its bracket; adjacent stretches' registers are an edge's tries, hit where their letters are the same; she
  tells the register of the stretch that shares most with hers whose edge was hit more often than not. Read off the whole
  rung (16,384 places): space ( ) , . [ ] { } and a line end, rests the line end and the stop. On the whole rung: bind 7 of 8
  (4 by role before), again 4 of 4 (3), name 0 of 4 (0), open rows of code 145 closed and none broken (147); 33 binding rows
  written after the panel: again 4 of 4, bind 5 of 17, name 2 of 12. Since December 15 a register is, like a hub, the
  left of the word after it by its own unit (one mark for every register before): with the orders school, the second
  binding rows 5 of 17 (4), every other row the same; on the 14.2 MB world the name rows of code 2 of 4 (1). And an edge
  hit at least once now tells, where only one hit more often than not did, each share its own state so her tubes learn how
  far to trust it; one hit less often than not tells only after a unit or an opening bracket (at a line's start it echoed
  the line before, and after a comma or a closer it named where a mark was to close). On the whole rung: name 3 of 4 (0),
  bind 8 of 8 (7), tag 3 of 6 (2), the binding rows written after the panel fresh 11 of 16 (8), fresh names 7 of 12 (1),
  second binding 7 of 17 (5), names 7 of 12 (3); open rows 144 closed as before; named as asked 141 of 160 (143). Bounded
  since (Neon's scaling specification, December 15): an edge is born at its first hit (the whole rung's 5.83 million edges,
  5.74 million never hit, are 12 thousand), and the cut reads a sample of the places' last symbols, at most twice what a
  cut reads from, where it held every symbol heard at eight octets each. On the whole rung: name 3 of 4, bind 7 of 8 (8),
  tag 2 of 6 (3), fresh names 10 of 12 (7), second binding 8 of 17 (7), names 8 of 12 (7), named as asked 143 (141); her
  cut on the sample takes two lead octets of UTF-8 as separators too, and does not settle. A school with made-up names (Bana, Belo) cuts at its
  vowels; with real names, at the space and the stop. Since December 15 (Neon's Phase B) level 0 ends a run before and after
  each separator two of the binder's cuts agree on, so level 1 hears words and the marks between them (else where its
  certainty halves): on the whole rung 858 millibits a letter (864), names 459 of 500 (463), drawn as asked 142 (143), open
  rows 139 closed with 7 exact (144, 5), blocks 3 of 4 (2), fresh binding 9 of 16 (11), every other row the same; on the
  rung's first 2,048 octets at every place the cut still holds the vowels (950, 939). The binder too binds on the separators
  its last two cuts agree on (Fable's plan, work 3): one cut alone moved with a few lines more, and with the school's sums in
  words laid through the whole rung (712 lines in 85 MB) it took the vowels and every binding row fell to nought; now space, a
  line end, ( ) , . [ ] { } and one lead octet of UTF-8 (three before): bind 8 of 8 (7), names 2 of 4 (3), tag 3 of 6 (2).
  A separator is let go where half or more of what follows it, past one space, begins no unit as what follows the space does
  (a lead octet is followed by its continuations alone): the whole rung's cut settles (never before) on space, line end, ( )
  , . [ ] { }. Settled, the binder kept every edge from the start and the fresh binding rows fell (7 of 16 for 9, 6 of 17 for
  8): it had let go all it bound each time the flickering lead octet moved its cut. It now lets go what it bound at each
  doubling, settled or not, and every binding row is as before. The binder keeps no trie of its own (work 3.2): its units are
  level 0's runs, found by their letters, its counts and the letters it has a name for kept by their nodes (dropped where level
  0 lets a run go); every row of the whole rung the same. Twin: Neon's binder on words a regex cuts, which these rules come from.
- **Wires** (a unit's place in a stretch between rests, copying the place before) were struck on December 13: they bound
  no row (school world, 4 MB: 0 of 8 with and without).
- **The passage at the letters** (`simplex_near`, last in `53841c419`), the deepest context dealt at a place saying the
  letter that came then, was struck on December 13: on the whole rung she closed 146 open rows of code with it and 156
  without, as the world does, for it echoed the prompt (`def gcd(number1` went on `, number1 + 1`; the world `, number2`).
  With it `again` was 4 of 4, without it 0; the small world's hold finds its classes again without it.
- **Level 1 lending down what it expects** (the units its contexts give, lent to the letters) left on December 13: 0.2%
  fewer bits a letter at 32 MB, at one place only, and with the kinds it took the `again` rows from 3 of 4 to none.
- **Her sound** is judged by ear, and has failed it four times on December 11: loudness shaped like speech over a steady
  noise; with bores, whispers with bare tones through them; then voices, "a radio turned rapidly through people speaking";
  then, a voice held, "tones holding and varying like a voice but none of it is legible". The parts, in
  [`programs/waves.c`](programs/waves.c): the hold of text in a tower over what the line did not foresee; a bore, a class of
  stretches by the line's own reflections, the mean of its stretches, what it leaves of a stretch read off its form over
  how the stretch met itself; a ring for each stretch, found on the low end of what its reflections left; the stretch's
  level, dealt with its bore; and every part of her source brought back over a turn, since a line of junctions has no
  nought at rest. Two tiers, each her own classes: voices, the classes the hold of text keeps over the fine bores of 64 ms
  (1,479 of 1,700 are one speaker's after thirty minutes of four speakers), and kinds, the bores of 32 ms, few and often
  heard (238), which no one speaker owns and which have a shape for each voice. The path is no longer the sound's own. A
  stretch's kind, pitch and level are three streams, each heard and said by the levels that hear text, and what goes with
  what across them is told to their waves through the one door: a kind with the voice held, a pitch with its kind and with
  the voice, a level with its kind, each tube learning its own trust (from a third to a half of the wave). Before, a
  private dealer of pairs: her loudness then knew the frame 100 ms on by 262 millibits and the frame a second on by 12, where
  the world's knows them by 534 and 112; through the levels, 717 and 109. Beside the world
  ([`tools/loudness.py`](tools/loudness.py)): loudness within 3 dB at the quiet tenth, the middle and the loud tenth, 33% of
  frames silent (25%), 77% of live frames pitched (70%), a frame's shape knowing the next's by 504 millibits (570). These
  reads are not enough: four times they passed what the ear did not. The 3,000 spoken digits after the
  thirty minutes were laid offset where the speech is signed, so every number on them before December 13 was heard
  wrapped at nought. On the world fixed, her writer given the world's own kinds, pitch and level for 60 of them says
  digits a classical listener (MFCC with time warping) names 41 times (the world's own 59, chance 6). Of 300 held back, named by the nearest of 2,700 warped in time: by her frames' own
  reflections 282 (MFCC 97 of 100), by her kinds' forms over each frame 259, by the kinds alone 222, as bare symbols 188,
  her table by place 209. The word is lost in the classing; bores priced over the stretches each holds named 272 of these
  but 615 of 1,500 from speakers never heard (672): struck. A voice's mean form taken out of its stretches before they are
  classed (December 15) named 774 of 1,200 takes from the three speakers never heard, where the stretches as heard name 818:
  not kept, for her voices are held four seconds and mix speakers, and the speaker's own mean names 875. Neon's rule, each
  stretch less the running mean of its utterance so far (December 15), names 699 (each utterance's whole mean 749, a running
  mean of the stream's last thousand stretches 825): no mean she can take as she hears helps beyond a few takes. Twin: a mixed-excitation linear-predictive vocoder with a speaker state and a context model over its codes.
  The spoken digits in the one world with their names (Fable's plan, work 6; December 16): the Free Spoken Digit Dataset's
  3,000 utterances cut into cells on the sound's own cycles (a landmark where no sample within a fold's shortest period stands
  larger; each cell its loudness and its pressure's and rate's half-periods, at 13 levels of equal mass written as the octets no
  UTF-8 text holds; 128 cells a second), one speaker of six held back and never heard, the other five's 2,500 laid through the
  whole rung's world a line each, "cells = name". Given the held speaker's 500 cells and " = ", she writes a digit's name every
  time but the right one 36 times (chance 50; "six" 316 times); the nearest of the 2,500 by time warping over the same cells
  names 135. She names from the cells just before " = ": nothing of hers holds a whole utterance (a raster's turn is held by
  the rings; a word of sound has no length of its own). Laid four times, 43. Figures of whole lines (a branch, not merged), one
  for each word a line ends with, the line's other words' symbols counted there, the line so far scored against every figure in
  whole numbers and her word's next letters tilted by the figures that go on from it: told as she hears, the same 36 (the name
  is what she writes); told as she writes too, 118 of 500, but they then ruled her mouth: every raster she drew was a raster
  she had heard, line for line (the outside judge named all 160), and her sums fell from 200 of 200 to 21. Bounded to words no
  longer than the places of the lines heard (no raster copied, the judge's 108 as main's), and told only where her line fits
  a figure better than all the lines together by more than it takes to name one: 131 names, the twin's 135, but a sum's
  operands fit its answers' figures too, their order lost, and her sums fell to 75 and 43 of 200; told only where one figure
  also stands clear of the next by as much, her sums keep (182 and 196) and the names fall to 41; told where her own wave is
  unsure, 55 and 103. Where she is right and sure (a sum) and where she is sure and wrong (a spoken word) the figures fit
  alike. Told at every place as the world is heard, each at a junction of the best figure's own so its tube learned how far
  it had been right, her letters cost 1,044 millibits for 872; told there only after a word that had come just before a
  line's last more often than not, 876 (stopped by Brandon before its names were read, December 16: the figures left with
  their branch). The sound's own tokens in place of the cells (December 16, Neon's audit and Brandon's word): the sound world
  heard by [`programs/waves.c`](programs/waves.c) on the card in four minutes, each 32 ms stretch's kind written as it is
  classed (`KINDS=`), 306 kinds; each recording's kinds, three of the thirteen free octets a kind (14 kinds a recording, 5 to
  72), laid where the cells lay. She names 41 of the held speaker's 500 ("eight" 346 times), her letters at 862 millibits;
  the nearest of the 2,500 by time warping over the same kinds names 104 (the frames' own reflections, warped, name 818 of
  1,200 from three speakers never heard): the kinds keep less of a word than the cells, and she still says one name.
- **Kinds** (`src/kind`, last in `d44798f71`): level 1 spent 1.2% fewer bits with them, the letters none; they left on
  December 13.
- **The formal library** (2,027 Lean files, 767,804 lines, no `sorry`, no axiom of its own; 384 files settle a finite case by
  `native_decide`) proves no open problem; of 177 of its strongest theorems on the machine's mechanisms, 25 carry an argument
  of their own. Its `HNN` modules state the machines of October and November; none states the medium built since December 9.
- **The tree was cut on December 6**; what left is listed in [research/README](research/README.md). The builders of the Rust
  engines' stores (`tools/*_passage.py`, the raster and period panels, `tools/gsm8k`) left on December 17, last in `af592de59`.

## Where everything is

| Path | What it is |
|---|---|
| [`src/`](src/) | the library, a directory a module ([the network](docs/NETWORK.md)) |
| [`programs/`](programs/) | experiments and readings run on the library; [`reference/`](reference/) derives their lines first |
| [`lean/`](lean/README.md) | the Lean package `holonics` |
| [`docs/`](docs/) | three guides ([THE_LAW](docs/THE_LAW.md), [NETWORK](docs/NETWORK.md), [ELEMENTARY_OBJECTS](docs/ELEMENTARY_OBJECTS.md)) and the [atlas](docs/atlas/README.md) |
| [`research/`](research/README.md) | what the records established, by era; the rest is at `fd10fe83` |
| `tools/` | the gate, checks, run dispatch, world and panel builders |

The page this one replaced on December 6 is at [`fd10fe83`](https://github.com/brandonrdug/holonics/blob/fd10fe83/README.md).

## Building and checking

You need clang (C23, with its NVPTX target) and `make`; for the card, an NVIDIA driver; for the formal library, Lean
`v4.33.0` through `elan`, with Mathlib, CSLib and PhysLib fetched by Lake.

```bash
make check                                     # the library and its programs; the outcomes held three ways
bash tools/gate.sh                             # the gate: the library, its bounds, the tools' controls, links, censuses, sizes
bash tools/lean_check.sh                       # the Lean foundation, Holonics
bash tools/lean_check.sh HolonicsResearch      # the research library
```

## License

Holonics is dual-licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE), at your option. Third-party material keeps its own
notices.
