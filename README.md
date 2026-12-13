# Holonics

Holonics is Brandon's research programme: a mathematical, physical and computational framework for how situated things exist, interact,
change and become observable. It starts from the reality of difference: nothing is observed except as a difference that some receiver
can read. Its ambition is one account of those dynamics that holds from number theory and physics through to living tissue, and a
machine built from it that is useful on ordinary hardware. The **HNN** is that machine and **Athena** is its learner.

Brandon works on it with AI agents (Claude, and earlier Codex) that write most of the code, proofs and records under his direction. The
work is public so that anyone who finds it can see what we think, how far it has come and where it has failed. Nothing here is for
sale.

## State (December 12, 2026)

This section is the one place the state is kept; it is rewritten in place.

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
- **Fusion** (gluing contexts with one future) glues "th" and "wh" on a small world; on the stream it costs 9 to 17 points.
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
  a pixel (context tree 1.39, xz 1.42), finding the row above with no width given.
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
  name 376 of 500 kept back as black and white does (371 with each band's neighbours alone), in 49 MB of counts for every
  figure where one cell of sixteen kinds held 411 MB a figure. Held by the figures too, the finer bands founded a figure on
  every digit's noise (341). The figure she holds for a turn she says is hers to fix, and its share holds the whole wave as
  she draws. Her mouth met each grey's flow by itself, so ink spread over fifteen greys lost to nought (123 inked in 1,000,
  the world 179); it now draws a pixel a band at a time, nought or not and then the Gray bands: 186 and 179 over two
  samples, drawn as asked 128 of 160 and 112 of 150 (121, 113), named 376 and 370 (386, 370: naming moves 16 between
  samples). Black and white is one band and does not move: 133 inked, 118 drawn, 379 named. A whole turn is scored on the card at its carry, a lane a figure, and the card writes the same squares
  as the processor standing in for it (2,000 digits heard and 256 written in 11 seconds; 32 standing in). On all 60,000 digits, in 12 minutes on
  the card: the same rings, 2,139 figures (342 holding one square), 0.159 bits a pixel against 0.196 without figures, and her
  squares a median of 47 pixels from the nearest heard (the world's own 34). The card waits on one square at a time; many
  squares heard at once, as text's places are, is not built. Sight is in her one wave: the rings are a knower of the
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
  for by its name and the dark corner every raster has; on the name alone she begins a raster 96 times of 160. Joined
  first she drew fragments (84 of 160; 326) though she heard as well as apart: the counters tell at every moment once
  they keep a pair, and were told before the rings lent their share; a telling holds the flow as it stood, so theirs
  took the wave with no rings in it. Now a share is lent before any tilt is told, and the reference holds it: under the
  old order her squares come 7 to 18 pixels from any she heard, under the new 1 or 2. The voice in this world is not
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
  200 of 200, 156 rows closed and none broken, 451 of 500 named. Beside the card the rings score each whole turn on it and mix nothing
  as they hear (`unsaid`), which the reference holds to learn the same: on one core that pass alone took most of 685
  seconds.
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
  After four lines of each, 40 of 40 differences and 40 of 40 quotients never said (0 of 40 before, after 128 lines). A
  reading with a turn is kept only for what the plain readings do not foretell (16 kept readings fall to 5). Beside prose and code the steps used to keep no try, for a pair of kinds ended at its first line that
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
  unsaid sums (73 before); with one in a thousand, 200 of 200 wherever it falls (0).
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
  the square closes 130. None is kept. A read that matches the world is not her writing well.
- **A junction that multiplies was measured and not built.** Every second path enters her wave as a share taken in turn
  before the contexts. Beside her own machine, in scratch, each lent junction's saying was made a tilt multiplied onto the
  contexts' flow. With every exponent one it doubles her bits (4.33 a letter against 2.06 over 4 MB): her last 4, 16 and
  64 units say one thing three times and a product counts it three times. With exponents learned as she hears, it takes
  0.6% fewer bits than she does (her lendings as built are worth 1.5% over none). Her contexts' own junctions multiplied
  the same way take 0.6% fewer. Twin: the logistic mixing of PAQ7 and after.
- **What a passage keeps, by class** (`passage`, [`holarchy.h`](src/holarchy/holarchy.h)). In place of the lendings, each
  unit said at her place since the prompt stands in a class, the shortest stretch (1, 4, 16, ...) holding its last saying
  and the places of her count, with a rate: how often a unit standing in it came back a moment, over the moments units stood
  in it, counted as she hears. Classes whose returns level 1 believes less than the ground are lent as a share by their
  rates, the rest told as a tilt. A unit's first letter is told too: the run so far is whole as often as units ended there,
  and as often the summands' share of a unit begun is lent. As she says, whether the unit begun is a standing one is dealt
  by its share, and the unit spelled inside that side, its first letter the letters' own. Heard as one place, 32 MB take
  1.773 bits a letter in the last tenth against the lendings' 1.816. In four samples of her writing the words the world says
  one to three times come back within a hundred words 6 to 33 times in 1,000 (the lendings 6 to 14, the world 217 to 258),
  words doubled 3 to 5 in 1,000 (8 or 9 before the unit just said had its own stretch, the world 1). Told whole by the
  standing units' rates, a first letter glued pieces into a word the world says once ("thas" 159 times in 18,249 words);
  told as a factor, with a drawn unit spent, the same pieces came back throughout ("ing", "ed").
- **Wires** (`wired`, [`holarchy.h`](src/holarchy/holarchy.h)). A unit's place in a stretch between rests counted in its kind,
  and a wire the j-th of a kind copying the i-th of that kind in the stretch before, kept where it saves more than its name,
  every letter tried as the rest. Over 32 MB of prose (counted apart, a sentence's end the rest) 373 wires are kept and
  save 26 millibits a unit; the first of the kind of "Alice" copies the sentence before's first 61 times in 100. Heard
  with kinds and level 1's expectation at one place, 32 MB take 1.822 bits a letter in the second half (1.824 without
  wires, 2 h 19 min). The bind rows stay 0 of 8 ("Bob thanked " gives "Pakistan"); their letters in place rise from 108
  to 135 in 1,000. Every rest whose wires pay is now kept, and places are counted plainly beside places in kinds (a name no
  kind holds can be copied). After 8 MB of prose with 2,000 pairs "X gave the cup to Y. Y thanked X." laid through it
  (forty names, none the panel's), one bind row comes: "London is north of Paris. Paris is south of " gives "London"
  (kinds alone none, the lendings none); the giving rows answer with a school's name ("Bob thanked Mason.").
- **Level 1 lends down what it expects** ([`simplex_expected`](src/simplex/simplex.h)): the units its contexts give as much
  as one part in 2^8 of its wave, each with its share, lent to the letters as her last units are. Heard so as one place
  on one core, 32 MB take 0.20% fewer bits a letter, 0.4% in the first third and next to nothing in the last, at two
  fifths the speed. Four samples of her writing with it read as four without. (One sample read a voice, "I" 0.23 and
  "he" 0.22; the next read none; a read of one sample of this length moves by a tenth to two tenths.) It is the way
  what level 1 knows reaches her one writer, kept for the kinds; it is not on the card, so the readings above, heard
  as 4,096 places, are without it.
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
  reads are needed and are not enough: four times they passed what the ear did not, and a read of bare tones I leaned on
  finds them in the world's own speech from 1 to 31 frames in 100 by the speaker. No word is claimed; this form has not
  been heard. On the 3,000 spoken digits after the thirty minutes, a table per name of her 32 ms kinds by place names 171
  of 300 held back (MFCC with time warping, 97 of 100). Cut where the line's certainty halves, every 2 to 3 ms, with no more
  reflections than a quarter of a stretch, its bores name 146 by table and 150 nearest; with the voice's line run over the
  samples first, 144 and 158, and of three speakers never heard (500 takes each) 137, 113, 304 against 126, 136, 298. Units
  her levels cut over them name 155 and 171. Twin: a mixed-excitation linear-predictive vocoder with a speaker state and a context model over its codes.
- **Kinds** ([`src/kind`](src/kind/kind.h)). She had no nearness between contexts: after "the alpha sat", "the beta sat"
  (20 times each) and "the alpha jumps" (5) she gives "jumps" none in 1,000 after "the beta ". (Interior modes, each context
  joining the mode whose futures agree with its own, gave it 31 and nothing on real text, so they are not in the medium.) A
  kind is a class of units that stand where one another stand. Neither the kinds nor their number is told: units are dealt
  into kinds by exchange, and the number of kinds doubles while what the kinds' order and their members' names take to say
  falls. Each kind keeps a ring of its last members; a medium of its own hears the kinds; and what that path and the rings
  expect is lent to level 1's wave as a second path. Beside the words it pays and in their place it costs: on 8 MB of
  prose as words, one small model run each way, the words take 7.78 bits each, kinds and places in their stead 8.16, the
  words with kinds and places beside them 7.27. Over her own units at 8 MB she keeps 256 kinds (128 at 2 MB), some plain
  to the eye (`government term system file package error solution problem`; `change install detect need start limit
  execute check fix`; `tion ion ture ence sion`; `government. energy. device. example. file.`), and level 1 spends 1.2%
  fewer bits on the units it knew, tenth after tenth; the second path's tube holds a fifth of its wave. None of it reaches
  the letters yet: with level 1 lending ahead they spend 1,944 millibits at 2 MB with kinds and 1,942 without, for a
  ring member's share is too small to be passed down. So nothing she writes has changed, no name comes back, and the
  alpha and beta are not asked again. It hears at a quarter of the speed, at her place, on the cores.
- **The formal library** (2,022 Lean files, 766,917 lines, no `sorry`) proves no open problem; of 177 of its strongest theorems
  on the machine's mechanisms, 25 carry an argument of their own.
- **The tree was cut on December 6**; what left is listed in [research/README](research/README.md).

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
