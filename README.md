# Holonics

Holonics is Brandon's research programme, a mathematical, physical and computational framework for how situated things exist, interact,
change and become observable. It starts with a difference that a receiver can read. The aim is to explain
these dynamics from number theory and physics through to living tissue, and to build a machine that is useful on ordinary hardware.
The **HNN** is that machine and **Athena** is its learner.

AI agents write most of the code, proofs and records under Brandon’s direction. The work is public so that anyone
can see the ideas, the results and the failures. Nothing here is for sale.

## State (December 21, 2026)

`main` is Astra's `codex/locale` (at 413a98c51) with four changes from the 4 GiB thread inside it (a return earns only beside a
knower; a name stands at a grade by its own count; a reading writes its numeral in the frame of the labels that begin as the line
has; the binder's settled cut is read again where level 0's cut moved), and Astra's ordered hearing from `codex/competing`
(5b3233996: on 16 MiB the same 1,717,852,823-octet state, panel and writes, in 27.4 s against 30.6). On top stand the C of
`codex/impedance` (the hold divided again at a question, its projection through the spelling tree, the clock's limit on an
entrance she wrote herself, private file views for a reading), the writer described under [Her writes](#her-writes), multi-core
parallelization of binder/steps/tell_places without crew contention (6135842fd: byte-identical 32 MiB state `884e41d3698df263`,
serial `wait_rest` stall cut from 67.6 s to 137 ms, `steps_rest` 18.6× faster, GPU utilization lifted from 9–12% to 73% median /
100% p90), removal of the fixed 3 GiB `figures_most` budget via `witnessed_exits` (K2 in both orders, all six speaker folds at
2,906/3,000 written and 2,244/3,000 spoken against 2,906 and 2,245 with the cap, 36/36 word sums, and 4 GiB digits held), and
a writing-only chiral+empirical delimiter guard (`guard_closed` / `counters_guard`, formalized in
[`MyhillDyck.lean`](lean/HolonicsResearch/HNN/MyhillDyck.lean)) that eliminates unmatched closing delimiters across the panel
(47 → 0 at 87 MB and 63 → 0 at 4 GiB, `open` broken brackets 1 → 0, zero exact-row regressions, phase-invariant `selection.tsv`
`arc_cost` improved by 22.8 at 87 MB and 1.3 at 4 GiB with 152/68 and 146/74 rows better vs worse), and removal of the fixed
2 GiB `steps_most` cap via exact matroid/witness pruning, deferred `READ_TURNED` admission with exact turn-character support
pruning, sound `foretelling()`, and retired-try compaction (`EndedTry` 16-byte sentinels + dead-slot recycling, formalized in
[`MatroidPruning.lean`](lean/HolonicsResearch/HNN/MatroidPruning.lean) and mirrored byte-for-byte in
[`reference/rings.py`](reference/rings.py): K2 in both orders keeps 832/832 arithmetic, 6/6 word sums, 8/8 quotients, 384/384
clauses, written/spoken digits and drawings while cutting `steps` state from 380 → 187 MB on `swsp` and 299 → 116 MB on `wsps`,
and cutting `00.bin+17.bin` unbounded peak RAM from >1.5 GB to 263.6 MB). The State
before this one is at `git show 63ad60cfc:README.md`.

### What she answers

On two freshly trained states, the schools first and the schools last, the reader at db1159f1b gives **6/6 word sums, 8/8
quotients, 832/832 other arithmetic answers and 384/384 clauses in each order**; the six mixed speaker folds keep 36/36 word
rows. Against the previous `main` (5cf38f8b4), eed5c3978 won 36 rows and lost none on the six hearings, 6 and none with the
schools first, and 197 against 4 with the schools last. These are 1,678 short questions a history. They say little about prose
or conversation, which her writes below show as they are.

### Four gigabytes

413a98c51 (the engine of 63ad60cfc in all but the ordered hearing, which writes the same state) heard the practice arm of
curriculum v3 to 4 GiB in Astra's run of December 20: one stream of text, sound and drawings in 33 parts. The engine one step
behind it (ee15d753d, before the binder's recut and the two `locale` merges) heard the same stream in the 4 GiB thread's run.
The writer came after both. Hearing price is millibits a
reference byte on the 220 held reference passages, each priced on its true prefix; its twin is PPMd of order 12 trained on the
same stream to the same part, priced on the same passages.

| | 87 MB | 256 MiB | 1 GiB | 2 GiB | 4 GiB |
|---|---|---|---|---|---|
| Hearing price, 413a98c51 | 2,160 | 2,118 | 2,065 | 2,051 | **2,041** |
| Hearing price, ee15d753d | 2,160 | 2,117 | 2,065 | 2,051 | 2,040 |
| PPMd, order 12 | 2,169 | 2,095 | 2,097 | 2,124 | 2,079 |
| Unseen differences, of 200 (both) | 200 | 200 | 200 | 200 | 200 |
| Other arithmetic, of 632 (both) | 632 | 632 | 632 | 632 | 632 |
| Word sums, of 6, 413a98c51 | 6 | 6 | 6 | 6 | 6 |
| Quotients, of 8, 413a98c51 | 8 | 8 | 8 | 8 | **8** |
| Quotients, of 8, ee15d753d | 8 | 8 | 8 | 8 | 0 |
| Clauses, of 384, 413a98c51 | 383 | 384 | 384 | 384 | 381 |
| Longer completions, of 65, 413a98c51 | 18 | 15 | 28 | 25 | 11 |
| Longer completions, of 65, ee15d753d | 18 | 17 | 26 | 22 | 9 |

On 413a98c51 her price fell on 204 of the 220 passages from the first reading to the last; at 4 GiB her written, spoken and drawing
scores were 482 and 384 of 500 and 106 of 160. The engine of December 19 (e16aa5880), heard on the same stream, read
89 of the 200 unseen differences at 4 GiB. By source on 413a98c51, in millibits a reference byte (the PPMd twin is measured on the
whole set only):

| Source | world | fresh | dialogue | theory | logic | code | science | wiki | harness | acts | books | transcript | math |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 87 MB | 2,191 | 2,170 | 2,480 | 2,019 | 1,460 | 2,338 | 2,208 | 1,599 | 2,513 | 2,439 | 2,164 | 2,447 | 1,674 |
| 4 GiB | 2,056 | 2,072 | 2,365 | 1,954 | 1,436 | 2,110 | 1,945 | 1,392 | 2,326 | 2,315 | 2,002 | 2,199 | 1,657 |

**Quotients.** Both runs keep a division reading (the product before the reveal) that had foretold 10 and named no label wrong
by 2 GiB. On 413a98c51 it is still there at 4 GiB and answers all eight. On ee15d753d it ended: the stream past 2 GiB holds lines
such as `23/2 = 6.5` and `20/3 = 6.7`, and a science line that reads as two divided by one equalling ten; the first label it
names wrong ends it. Parts 17 to 32 of that run are being heard again from its 2 GiB state with each end of a reading logged, to
name the rule before any mend.

**Longer completions.** The stream pairs `greeted` and `thanked` about equally after a sentence of giving (some 130 and 127 a
part). On ee15d753d, priced on the true prefix, `thanked` cost 0.2 bits a byte at 2 GiB and `greeted` 2.4; at 4 GiB the
reverse, and ten of the fourteen rows that fell write `greeted` and the right name.

### What her 10 GB hold

Her state at 4 GiB is 10.1 GB on 413a98c51: levels 5,395 MB, steps 1,955, binder 1,324, figures 895 (their counts on the card, 3,070
MB), comparisons 54, mouth 38, counters 2. The steps stand at a room the program sets, not one grown from what she heard. The
parts below were read from the ee15d753d state, whose steps have the same 2,437,934 rows and 77,649,198 terms.

- **Steps.** On the 4 GiB checkpoint recorded above, their room was a fixed 2 GiB cap (`steps_most`, an eighth of 16 GiB in
  `programs/athena.c`): 72,190 live unkept tries held 1,233 MB, 1,121,681 retired tries kept 25 words each (213 MB), 17,711
  places' courses held 302 MB, 1,654 kept tries 157 MB, and 7,618 pairs 47 MB. `steps_most` has since been removed: retired tries
  compact into 16-byte `EndedTry` sentinels with dead-slot recycling, provably unmendable collisions are pruned via exact matroid
  circuit witnesses (fast two-half disjoint witness plus `solve()`, formalized in
  [`MatroidPruning.lean`](lean/HolonicsResearch/HNN/MatroidPruning.lean)) on `span_n = n_rows + n_labels` so saturated-rank tries
  cannot linger, `READ_TURNED` admission defers until `READ_PLACED` fails and prunes dead turn characters by exact support
  intersection, and unkept tries with `n_labels <= 1` or unmendable collisions cannot hold pairs open via fake `foretelling()`.
  On K2 in both orders `steps` drops from 380 → 187 MB (`swsp`) and 299 → 116 MB (`wsps`) with zero exact-row loss.
- **Figures.** On the 4 GiB checkpoint recorded above, their room was 3 GiB of the card (`figures_most`, a quarter of 12 GiB):
  1,253 figures at 2,569,776 octets each. `figures_most` has since been removed: pricing an unnamed turn as a named one is,
  with `witnessed_exits` guarding the comparison reader so un-witnessed exits cannot collapse its votes, levels the figures by
  itself without a fixed cap while holding K2 in both orders, all six speaker folds (2,906/3,000 written, 2,244/3,000 spoken,
  36/36 word sums), and 4 GiB digits.

### Her writes

[Coherence](tools/athena_progress.py) reads four things of the free writes, the reference answers read the same way first: of the
code rows' lines after the first, those inside a run that parses as Python (no code runs); the thirds of each world write read
as its prompt's own source by a byte trigram table of the first lesson, and the jumps between thirds; dialogue rows nearer their
own reference than the others' (beyond the prompts' words), and those taking more words from their own prompt; and the middle
millibits a letter on the world rows, hers and the world's. They are readings of her writes, not targets.

The same saved states of the 4 GiB run, read by the writer before this one (63ad60cfc) and by this one, before → now:

| | Reference | 87 MB | 256 MiB | 1 GiB | 4 GiB |
|---|---|---|---|---|---|
| Whole writes in their prompt's source, of 88 | 53 | 19 → 34 | 15 → 31 | 15 → 34 | 13 → **34** |
| Thirds read as the prompt's source, of 264 | 199 | 116 → 142 | 108 → 142 | 104 → 134 | 107 → **144** |
| Jumps between thirds, of 176 | 42 | 95 → 63 | 113 → 73 | 97 → 62 | 105 → **57** |
| Code lines in a parsing run | 36 of 97 | 10 of 68 → 16 of 137 | 6 of 66 → 4 of 121 | 15 of 67 → 19 of 142 | 7 of 60 → 18 of 134 |
| Dialogue nearer its own reference, of 8 | 8 | 5 → 5 | 4 → 2 | 2 → 6 | 6 → 5 |
| Dialogue taking from its own prompt, of 8 | 7 | 7 → 5 | 8 → 8 | 6 → 6 | 4 → 6 |
| Middle millibits a letter (the world's) | | 1,167 → 2,026 (2,230) | 1,196 → 2,045 (2,209) | 1,154 → 1,834 (2,146) | 1,121 → 1,801 (2,107) |
| The reference letters' issued price, mb/B | | 2,605 → 2,366 | 2,528 → 2,302 | 2,525 → 2,282 | 2,521 → 2,240 |

The arithmetic, quotients, word sums, clauses, bindings and counts of every reading are the same row for row in number, no
sensory octet appears, and hearing is unchanged. What changed is the writer alone
([the derivation](research/READERS.md#evidence-on-the-odds)): the class evidence multiplies the odds of the text exits from the
reply's first letter, follows her own finished words, and pays for a release from the durations once the reply is as long as the
question. She now holds to the kind of material she was asked about about as often as two references in three. She does not yet
answer: the lines that parse are a larger count and no steadier share, and the dialogue rows move both ways. On freshly trained
states it is not free either: K2 in both orders gives 1 row and loses 8 (names and open code) of 1,814 a side, and the six
hearings give 21 and lose 19 while 86 more of their 1,435 open rows close. Counted over every starting phase instead of the one
that fell, from each reference letter's width, the names are as they were (15.1 and 15.5 of 44 whole before, 15.0 and 15.3 now),
the bindings are unchanged, and the open code rows lose 0.9 of their 8.3 of 240. The lost names had been lucky: the first letter
of the right one held 6 to 9% of the wave under the writer before too.

Tried on the same states and left out:

- **The durations dropped altogether.** As close to the world's price (1,809 at 4 GiB), but names and longer completions are lost
  on both states read, and marks at 4 GiB.
- **Operator flanks and passage recurrences** ([`impedance.c`](src/hold/impedance.c)) as odds, over 87 MB, 1 and 4 GiB together. The
  flanks lower the whole writes in their source from 102 to 89 of 264. The recurrences raise them to 109 and take the parsing
  lines from 53 to 33. The exact rows hold either way. The module is read only by its controls.
- **A third level cut at the learned walls** (`hold_wall`). Its units are real, 156,758 live at 87 MB and 33,410 at 256 MiB, none
  missing a part. Whole writes in their source are 30 and 31 of 88 beside two levels' 34 and 31, one longer completion is lost, and
  hearing takes about a tenth longer.

Three writes at 4 GiB, each whole, after its prompt, with the start of the reference:

```text
Prompt:    Janet’s ducks lay 16 eggs per day. She eats three for breakfast every morning 
Athena:    he said, was in the heart of tomato sauce and was not the complete of the corporate simple_math_problem() -> int:
               '''
               Emily has a box of cookies of the profit
             have her '''
                  cookies -> lay she was boxwood among the readers more the amount of sheets in the ducks    for lay tonight?
               '''
               ho
Reference: and bakes muffins for her friends every day with four. She sells the remainder at the farmers' market daily ...
```

```text
Prompt:    // Copyright 2015 Square Inc.
           //
           // Licensed under the Apache License, Version 
Athena:    1400

           import Mathlib

           /-!
           # The parameter reserved.
            file this root geometry and inexhaustion_exceeds` using HTTPLUGIN_JOINED.namespace Copyright (com.__hasProd_i(k) * 4.506622aa179.-3262
           Polygon");
           		// Used the Argument = class_category;
           		prime" @internal/Lai using the Spearman root class com_public_email = new Updated = 0
             rights    = FPD on
               // @internal/month (/// '.$this "Cond. Processes)
              <section>
           @endsection
               /// the license package the structural
               //      0.0
                   // System.Xml.See Copyright <summary>
           	 *
               public ReaderActivity require('.//P_SYN). A
Reference: 2.0 (the "License"); // you may not use this file except in compliance with the License. ...
```

```text
Prompt:    except TypeError:
                   raise TypeError("formatNum failed on fmt=%r, val=%r" 
Athena:    % (self):
                   """
               get copy raise      == sfications.BaseException("formatNum)
             five               = "Santenic        val=%r" %("formatNum());
                   return  #            delay = len(df));
               }
             }
            * @plots();

               length =    ";
                     break;
                   case 'referrals    PageUtility.spec.$pr['email']      r1['infoListHarneri, []>([])
               }
             ], cpv() {
               r1    ;  %   6   # BUFFERING       _children
                 }

             return 'file["foreign(&q_comp, flag="dialogénupkey_f45156748,    http_method: 'fata  float32, None, 0)
                   let        = 0x4b,0x10
               let color =   '':
Reference: % (fmt, val)) class StarMeas(object): ...
```

Every write is in each reading's `writes.txt`.

### Open

- Which rule ended the division reading on ee15d753d past 2 GiB, then one earning law (a reading kept while what it foretold
  pays for its name and its wrongs) in place of the per-line rule and the room, judged on K2 in both orders and the six hearings.
- Clauses fall to 381 of 384 and longer completions to 11 of 65 at 4 GiB.
- Units above words: a third level cut at the learned walls has them and nothing she writes improves; four in five of its live
  units are gone between 87 and 256 MiB. What such a unit should be kept for is open.
- Unseen-speaker spoken digits (`consistent()` in `src/transport/hearing.c`): `place_read()` rejects any translation that loses a
  nonzero pixel and centres toward `middle = (T/2, C/2)`. Full-frame spoken spectrograms contact `t=0` and `t=27` on 99%+ of turns
  and have frequency centroid `c ≈ 7–11`, causing `consistent()` to reject `pair` on Folds 1, 3, 5, 6 even where `pair` beats
  `figure` by +23 to +94 of 500.

## Earlier comparisons

The previous overnight instance and its files remain separate. On its 36 world writes, repetition rose from 170 to 664 repeated pairs per thousand between the first
and third readings. Turning off squaring on that same third state gave 696. Excluding empty arguments from
Steps gave 116 while preserving the 800 sums and differences. The observed loop arose when a lexical rule
received the entire pulse. The choice of exponent could not move mass off a single supported port. In addition,
all 36 original prompts and references were present in that teaching stream by 256 MiB. That overlap confounds
the comparison with these screened streams.

The earlier mixed laboratory and the receiver built for this run use different training bytes. The
December 18 baseline at `b3550e2ca` scored 490/500 on handwriting and closed 144/240 code fragments on
the old mixed rung. The December 17 comparison experiment got 2,409 asked and 2,393 taught on the six
sound-only tests. Its earlier count-table comparison was 2,031. Reliable conversation,
speech transcription and program generation remain open goals.

## Using an instance

[The program](programs/athena.c) owns a directory. A segment is committed by writing the whole state beside the previous
one and renaming it. The authoritative teaching ledger is inside the state. The exterior copy in `heard.tsv` lists file
names, SHA-256 digests, ranges and counts of moments. A checksum identifies an input and never supplies a choice.
New saves use `athena-state-7`. Keep the matching executable and `build/card` together. A state may contain
private material and produce passages from it.

This branch reads `athena-state-6` and writes version 7 on the next save. Keep a copy before continuing an older
instance. Version 6 readers reject new saves. A nonempty legacy hold lacks the start count of its pending partition.
The loader reports the gap. If that partition overflows, its retirement uses the old clipped estimate once.
Later partitions have exact start counts. Replaying the input from a known origin is necessary to recover an
uninterrupted history where the original exposure is missing. Asking a question never rewrites the checkpoint.

```bash
make all card
mkdir -p .local
build/athena new .local/example
build/athena hear .local/example lessons.txt
build/athena status .local/example
build/athena say .local/example 'The first thing I noticed ' 64
printf '%s\n' 'one prompt' 'another prompt' | build/athena say .local/example
build/athena ask .local/example panel.tsv
```

`next` commits one segment. Repeating a completed file by digest adds no observations. `say` without a prompt reads one
independent prompt per line. `ask` takes a tab-separated label, prompt and reference per row. Its reported output can
include a private adaptive pass when shown one stream of unnamed turns. Neither command writes the state. **`talk`
learns the input lines and saves on exit.** Use a copy when evaluating an existing learner. The command line has no
switch for selecting a learning law.

### Reproducing the readings

The data and trained states stay outside Git. [The curriculum builder](tools/athena_curriculum.py) describes the
private input layout, dependencies and preparation steps. The comparison uses the same held panel across the
entire series. [The course driver](tools/athena_course.py) copies the binary and kernels, verifies the ledger before
each step and dispatches separate bounded jobs. On the original Linux host the local dispatcher uses the user systemd
manager and access to the NVIDIA card. `DIR` and `OTHER` below are distinct private directories.

```bash
python3 tools/athena_curriculum.py check ROOT
python3 tools/athena_curriculum.py check ROOT --retention
python3 tools/athena_course.py ROOT DIR recurrent JUDGE --through 8
python3 tools/athena_course.py ROOT OTHER retention JUDGE --through 8
python3 tools/athena_progress.py DIR/p00 DIR/p02 DIR/p08
python3 tools/athena_progress.py repeats DIR/p00 DIR/p02 DIR/p08
python3 tools/athena_progress.py continuity ROOT/recurrent/00.bin DIR/p00 DIR/p02 DIR/p08
python3 tools/athena_progress.py coherence ROOT/recurrent/00.bin DIR/p00 DIR/p02 DIR/p08
```

The example ends at 1 GiB; the readings in the State ran `--through 32`. The driver reads parts 00, 02, 08, 16 and 32:
87 MB, 256 MiB, 1, 2 and 4 GiB.

Each [checkpoint](tools/athena_checkpoint.py) records the text questions and answers, full writes, per-symbol flows
and final intervals, the drawing sheet, [literal overlap by source](tools/athena_trace.py) and input checksums.
[Progress](tools/athena_progress.py) checks for equal panels. The last two columns count gains and losses from the first report to the last.
An exact answer in these tests starts with the reference and ends that token at the required boundary. Its continuation
may be wrong. Closure is measured separately over the reference length. Read the complete prompts and writings in `writes.txt` alongside these counts.

## Mechanisms and limits

The [concept page](docs/CONCEPTS.md) gives the laws, the [readers' derivations](research/READERS.md) their bounds, and the [network](docs/NETWORK.md) locates their implementations.

[Return times and oriented faces](research/CAUSAL_FACES.md) separates entering a path, occupying it and arriving
at its next boundary. It includes the p36 replay controls and a [laboratory reader](programs/face_read.c).
The prompt is counted once even when its units enter the reply buffer after the first vote. On the December 22
panel this made all 224 long answers identical between fresh and reused workers. The experimental spelling
policies remain outside the instance.

- **Context.** A vertex records which symbols followed its context. A shallower context counts the distinct longer
  contexts that led to each symbol. The pulse has 2^32 places. A junction is credited by what it contributed to
  the observed successor. A missed prediction with no flow still costs its owner. The classical comparison is
  interpolated Kneser–Ney. Older isolated 256 MB web compression results in bits per byte were 1.750 here,
  1.783 for PPMd order 32, 2.024 for xz and 2.041 for zstd. Those runs answer a different question from the
  mixed-stream panel.
- **Spelling and time.** A second level hears units at cuts learned from the stream. Its loans, the class held
  from a prompt, returns by address, and the counts spent while writing all have different lifetimes. The class
  continues spending its supply during a reply. A self-generated cue has limited authority to initiate a sensory
  turn. A new external observation can renew the budget. [Recurrence](src/holarchy/recurrence.c) compares
  equality patterns independently of the names involved and checks for contrary evidence in longer contexts.
- **Selection.** A carried remainder selects an interval and retains the quotient. The writer reserves one place
  per positive port, apportions the balance by durations (for each pair of exits, the greater of their flows), multiplies the
  text exits' odds by what the current classes say, and preserves the conditional proportions inside the sensory band. The
  support check is exact. The hearing price and a reference forced through
  this writing history are separate measurements. Neither is a measure of factual correctness.
- **Turns.** Rings discover periods. Figures score the grid in its received and centred frames. The comparison reader
  learns on complete turns. It shares by the measured evidence on disagreements, the observed populations and
  whether a figure has ever been followed by a name. Where appropriate an alternative name must survive shifts of
  the origin without clipping. The supplied encodings include the eight grades, audio chart, separators between
  recordings, and names before and after the digit turns. An adjacent transcript is an exposure. This test measures
  spoken digits, with no claim of speech transcription.
- **Equations.** A reading is a set of equations over the ring of 2^61 − 1 places. When a scale is discovered late,
  dependent readings can revisit retained evidence. At a speaking place a frame already supplied on both sides
  of the reveal can be recognised from recurring pairs of spellings. A query keeps the established readings.
  A support calculation rules out impossible completions before enumerating spellings. The proofs of
  [reachable columns](lean/HolonicsResearch/HNN/ExitSupport.lean) and
  [removing an independent observation](lean/HolonicsResearch/HNN/Removal.lean) apply to the indicated algebra.
  They do not verify the entire C implementation.
- **Space.** The bottom level compacts from roughly 25.2 million vertices toward three quarters of that number.
  The active depth is at most 231. A surviving class protects its spelling even if the most recent sequence no
  longer contains it. Above the bottom a compaction lets go first what holds a unit the level below spells by
  nothing. Figures level by themselves through naming and `witnessed_exits` without a fixed cap on the card. The equation budget counts every try's record; past it the
  steps let go unprotected groups, then, inside a group an established reading protects, the tries it does not
  keep, the least foretelling first (a group whose code still waits to give its products their passages is
  spared whole). A carried remainder keeps the places of what was heard, squared. Her levels are written and read
  a part at a time. Identical rows with independent owners share physical storage on reload. Evaluation limits
  workers from the resident footprint. The measured limits in the State apply to the observed run lengths; the
  bottom level's edges on the card are what still grows (about 50 MB a part at 4 GiB).

## Historical controls and retired mechanisms

The December 17 work on ordered contacts, comparison graphs, exposure and returns entered the laboratory at
`126a96465`. In the original six mixed trials the joint proposal improved speech from 2,170 to 2,352 of 3,000
and fronted clauses from 24 to 768 of 768. Fresh code names fell from 60 to 37 of 72. Those were laboratory
settings. The current instance uses a different composition and separately reports gains and losses.

The laboratory explored fusing contexts with a common future, roles from the preceding word, whole-line figures,
class loans at the escape and sharing work at line ends. The older judgments and their controls are preserved in
`git show b3550e2ca:README.md`. Unit-level Steps were prototyped at `6586ebb8e` and removed in `c91e74b15`.
The Rust machines are at `8d019d50`, the ring step at `afa50c33` and the kinds at `d44798f71`.
[The research index](research/README.md) records the December 6 cut. The Lean results cover individual
mechanisms. They do not certify a whole trained instance or resolve an open problem.

## Where everything is

| Path | What it is |
|---|---|
| [`src/`](src/) | the library, one module per directory ([the network](docs/NETWORK.md)) |
| [`programs/`](programs/) | experiments and readings run on the library. [`reference/`](reference/) derives the expected outputs |
| [`lean/`](lean/README.md) | the Lean package `holonics` |
| [`docs/`](docs/) | three guides ([CONCEPTS](docs/CONCEPTS.md), [NETWORK](docs/NETWORK.md), [ELEMENTARY_OBJECTS](docs/ELEMENTARY_OBJECTS.md)) and the [atlas](docs/atlas/README.md) |
| [`research/`](research/README.md) | the [readers' derivations](research/READERS.md), and what the records established, by era. The rest is at `fd10fe83` |
| `tools/` | the gate, checks, run dispatch, world and panel builders |

The page this one replaced on December 6 is at [`fd10fe83`](https://github.com/brandonrdug/holonics/blob/fd10fe83/README.md).

## Building and checking

You need clang (C23, with its NVPTX target) and `make`. The card needs an NVIDIA driver. The formal library uses Lean
`v4.33.0` through `elan`, with Mathlib, CSLib and PhysLib fetched by Lake.

```bash
make check                                     # the library and its programs checked three ways
bash tools/gate.sh                             # library, bounds, controls, links, censuses and sizes
flock .local/gpu.lock make check-card          # hardware checks, after creating .local/
bash tools/lean_check.sh                       # the Lean foundation, Holonics
bash tools/lean_check.sh HolonicsResearch      # the research library
```

## License

Holonics is dual-licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE), at your option. Third-party material keeps its own
notices.
