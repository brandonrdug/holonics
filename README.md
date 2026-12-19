# Holonics

Holonics is Brandon's research programme, a mathematical, physical and computational framework for how situated things exist, interact,
change and become observable. It starts with a difference that a receiver can read. The aim is to explain
these dynamics from number theory and physics through to living tissue, and to build a machine that is useful on ordinary hardware.
The **HNN** is that machine and **Athena** is its learner.

AI agents write most of the code, proofs and records under Brandon’s direction. The work is public so that anyone
can see the ideas, the results and the failures. Nothing here is for sale.

## State (December 18–19, 2026)

**Athena is a persistent learner.** The current executable keeps its learned state across sittings and recovers from
an interrupted segment. Its strongest demonstrated abilities here are numerical patterns inside the taught conventions
and recognition of written and spoken digits. **Free replies still lose the subject.** Improved prediction of a reference
continuation can coexist with incoherent writing.

This reading uses one frozen engine, commit `91d7c22c4`, and the same 1,902 prompts at each mixed checkpoint.
The first GiB on the practice arm was accumulated during integration and re-evaluated with this executable.
The subsequent teaching and the retention test after the common first lesson used the frozen executable.
The measurements below are specific to the private curricula. Both arms last committed at 2 GiB.

| Test | Result |
|---|---|
| K1 persistence | **Pass.** Two files in one process and a reload between them yielded identical 6,430,716,999-byte states, all 1,814 historical answers and all 539 gauge lines. |
| K2 order of sittings | Earlier integration control only. Schools first and last both gave 800/800 sums and differences and 8/8 products. Binding gave 7 and 4 of 8 and closure 52 and 158 of 240. The order effect remains. |
| K3 bounded retention | **Fails on the cores.** The rows held at 2 GiB (sums and differences 800/800, handwriting 482/500 heard once), but her state is 6.97, 8.74, 12.12 and 14.97 GB at 87 MB, 256 MiB, 1 GiB and 2 GiB (retention 6.97, 8.93, 12.58, 15.12). At one phase of the bottom medium her four large organs grew 2.7 GB for a GiB heard, then 1.7. Part 17, the first past 2^31 octets, raised the cores' memory three times by about 2 GB in both arms, and both met the 20 GiB allowance there. |
| K4 interruption | **Pass.** SIGTERM discarded the active segment, left the last state intact and replay ended identically to uninterrupted teaching. |
| K5 no harm from use | **Pass by count, because the second reader has the whole say.** Asked and taught in turn both gave 2,412/3,000 on sound alone, fold by fold. In every fold all 500 turns are granted to the comparisons; the figures beneath them fall from 1,941 right when asked to 1,534 when taught in turn. Where the figures speak (a mixed stream, written digits) K5 is unread. |
| K6 scaling | **Fail.** Several exact categories declined. The host limit stopped the practice arm after 2 GiB of committed data. The planned 4 GiB point is absent. |

In speaker order the K5 counts on the two passes were 318, 424, 430, 381, 428 and 431 of 500. A fresh instance
heard five speakers before the sixth was tested. During the second pass it received the held turns in sequence
without their names. The equality is in the counts. These tests do not assert that each individual decision agreed.

On the mixed panel a verbal sum is a separate task. The school contained 89 distinct word sums repeated eight
times, withholding the six questions in both orders. The six historical mixed controls and three overnight
checkpoints also gave 0/6. The numerical reader deals in symbols at the byte level. It does not receive a
whole operation word as one symbol in the same equations. In a previous experiment a separate unit-level
reader gave 2/6 with a contiguous lesson. At 2 GiB the practice arm answered “six plus two” correctly but
gave “eleven” to three different additions. Generalisation in words is unresolved.

### What the review of December 18 adds

The review rebuilt this branch byte for byte (gate 22 of 22, the card, five Lean modules) and recomputed every count above from
the raw answers. These are what the tables leave out.

**What raised her memory in part 17** (a hearing of it from the practice arm's 2 GiB state by a scratch build that charges every
allocation to the line that asked for it). Not the doubling at 2^31 octets: part 17 of both streams holds JavaScript object
literals, 2,027 lines with one `:` and 2,117 with one `,` in unbroken runs at a place (part 16: none and 49). The steps' pairs of a
line's end and `:` and of a line's end and `,` took some 3,000 new passages each, and every one of their 4,400 and 2,700 tries
learned a row of up to 200 terms from each. A kept try in each pair spared both from the steps' budget. The log's three rises are
the moments her peak rose by an eighth:

| Rise (moment) | Charged before and after, MB | What grew, MB |
| --- | --- | --- |
| 891 | 12,792 to 14,489 | the lendings' run trees 393 to 1,429, the steps' places 0.7 GB, a compaction's room beside it 0.5 GB |
| 3,193 | 14,489 to 16,591 | the steps' new equation terms 80 to 1,586; the tries' room 292 to 472 as they passed 832,040 |
| 6,199 | 16,591 to 19,255 | the steps' new equation terms 1,586 to 3,593; the medium's places 815 to 1,057; the lendings 1,429 to 1,866 |

The steps' terms went from 238.5 to 458.4 million by moment 6,156. The lendings' run trees (three a place at 16,384 places) and
the steps' places are what a hearing holds over her state, and are let go when it ends.

**Bounded on the cores (December 19).** Four mends: the steps' budget counts every try's record and reaches inside a pair
a kept try spares, letting go the tries not kept, the least foretelling first (a pair whose kept code waits to give its
products their passages is spared whole); above the bottom a compaction lets go first what holds a unit the level below
spells by nothing (2,189,253 of level 1's 3,314,702 ports at 2 GiB); the carried remainders keep the places of what the
medium has heard, squared (level 0's had grown 193 to 391 MB from 1 to 2 GiB, level 1's 171 to 346); her levels are
written and read a part at a time, each part's pages let go (a save had charged the run 6,469 MiB of the state's pages
beside her own 13,752). Parts 17 to 20 of the practice arm from the 2 GiB state, under the unchanged 20 GiB:

| After part | Bottom vertices | Levels | Steps | Figures | Binder | Her state, MB | The run's charge at most, MiB |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 16 (Astra's) | 20,458,338 | 7,225 | 4,675 | 888 | 1,408 | 14,280 | 15,627 |
| 17 | 24,207,880 | 6,358 | 2,126 | 889 | 1,436 | 10,892 | 20,397 at its save |
| 18 | 21,630,068 | 6,186 | 1,771 | 1,067 | 1,407 | 10,515 | 16,151 |
| 19 | 25,028,981 | 6,435 | 2,032 | 1,067 | 1,476 | 11,097 | 17,589 at its save |
| 20 | 22,727,639 | 6,279 | 2,080 | 1,067 | 1,401 | 10,915 | 16,209 |

The retention arm, every part on all four mends:

| After part | Bottom vertices | Levels | Steps | Figures | Binder | Her state, MB | The run's charge at most, MiB |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 16 (Astra's) | 23,499,943 | 7,317 | 4,691 | 889 | 1,438 | 14,416 | 18,881 |
| 17 | 21,021,847 | 6,848 | 2,183 | 889 | 1,450 | 11,449 | 15,966 |
| 18 | 18,920,166 | 6,722 | 1,805 | 889 | 1,432 | 10,928 | 14,399 |
| 19 | 23,237,999 | 6,592 | 2,020 | 890 | 1,430 | 11,015 | 14,782 |
| 20 | 20,989,645 | 6,952 | 2,084 | 890 | 1,449 | 11,459 | 14,879 |

After parts 17 and 20 the retention arm stands at one phase of the bottom medium (21.02 and 20.99 million vertices): her state
11,449 and 11,459 MB. After part 20 it answers 832 of 832 numerical rows and 383 of 384 clauses, spoken digits 389 (387 at
2 GiB) and drawings 117 of 160 (124). Its written digits read **480, one under the line of 481** (482 at 2 GiB). No written
digit is heard after the first lesson, and from 256 MiB to 2 GiB the figures' own votes on them stood at 473 right and the
second reader's at 477; after part 20 the figures' fell to 471 and the second reader's stood at 477. Which two turns moved, and
whether the mends moved them (level 1 lends to the bottom, whose flows the figures' clock reads), is not separated: without
the mends part 17 cannot be heard within the allowance. Rows that fell from Astra's 2 GiB: open 1 to 0, close 4 to 2, quote 2
to 1, fresh code names 3 to 2, second code names 8 to 7, fronted 128 to 127; rose: longer completions 20 to 29, name 1 to 2,
xname 1 to 2, xbind3 10 to 11. In 37 of its 224 writes one piece of 24 octets recurs, an indentation before `I`; 28 share a
line `Reference`. The card never had less than 2,541 MB free. Her state loaded and written whole again charged the run at
most 16,638 MiB (14,165 hers, 2,313 of the state's pages).

In the practice arm the levels differ by what their vertices account for, some 90 octets a vertex (18 to 20: 1.10 million vertices, 93 MB; 17
to 19: 0.82 million, 77 MB). The steps saw between three quarters of their room and the room. The figures took 178 MB in
part 18 and held it. After part 20 she answers 832 of 832 numerical rows and 384 of 384 clauses; written digits 472 (476 at
2 GiB), spoken 389 (387), drawings 121 of 160 (130). Rows that fell from Astra's 2 GiB: open 1 to 0, word 1 to 0, close 3
to 2, quote 1 to 0, second code names 9 to 7; rows that rose: longer completions 14 to 27, fresh code names 3 to 6, xbind3
9 to 11, xbind2 9 to 10, tag 1 to 2, block 1 to 2, fronted 127 to 128. In 49 of its 224 writes one piece of 24 octets
recurs (an indentation before `I`), in 25 a line `Reference`; at 87 MB 30 had shared `simple_math_problem() -> int`.

**The instance on the six December hearings** (the athena program itself on each fold's mixed world, each speaker held back
in turn, the digits asked, beside main `b3550e2ca`'s own receipts on the same folds): 900 exact rows won, 191 lost.

| Over six hearings | Main | The instance |
| --- | --- | --- |
| Name after a fronting clause, of 768 | 24 | 768 |
| Longer completions, of 390 | 175 | 85 |
| The same, by the name alone | 212 | 159 |
| Fresh code names, of 72 | 60 | 48 |
| name and xname, of 24 each | 24, 24 | 18, 18 |
| xname2, of 72; xbind3, of 96 | 48; 42 | 64; 69 |
| Open code rows closed, of 1,438 | 767 (2 broken) | 933 (1 broken) |
| Written digits, of 3,000 | 2,902 | 2,906 |
| Spoken digits, of 3,000 | 2,170 | 2,193 |
| Drawings judged, of 960 | 786 | 785 |

**Three of the nine policies, each off on the same six hearings** (the instance against it, exact rows): `anchor` wins 789 and
loses 24 (the intervening clauses 768 against none; longer completions 85 against 90) and stays. `earned` wins 12 and loses 85
(longer completions 85 against 102, fresh code names 48 against 60, name and xname 18 against 24, xname2 64 against 72, xbind3 69
against 79) and **leaves the instance**: the format word is `athena-state-5`. `witnessed` wins 84 and loses 11 (xname2 64 against
33, tag 24 against 13, fresh code names 48 against 43; longer completions 85 against 79, though by the name alone 159 against 182)
and stays. Prices of the held references forced through her writer over the six hearings, millibits an octet under the flow
and under the choice: the instance 1,959 and 2,385; without `earned` 2,051 and 2,540; without `witnessed` 1,963 and 2,447.

**The walls with the instance's wiring** (a flow from ahead met by her mouth: the closer of the innermost open mark, the unit
drawn before it) on the same six hearings: open code rows closed 933 to 1,116 of 1,437, 30 more a fold, but broken 1 to 5;
135 exact rows lost and 5 won (xname2 64 to 24, open 32 to 1, fresh code names 48 to 30, tag 24 to 12, block 16 to 5, name and
xname 18 to 12); the forced references 1,959 to 2,307 millibits under the flow and 2,385 to 2,716 under the choice. It is not
hers, and stays the laboratory's.

**K5 where the figures speak.** On the first lesson's state the 500 written digits asked one by one get 483 names right,
and shown in turn without their names 480: the figures' own votes 473 then 472, the second reader granted 53 turns asked and 465
taught. Fold 4's mixed world heard by the instance, its held speaker shown alone: 356 asked, 338 taught in turn; the figures'
own votes 355 then 331, the second reader's 380 both ways and granted 37 turns asked, 489 taught; the 16 figures the taught
turns founded (328 to 344) took the line's end as their name. Use still harms the figures; it is hers, and waits on one rule of
earning.

**The same bytes as main.** K1's run is the December rung, the 87,114,958 octets main's first checkpoint heard, so its 1,814 rows
lie beside main's (`b3550e2ca`, digits not asked). Sums and differences 800, products 8, quotients 8 and binding 7 are equal.

| Rows of the December rung | Main | This engine |
| --- | --- | --- |
| Name after a fronting clause, of 128 | 6 | 128 |
| xbind3, of 16 | 7 | 10 |
| xname2, of 12 | 8 | 10 |
| xfresh, of 16 | 9 | 11 |
| Open code rows closed, of 240 | 144 | 145 |
| Longer completions (far), of 65 | 29 | 14 |
| Fresh code names (xfname), of 12 | 10 | 8 |
| name and xname, of 4 each | 4, 4 | 3, 3 |

Of the 18 longer completions lost, 10 give the right name after another verb and 8 lose it. The nine policies of the registers
went in together and none has been read alone on six hearings.

**The sums.** At 512 MiB and 1 GiB the reader of that hour gave 697 of the 832 numerical rows. The rule that restored them, a frame
accepted where two digit strings were heard with it and without it, was written against those rows and acts when she is asked.
On 52 questions in no panel and at no line's start in either stream, she answers sums, differences and products in the school's
line 22 of 22 at 87 MB and at 2 GiB, and 4 of 5 past the school's range. A prefix (`total = 12 + 3 = `), no spaces, three terms
or a division fail at both sizes.

**The senses had nothing new to learn from.** The practice arm hears the same 59,996 written and 2,500 spoken digits again (4.2
and 17 passes by 2 GiB): written 483 to 476 with the repeats, 483 to 482 heard once. The written and spoken panels were consulted
in choosing rules. The sealed sets, 9,493 written digits and 161 prompts, have not been read.

**The clauses are a school read by position.** The 384 rows are the taught template (`Emma gave the book to Liam. Liam thanked
Emma.`, 10.5 MB of it by 2 GiB) with names never heard. When the roles move and the positions do not (the giver as subject, the
passive, a greeting), she returns the unit at the taught answer's position: 0 of 3 at 2 GiB.

**Division.** The stream holds no division line, so quotients read 0 of 8. The rung held eight, and both engines read 8 of 8 there.

**Supplied.** The recurrence index (a unit written as its distance to the next equal unit), the second reader's test over shifted
frames and the numerals' witnessed frame are written by hand. They stay supplied until she founds them.

**Twins on the same symbols.** PPMd of order 12 (7-Zip, 4 GB of model) prices the 110,683 held reference octets after the same
stream; it learns from the earlier rows as it prices the later ones, which she does not. The nearest heard written digit (the eight
grades, squared distance) names 476 of the same 500.

| Millibits an octet, practice arm | 87 MB | 256 MiB | 1 GiB | 2 GiB |
| --- | --- | --- | --- | --- |
| Her price | 2,307 | 2,149 | 2,099 | 2,084 |
| PPMd order 12 | 2,236 | 2,111 | 2,133 | 2,079 |

### Practice with the schools and senses distributed through the stream

The three earlier checkpoints were re-read from their states after freezing the executable. Only then did teaching
continue from 1 GiB. The last completed state is **2 GiB** (17 parts, 2,147,483,648 bytes). The host monitor stopped
part 17 at **20,763 MiB**, 283 MiB above the 20 GiB allowance. No portion of that part is counted. The last whole
state is 14,973,567,207 bytes. Reopening it and measuring the full panel succeeded under the original limit.

The initial hearing was followed by disjoint selections from indexed conversation, agent, harness, theory, book,
code, science, logic and Wikidata collections, and by TinyGSM and LibriSpeech examples. The supplied handwriting
and spoken digits, numerical schools and relation examples recur. The initial hearing itself already includes every
source family. By 2 GiB the reader had received 27.36 MB of dialogue, 70.06 MB of agent material, 12.33 MB of
harness records, 297.83 MB of theory, 280.31 MB each of code and science, 210.24 MB of mathematical material
and 149.01 MB of audio charts with text. The totals count the emitted bytes, including framing and repeats.

| Measure | Denominator | 87 MB | 256 MiB | 1 GiB | 2 GiB |
| --- | --- | --- | --- | --- | --- |
| Sums and differences | 800 | 800 | 800 | 800 | 800 |
| Products | 8 | 8 | 8 | 8 | 8 |
| All numerical rows | 832 | 832 | 832 | 832 | 832 |
| Word sums | 6 | 0 | 0 | 0 | 1 |
| Binding | 8 | 7 | 7 | 7 | 7 |
| Clauses | 384 | 384 | 384 | 383 | 383 |
| Longer completions | 65 | 17 | 15 | 28 | 14 |
| Fresh code names (xfname) | 12 | 5 | 4 | 2 | 3 |
| Second code names (xname2) | 12 | 11 | 7 | 8 | 9 |
| Code closed | 240 | 68 | 102 | 63 | 105 |
| Code broken | 240 | 1 | 1 | 0 | 2 |
| Handwriting | 500 | 483 | 482 | 475 | 476 |
| Spoken digits | 500 | 382 | 393 | 389 | 387 |
| Drawings recognised | 160 | 122 | 134 | 126 | 130 |
| Empty drawings | 160 | 0 | 0 | 0 | 0 |

The 832 numerical rows are the 800 sums and differences, another 24 sums including carries and eight products.
The 384 clauses comprise direct, fronted and intervening constructions. The independent judge evaluates only
the 160 requested drawings in its own digit alphabet. Correct openings can be followed by irrelevant continuations.

| Measure | Denominator | 87 MB | 256 MiB | 1 GiB | 2 GiB |
| --- | --- | --- | --- | --- | --- |
| World cost | 21698 | 2297 | 2165 | 2119 | 2099 |
| Unsupported world letters | 21698 | 0 | 0 | 0 | 1 |
| Fresh cost | 57817 | 2277 | 2159 | 2110 | 2098 |
| Unsupported fresh letters | 57817 | 1 | 1 | 1 | 1 |
| Writing flow cost | 110683 | 2396 | 2180 | 2131 | 2115 |
| Writing interval cost | 110683 | 3068 | 2774 | 2703 | 2712 |
| Positive offers lost | 110683 | 0 | 0 | 0 | 0 |
| No flow in writing | 110683 | 10 | 6 | 4 | 5 |
| No interval | 110683 | 10 | 6 | 4 | 5 |
| World repeated pairs | 1000 | 44 | 90 | 70 | 63 |
| World distinct tokens | 1000 | 694 | 623 | 616 | 640 |
| Fresh repeated pairs | 1000 | 56 | 94 | 77 | 68 |
| Fresh distinct tokens | 1000 | 689 | 621 | 619 | 642 |
| Code repeated pairs | 1000 | 33 | 86 | 65 | 151 |
| Code distinct tokens | 1000 | 745 | 638 | 709 | 624 |
| Dialogue repeated pairs | 1000 | 43 | 31 | 63 | 227 |
| Text bytes in matches | 179747 | 36668 | 27616 | 26972 | 28248 |
| Longest match in bytes | - | 190 | 222 | 186 | 294 |
| Raster bytes | 179747 | 0 | 0 | 0 | 0 |
| Raster bytes in world:16 | 909 | 0 | 0 | 0 | 0 |
| Repeated-line warnings | 224 | 1 | 0 | 0 | 2 |
| Old configuration loop | 224 | 0 | 0 | 0 | 0 |

World and fresh refer to the 36 original and 96 further continuation prompts. Costs are millibits per byte.
Repetition counts repeated token pairs and distinctness counts different tokens, per thousand tokens on
reference-length slices. The overlap and raster counts use complete writes. A repeated-line warning requires
at least four occurrences of one line longer than eight bytes.

The raw writing flow is measured after the true prefix with spent counts. The final interval is measured after choosing the writer's weights. Each stage priced the same
110,683 reference bytes. Every positive target flow kept a positive interval. Five target bytes had no incoming
support at 2 GiB. The 224 full writes at each checkpoint total 179,747 emitted bytes. None contained an
octet from the raster band, including the 909-byte `world:16` write, which had contained 384 such octets in
the former 1 GiB readout.

The screen excludes complete unseen prompt–answer pairs, long prompts, the held digit rasters and aligned
32-byte reference blocks from the actual teaching streams. The deliberately seen arithmetic is a control.
A second test removes **whole passages** touched by any detected 32-byte text match at any of these four stages.
On the 125 remaining passages (65,288 bytes), cost fell from 2,357 through 2,234 and 2,195 to 2,178.
Of those 125, 122 became cheaper. This comparison measures prediction given a true prefix. It cannot rule
out shared source material or paraphrase.

**Reading the writes.** The original configuration-file loop disappeared. At 1 GiB the continuation of a prompt
about a dose passed through counting marbles, 153 consecutive spaces, code and markup. At 2 GiB it began
by pricing screws. A JavaScript continuation shifted to HTML and unrelated prose. The 2 GiB code and dialogue
repetition rates rose while the world rate fell. The numerical examples are real generalisation tests within
their school. Free writing has yet to show sustained control by a request.

<details>
<summary>All exact counts, including the categories which fell</summary>

| Measure | Out of | 87 MB | 256 MiB | 1 GiB | 2 GiB |
| --- | --- | --- | --- | --- | --- |
| open | 240 | 2 | 0 | 1 | 1 |
| seen+ | 200 | 200 | 200 | 200 | 200 |
| unseen+ | 200 | 200 | 200 | 200 | 200 |
| seen- | 200 | 200 | 200 | 200 | 200 |
| unseen- | 200 | 200 | 200 | 200 | 200 |
| sum1 | 8 | 8 | 8 | 8 | 8 |
| sum2 | 8 | 8 | 8 | 8 | 8 |
| carry | 8 | 8 | 8 | 8 | 8 |
| product | 8 | 8 | 8 | 8 | 8 |
| count | 12 | 10 | 10 | 10 | 10 |
| word | 6 | 0 | 0 | 0 | 1 |
| close | 8 | 4 | 3 | 3 | 3 |
| quote | 4 | 0 | 2 | 0 | 1 |
| tag | 6 | 0 | 1 | 0 | 1 |
| block | 4 | 0 | 2 | 2 | 1 |
| again | 4 | 4 | 4 | 4 | 4 |
| bind | 8 | 7 | 7 | 7 | 7 |
| name | 4 | 2 | 1 | 3 | 1 |
| prose | 4 | 0 | 0 | 0 | 0 |
| quotient | 8 | 0 | 0 | 0 | 0 |
| xagain | 4 | 4 | 4 | 4 | 4 |
| xbind | 8 | 7 | 7 | 7 | 7 |
| xfresh | 16 | 12 | 9 | 9 | 9 |
| xname | 4 | 2 | 1 | 3 | 1 |
| xfname | 12 | 5 | 4 | 2 | 3 |
| xbind2 | 17 | 10 | 9 | 9 | 9 |
| xname2 | 12 | 11 | 7 | 8 | 9 |
| xagain2 | 4 | 4 | 4 | 4 | 4 |
| xbind3 | 16 | 13 | 11 | 10 | 9 |
| world | 36 | 0 | 0 | 0 | 0 |
| fresh | 96 | 0 | 0 | 0 | 0 |
| direct | 128 | 128 | 128 | 128 | 128 |
| fronted | 128 | 128 | 128 | 127 | 127 |
| intervening | 128 | 128 | 128 | 128 | 128 |
| far | 65 | 17 | 15 | 28 | 14 |
| dialogue | 8 | 0 | 0 | 0 | 0 |
| theory | 8 | 0 | 0 | 0 | 0 |
| logic | 8 | 0 | 0 | 0 | 0 |
| code | 8 | 0 | 0 | 0 | 0 |
| science | 8 | 0 | 0 | 0 | 0 |
| wiki | 8 | 0 | 0 | 0 | 0 |
| harness | 8 | 0 | 0 | 0 | 0 |
| acts | 8 | 0 | 0 | 0 | 0 |
| books | 8 | 0 | 0 | 0 | 0 |
| transcript | 8 | 0 | 0 | 0 | 0 |
| math | 8 | 0 | 0 | 0 | 0 |

The following list gives every decline relative to the previous checkpoint. A count can stay even while different
questions change places.

87 MB to 256 MiB — open 2→0, close 4→3, name 2→1, xfresh 12→9, xname 2→1, xfname 5→4, xbind2 10→9, xname2 11→7, xbind3 13→11, far 17→15

256 MiB to 1 GiB — quote 2→0, tag 1→0, xfname 4→2, xbind3 11→10, fronted 128→127

1 GiB to 2 GiB — block 2→1, name 3→1, xname 3→1, xbind3 10→9, far 28→14

</details>

The 2 GiB state contains 5,236,772 equation rows with 238,365,643 terms. At 1 GiB there were 3,133,052 rows and
137,351,055 terms. Their serialized section grew from 2,912 to 4,675 MiB. The large groups a single successful
reading can protect deserve particular scrutiny. These measurements identify growth and do not isolate the
allocation responsible for the stop. The eight completed training jobs after 1 GiB averaged 61.8% sampled GPU
utilisation and 3.7 cores. Across all 17 completed jobs those averages were 45.7% and 3.9. The respective maxima
for host and learner device memory in completed training were 20,168 and 11,142 MiB.

### Retention after the common first lesson

The second arm started from the same 87,114,958-byte state. The two readers at this point returned the same
answers, drawings, choices and complete writes. The cumulative school and handwriting allocations then stayed
at 248,304 and 47,216,852 bytes. General mathematical, relational and language examples and the audio streams
continued. Freed space went to the other sources. The comparison tests retention under these curricula and
cannot by itself measure a causal effect of handwriting repetition.

| Measure | Denominator | 87 MB | 256 MiB | 1 GiB | 2 GiB |
| --- | --- | --- | --- | --- | --- |
| Sums and differences | 800 | 800 | 800 | 800 | 800 |
| Products | 8 | 8 | 8 | 8 | 8 |
| All numerical rows | 832 | 832 | 832 | 832 | 832 |
| Word sums | 6 | 0 | 0 | 0 | 0 |
| Binding | 8 | 7 | 7 | 7 | 7 |
| Clauses | 384 | 384 | 384 | 383 | 384 |
| Longer completions | 65 | 17 | 16 | 16 | 20 |
| Fresh code names (xfname) | 12 | 5 | 4 | 0 | 3 |
| Second code names (xname2) | 12 | 11 | 8 | 7 | 8 |
| Code closed | 240 | 68 | 111 | 76 | 117 |
| Code broken | 240 | 1 | 0 | 0 | 0 |
| Handwriting | 500 | 483 | 482 | 483 | 482 |
| Spoken digits | 500 | 382 | 393 | 389 | 387 |
| Drawings recognised | 160 | 122 | 130 | 123 | 124 |
| Empty drawings | 160 | 0 | 0 | 0 | 0 |

| Measure | Denominator | 87 MB | 256 MiB | 1 GiB | 2 GiB |
| --- | --- | --- | --- | --- | --- |
| World cost | 21698 | 2297 | 2158 | 2081 | 2063 |
| Unsupported world letters | 21698 | 0 | 0 | 1 | 2 |
| Fresh cost | 57817 | 2277 | 2151 | 2086 | 2071 |
| Unsupported fresh letters | 57817 | 1 | 4 | 1 | 1 |
| Writing flow cost | 110683 | 2396 | 2169 | 2089 | 2075 |
| Writing interval cost | 110683 | 3068 | 2758 | 2703 | 2650 |
| Positive offers lost | 110683 | 0 | 0 | 0 | 0 |
| No flow in writing | 110683 | 10 | 8 | 6 | 7 |
| No interval | 110683 | 10 | 8 | 6 | 7 |
| World repeated pairs | 1000 | 44 | 68 | 79 | 63 |
| World distinct tokens | 1000 | 694 | 628 | 619 | 635 |
| Fresh repeated pairs | 1000 | 56 | 58 | 72 | 79 |
| Fresh distinct tokens | 1000 | 689 | 638 | 630 | 624 |
| Code repeated pairs | 1000 | 33 | 58 | 58 | 556 |
| Code distinct tokens | 1000 | 745 | 700 | 683 | 307 |
| Dialogue repeated pairs | 1000 | 43 | 105 | 55 | 50 |
| Text bytes in matches | 179747 | 36668 | 28915 | 27590 | 28071 |
| Longest match in bytes | - | 190 | 200 | 206 | 476 |
| Raster bytes | 179747 | 0 | 0 | 0 | 0 |
| Raster bytes in world:16 | 909 | 0 | 0 | 0 | 0 |
| Repeated-line warnings | 224 | 1 | 1 | 0 | 1 |
| Old configuration loop | 224 | 0 | 0 | 0 | 0 |

At 2 GiB the 800 ordinary sums and differences and 482 of 500 written digits met the score thresholds
of 800 and 481. The 32 other numerical rows also held. The same 125 passages without a detected text
match across either arm cost 2,357, 2,231, 2,162 and 2,146 millibits per byte. Of these, 124 became cheaper.
The gap between predicting and writing remains large. Closure was 117/240, yet repeated pairs in the eight
code writes reached 556 per thousand. One output repeated unrelated multilingual catalogue text. Another
contained 299 consecutive spaces and a run of 60 tildes. A 476-byte match in a code write also warrants
caution when interpreting a plausible fragment. There were no raster bytes in the text.

The last committed state was also **2 GiB**. On the next segment the host charge crossed the 20 GiB limit
during the write. The monitor reports a whole number of MiB by rounding down, so it displayed 20,480 MiB.
The interrupted output remained in the temporary file. Every byte of the previous 15,116,069,831-byte state
agreed with the independently preserved checkpoint. The completed hearings peaked at 19,707 MiB on the
host and 11,740 MiB on the card. Neither arm reached the required 4 GiB plateau.

<details>
<summary>Exact counts for the retention arm</summary>

| Measure | Out of | 87 MB | 256 MiB | 1 GiB | 2 GiB |
| --- | --- | --- | --- | --- | --- |
| open | 240 | 2 | 0 | 1 | 1 |
| seen+ | 200 | 200 | 200 | 200 | 200 |
| unseen+ | 200 | 200 | 200 | 200 | 200 |
| seen- | 200 | 200 | 200 | 200 | 200 |
| unseen- | 200 | 200 | 200 | 200 | 200 |
| sum1 | 8 | 8 | 8 | 8 | 8 |
| sum2 | 8 | 8 | 8 | 8 | 8 |
| carry | 8 | 8 | 8 | 8 | 8 |
| product | 8 | 8 | 8 | 8 | 8 |
| count | 12 | 10 | 10 | 10 | 10 |
| word | 6 | 0 | 0 | 0 | 0 |
| close | 8 | 4 | 3 | 3 | 4 |
| quote | 4 | 0 | 1 | 1 | 2 |
| tag | 6 | 0 | 1 | 2 | 1 |
| block | 4 | 0 | 2 | 2 | 2 |
| again | 4 | 4 | 4 | 4 | 4 |
| bind | 8 | 7 | 7 | 7 | 7 |
| name | 4 | 2 | 1 | 3 | 1 |
| prose | 4 | 0 | 0 | 0 | 0 |
| quotient | 8 | 0 | 2 | 0 | 0 |
| xagain | 4 | 4 | 4 | 4 | 4 |
| xbind | 8 | 7 | 7 | 7 | 7 |
| xfresh | 16 | 12 | 9 | 11 | 10 |
| xname | 4 | 2 | 1 | 3 | 1 |
| xfname | 12 | 5 | 4 | 0 | 3 |
| xbind2 | 17 | 10 | 9 | 9 | 9 |
| xname2 | 12 | 11 | 8 | 7 | 8 |
| xagain2 | 4 | 4 | 4 | 4 | 4 |
| xbind3 | 16 | 13 | 11 | 10 | 10 |
| world | 36 | 0 | 0 | 0 | 0 |
| fresh | 96 | 0 | 0 | 0 | 0 |
| direct | 128 | 128 | 128 | 128 | 128 |
| fronted | 128 | 128 | 128 | 127 | 128 |
| intervening | 128 | 128 | 128 | 128 | 128 |
| far | 65 | 17 | 16 | 16 | 20 |
| dialogue | 8 | 0 | 0 | 0 | 0 |
| theory | 8 | 0 | 0 | 0 | 0 |
| logic | 8 | 0 | 0 | 0 | 0 |
| code | 8 | 0 | 0 | 0 | 0 |
| science | 8 | 0 | 0 | 0 | 0 |
| wiki | 8 | 0 | 0 | 0 | 0 |
| harness | 8 | 0 | 0 | 0 | 0 |
| acts | 8 | 0 | 0 | 0 | 0 |
| books | 8 | 0 | 0 | 0 | 0 |
| transcript | 8 | 0 | 0 | 0 | 0 |
| math | 8 | 0 | 0 | 0 | 0 |

87 MB to 256 MiB — open 2→0, close 4→3, name 2→1, xfresh 12→9, xname 2→1, xfname 5→4, xbind2 10→9, xname2 11→8, xbind3 13→11, far 17→16

256 MiB to 1 GiB — quotient 2→0, xfname 4→0, xname2 8→7, xbind3 11→10, fronted 128→127

1 GiB to 2 GiB — tag 2→1, name 3→1, xfresh 11→10, xname 3→1

</details>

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
The current format is `athena-state-5`. Keep the matching executable and `build/card` together. A state may contain
private material and produce passages from it.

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
```

The example ends at 1 GiB. The driver ordinarily evaluates parts 00, 02, 08 and 32. For these runs we
explicitly evaluated the last committed states at part 16 after the stops, then included the corresponding
`p16` as the last report in each comparison.

Each [checkpoint](tools/athena_checkpoint.py) records the text questions and answers, full writes, per-symbol flows
and final intervals, the drawing sheet, [literal overlap by source](tools/athena_trace.py) and input checksums.
[Progress](tools/athena_progress.py) checks for equal panels. The last two columns count gains and losses from the first report to the last.
An exact answer in these tests starts with the reference and ends that token at the required boundary. Its continuation
may be wrong. Closure is measured separately over the reference length. Read the complete prompts and writings in `writes.txt` alongside these counts.

## Mechanisms and limits

The [concept page](docs/THE_LAW.md) gives the laws, and the [network](docs/NETWORK.md) locates their implementations.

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
  per positive port, apportions the balance with the full squares of the incoming flows and preserves the conditional
  proportions inside the sensory band. The support check is exact. The hearing price and a reference forced through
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
  longer contains it. A figure budget limits growth on the card. The equation budget triggers the retirement
  of unprotected groups. One established reading can protect its group, so this is not a strict bound on every
  allocation. Identical rows with independent owners share physical storage on reload. Evaluation limits
  workers from the resident footprint. The measured limits in the State apply to the observed run lengths.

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
| [`docs/`](docs/) | three guides ([THE_LAW](docs/THE_LAW.md), [NETWORK](docs/NETWORK.md), [ELEMENTARY_OBJECTS](docs/ELEMENTARY_OBJECTS.md)) and the [atlas](docs/atlas/README.md) |
| [`research/`](research/README.md) | what the records established, by era. The rest is at `fd10fe83` |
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
