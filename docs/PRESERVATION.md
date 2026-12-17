# Learning which differences to preserve

The [first experiment](TRANSPORT.md) showed how to carry an oriented area, point one leg at a live
occurrence and restore the state before a paired interruption. The question left open was **which of
those distinctions should survive**. This branch gives a candidate distinction a way to earn its place,
lose it and earn it again. All decisions at a step precede credit for that step.

[Library](../src/transport/transport.h) · [Lean](../lean/HolonicsResearch/HNN/Preservation.lean) ·
[Probes](../tools/preservation_panel.py) · [Independent calculation](../reference/transport.py)

## Start with a collision

The whole mass and area of ABBA and BAAB coincide even after any identical continuation. But the two
first halves have areas A ∧ B and −A ∧ B. Any nonzero component distinguishes them. The formal
statements are `uncut_must_miss` and `one_cut_separates`.

In a sixteen-moment path let A be four readings of (5,0), B four readings of (0,5). Give the two
paths different continuations, then give them the same continuation long enough that the difference
stops paying, then distinguish them again. Only the continuation changes. Here is the scale selected
in the common population at four checkpoints, with a separate constant-answer control.

| Teaching so far | Chosen common reading | Final answers on ABBA, BAAB |
|---|---|---|
| 120 identical targets from the start | Mass | 0, 0 |
| 30 alternating targets | Two halves | 0, 1 |
| Those 30 then 120 identical targets | Mass | 0, 0 |
| Those 150 then 30 alternating targets | Two halves | 0, 1 |

In the last row the two-population alternative has also earned its place. Each child needs only its mass.
Thus the same distinction can live in a cut across time or in the assignment of paths to different receivers.
The smaller eight-moment example in `make check` compares the entire 96-step choice history against a
Python calculation that rebuilds the votes from their history.

### How a choice is made

A candidate and the current alternative predict before the next observation. A win means only the candidate
was right. A loss means only the alternative was right. The candidate is used if

    wins − losses > bit_length(wins + losses).

Agreements add no votes. When neither side has won in the most recent half of all comparison opportunities,
the counts clear. This retires a stale advantage as well as a stale veto. The rule is a complexity charge in
mistakes, not a statistical confidence test. Lean proves the exact effect of reversing n votes and a
sufficient condition for recovery from any finite number of losses within the current vote, wins ≥ 3 losses + 4.
Structural pair counts use the same threshold over their full history. The continuous wave uses savings in
bits in place of wins.

## What broke in review

I reproduced the two probes raised by Neon and independently checked by Opus against `262aea396`.
There were two coupled causes of the shared-ending failure. Every teaching row contained one stop and
one question mark. The old equality partition paired them, so the receiver could literally erase
`source` or `destination` before answering. Leaving the row whole restored 512/1,024. At that point
the single final symbol still selected the same linear response in both cases.

[Live](../src/transport/live.c) now reads the actual context vertices of a Simplex listening to the
unabridged rows. A vertex of depth d can challenge its shorter fallback after d visits. If that
fallback changes, it must earn its advantage again. The query keeps the last available cue across
trailing symbols never heard in teaching. That last convention is supplied, so the unfamiliar-mark
control and the mark heard in teaching test different things.

Pairs are directed hypotheses. A row containing either member votes for a direction if the two counts
agree and every prefix has at least as many departures as returns. There must also be evidence of
a departure inside a departure of the same kind, against the same failures. Only mutually strongest,
untied hypotheses are used. A flat separator coincidence alone cannot found a return.

Whenever a pair closes, there are two predictions for the following ordinary event. One was saved just
before the departure could teach the receiver to expect the interruption. One reads the completed
passage including the returning pair. The latter can earn a decision to retain the interior outside the pair. Closing the structural
frame and forgetting its contents are now distinct actions. A crossing cannot discharge an unrelated frame.

| Frozen probe | Original | Learned | Relevant control |
|---|---:|---:|---|
| Shared final mark, in teaching and test | 0/1,024 | 1,024/1,024 | One-symbol query 512 |
| Mark first seen in test | 0/1,024 | 1,024/1,024 | Trailing unknowns hold the previous cue |
| One unclosed departure, interruption | 940/1,024 | 1,024/1,024 | No restoration 256 |
| Same damage, at depth 64 | 7/12 | 12/12 | Closers are requested explicitly |
| Same damage, immediately after a closer | 512/756 | 756/756 | Last opener 250 |
| Eight shared final marks and a malformed row before the balanced school | — | 1,024/1,024 | Pooled directions 512 |

For the shared mark the trace selects depth two. With a repeated mark the relevant question can reach
farther back. No row supplies the answer position. In a separate test, one kind of excursion returns
to an outside name and another makes its inside name available. The two readings get 32/32 each.
Always cutting gets 32 and 0. Always keeping also gets both here, so this small test alone does not
demonstrate a general advantage over retaining everything. The interrupted clauses test the other direction.

The reviewers were right to insist on English. Training on 2,048 rows of the relation school with openers
gives 7/8 on bind, 8/16 on xfresh, 8/17 on xbind2 and 7/16 on xbind3. Total **30/57**, up from 28.
Pooling directions gets 31. The earlier main binder review reported 31, with a different readout.
Unmarked gaps with fixed teaching still give 512/1,024. The stack operation, the supplied word boundaries,
the requirement for observed nesting and the lack of a rule for self-paired delimiters are real limitations.
The symbolic experiment still grows with the vocabulary and observed contexts.

## What survives without stored examples

[Resolution and Branch](../src/transport/transport.c) use the original integer readings. A correction
immediately enters the two opposed output covectors. The old cubic comparison of every new example with
stored paths remains available as a control. The bounded version uses a linear projection with per-coordinate
integer release. Neither its update nor its read needs an old example or a matrix of example pairs.

The candidates in a 16 × 28 chart are the total mass, mass with the whole area, two and four groups with
their pooled masses and all areas down to that scale, then the full raw grid with all areas. The charges
compare every pair of scales so that a fine reader cannot claim credit earned against a superseded one.
Updates are immediate. For deciding what to keep, the competing coefficients are held at the beginning
of a block for as many arrivals as the bit length of its starting index. This prevents a fast update from
getting repeated credit within a run of identical labels. The `immediate` control removes the hold.

A common reader competes with a pair routed by the nearest of two cumulative directions of arrival.
The first two inputs start the two directions. No sense or speaker ID enters the learner. A further
test asks if the squared displacement between a new block mean and the earlier mean exceeds the
average of their within-population variances, computed on projected readings with integer means.
When a run of such blocks earns the same charge, the pre-run fit is restored on the older side,
and a fresh reader starts on the other. The old fit is protected from isolated arrivals until a block
votes for a return there. On that side the common fit must beat the old one to replace it. On the new
side the fresh fit must beat the common one. This prototype admits **one** such change and a binary
split. Repeated regime changes remain an open problem.

For this chart and ten labels the full training budget is 558,600 two-arm coefficient cells, including
the challengers, frozen votes and one snapshot. At 16 bytes per cell that is about 8.94 MB, plus
directions, counters, the chart and scratch space. Sealing the fit frees the challengers and forbids
further learning. The forward joint fits retain 62,440–65,800 cells and 896 routing words, about
1.00–1.06 MB of coefficients and directions. The data adapter holds the corpus outside the learner to
run the controls. Time and space per learner step are bounded at fixed chart and alphabet, subject to
the checked machine counters. The first experiment's 1,527 retained paths on the nicolas fold alone
took about 22.8 MB in path coordinates.

### One pass, all six speakers

Same examples and splits as [before](TRANSPORT.md). Every query runs twice, before and after sealing.
The harness requires exactly the same choices. Each joint trial tests the **same** 500 MNIST images,
so columns about sight are means over six fits, not 3,000 different test images.

| Teaching order | Speech of 3,000 | Sight per 500 | Speech with only the common reader | Sight with only the common reader |
|---|---:|---:|---:|---:|
| Separate fits in forward order | 2,531 | 440 | 2,531 | 440 |
| Interleaved | 2,546 | 441 | 2,270 | 432.7 |
| Reverse interleaved | 2,468 | 430.2 | 2,136 | 417.8 |
| All speech, then all sight | 2,513 | 433.5 | 945 | 440.5 |
| All sight, then all speech | 2,459 | 437 | 2,425 | 269.5 |
| Speech first, change detector disabled | 945 | 440.5 | 945 | 440.5 |

Speech alone scores 390, 433, 447, 380, 447 and 434, in order george, jackson, lucas, nicolas, theo,
yweweler. The learned stages are 3, 4, 3, 2, 3, 3. A fixed stage 3 also gets 2,531 in total.
The earlier unbounded cubic readout got 2,602. The strongest evidence here is retention after an input
change. With speech first, the first new image arrives at 2,501. The receiver declares the change
after 2,534 or 2,546 arrivals, with no boundary supplied. This costs seven image answers per fit
on average against the common reader.

A failure worth reproducing is the earlier 8 × 33 lattice panel. It groups recordings by digit within
a take. The immediate rule scores just 392/3,000. Holding the judging weights raises it to 1,356.
Even the full fixed resolution gets only 1,414. The earlier count table gets 2,056.
Order is a live limitation even after this change. Taking the sound rows of the new panel and
sorting each group of 60 by digit then speaker, instead of speaker then digit, drops the selected
score to 2,236 while the common fit gets 2,472. Doing the converse on the earlier panel raises its
selected score to 1,528. All three comparisons hold each speaker out in turn. This is an order
stress test on a fixed corpus. There is no evidence of immunity to teaching order.

These remain exploratory experiments on the same speaker folds. The tests exercise recognition
with boundaries supplied, outside the full multimodal Athena run.

## A learned span in the actual byte wave

[Recall](../src/transport/recall.c) asks when a previously seen symbol remains relevant. A port has a
last visit and a dyadic age, so no fixed-length buffer of earlier bytes is needed. At each age, divide
the remaining Simplex flow between that age and all older ports. An active context can propose a
different split. In probability units its correction is

    q = p + a p(1−p)
    a = E / (1 + V + |E|)
    E = Σ (observed − p)       V = Σ p(1−p).

Each comparison prices the new split against the current fallback before the answer updates either.
It takes effect when accumulated log savings exceed the bit length of its number of trials.
The global correction can be refined by a port and by repeated active context vertices.
Integer transfers conserve the pulse. Lean proves strict positivity on either side of the local
two-way transfer, before the later rounding that apportions it to individual ports.
The C step checks the total and uses the original carried remainder to hear and write.

Moving the entire wave this way gave cheaper byte scores but hurt absent pairs. The default
`retained` arm leaves the flow untouched on successors with at most one count at the immediately
preceding port. The `open` arm allows all successors. The `short` arm merges ages beyond the old
bit-length window. The `global` arm drops context conditioning. This is an opt-in receiver. The
ordinary Simplex and the earlier Relay remain controls.

| Passage | Simplex | Short | Global | Retained | Open |
|---|---:|---:|---:|---:|---:|
| First four code pieces | 1493.5 | 1488.0 | 1479.25 | 1477.25 | 1476.5 |
| Next two code pieces | 1565.0 | 1559.5 | 1549.0 | 1547.5 | 1546.5 |
| First four web pieces | 2254.75 | 2249.25 | 2236.0 | 2234.75 | 2233.0 |
| Next four web pieces | 2151.75 | 2146.0 | 2135.0 | 2133.25 | 2131.75 |

Means of truncated millibits per byte. Every 512 KiB piece starts fresh, hears all bytes in order and
scores the second half before each update. The last six pieces were added after the rule was chosen.
Most of the gain is in knowing the ages. Context adds little. For pairs absent from the first half
the next four web pieces still cost about 5.5 millibits more per such byte than Simplex, weighted by
the number of occurrences. The open arm adds about 40. A pair absent from the first half can recur
later. There is no oracle flag for that subset in the learner. The age law keeps a sparse set of
corrections on an existing growing Simplex. Only the sensory fit has a data-independent size bound.

## Reproduction

```sh
make -j4 check
make check-card
bash tools/lean_check.sh HolonicsResearch.HNN.Preservation
python3 tools/preservation_panel.py build/transport
python3 tools/return_panel.py build/transport
python3 tools/preservation_panel.py build/transport build/paths
python3 tools/preservation_panel.py build/transport build/earlier
dd if="$WEB" bs=524288 skip=4 count=1 status=none | build/transport ages write
```

The [original reproduction notes](TRANSPORT.md#reproduction) identify the input adapters, the optional
English panel and the previous checksums. The first 3 MiB of code and 4 MiB of web in this test have SHA-256
`638c7cb1b4605a46c017e4ee38eb758ca8286814a54b576d6fdfae0d19f44086` and
`53d724d45123037ab8d5de733bf19932c487d1c0f079815cfa794df195f7f5c3`.
Use skips 0 through 5 for code and 0 through 7 for web. The optional `write` prints the complete
160-byte continuation from each arm. These are coding results. Coherence of free writing is unestablished.

`transport stream trace` prints actual depth, votes, cuts, retained interiors and the number of learned
pairs to standard error. `stream original`, `stream one` and `stream cut` isolate the original rule,
one-symbol conditioning and compulsory closure. The [panel driver](../tools/preservation_panel.py)
shows the numeric wire format. `transport resolve` receives no labels for test paths. An explicit
SIZE_MAX command seals a fit. Sealing is irreversible, and the program never applies it automatically
during training. The program exposes no change to the default production training loop.
