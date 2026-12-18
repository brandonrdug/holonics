# What an ordered contact can carry

This page records the first experiment, at `262aea396`. The [learned preservation follow-up](PRESERVATION.md)
revisits the three receivers, including two breaks found in review. For this page's original symbolic
control use `build/transport stream original`. The default `stream` now runs the learned version.

An experiment on top of `61980b402`. [C library](../src/transport/transport.h) · [panel](../programs/transport.c) ·
[integer reference](../reference/transport.py) · [Lean](../lean/HolonicsResearch/HNN/OrderedContact.lean)

The question is whether Athena can reuse the **way two events met** when their exact history has never occurred.
There are two distinct requirements. A spoken digit should survive changes to a voice. A repeated name should
survive a change of spelling **and the answer should change spelling with it**. A single invariant summary can
serve the first requirement and actively destroy the second.

The experiment keeps a passage in two forms. One is a sum and an oriented area over the passage. The other
points one leg of that same area at a live occurrence. A learner can attach a response to a measurement shared
across names and still deliver it to a name it has never learned. In the running byte model the response goes
through the existing Simplex wave and mouth. The sensory and symbolic panels exercise separate readouts.
Only the joint speech and sight trials share all learned weights. No default learner or world was replaced.

## The algebra and its limit

Let a reception be a vector of integer increments. For a path of receptions let

    X = Σ_t x_t
    A = Σ_{s<t} x_s ∧ x_t
    (u ∧ v)ᵢⱼ = uᵢ vⱼ − uⱼ vᵢ
    (X,A) ⋅ (Y,B) = (X+Y, A+B+X∧Y).

This is the antisymmetric second level of a path signature, with doubled area. The cross term lets two
passages meet without replay. A path followed by its negated reverse cancels. Reversing just the order flips
the area. The analogy with [HandedCycle](../lean/HolonicsResearch/HNN/HandedCycle.lean) is literal on two axes.
A change in two channels can enclose area in the plane of their accumulated readings even when both end at rest.

There is a sharp obstruction. For *any* two increments a and b, `abba` and `baab` have identical X and A,
even after any common continuation. Their innermost pending names can differ. No increase of width in the
individual encodings resolves this collision for a single such summary. Subdividing the path can separate this
particular pair.

Now give one occurrence i an extra unit coordinate u, absent everywhere else. Its row of A is

    Aᵤ = sum after i − sum before i
    2 (sum after i) = X − xᵢ + Aᵤ.

An entire following census survives, with no rounding ambiguity. At query time, contracting all those rows
against one covector takes a left and a right running sum. There is no matrix of occurrence pairs to store.
Pooling the two directions instead gives the order control.

The Lean module uses the framework's ordered transport word. It proves the join, reversal, collision, pointed
identity, the kernel of contrast below, the least discrete correction and restoration under a well-paired
excursion. Restoration assumes the event assignments are correct. These are algebraic statements.
They do not certify the C implementation, the assignments learned, classifier accuracy or language quality.

## A stability issue in the proposed field

The lateral cap at `gemini/umhf-field` commit `88a91f05b` bounds an entry. There is a counterexample to the
stated contraction guarantee even with zero diagonal, alternating diodes, integer shifts and damping.
For 16 ports put sᵢ = (−1)ⁱ, Wᵢⱼ = sᵢsⱼ/8 off the diagonal and zero on it. Every entry respects the
cap. Ws = (15/8)s. This ray is compatible with every diode. At zero drive, one free half step maps the
Q12 magnitudes 0, 8 and 4096 to **0, 11 and 4096**. I checked those three values in the branch's
`cpu_h` and encoded the witness in Lean as `coherent_gain` and `coherent_counterexample`.

For a reproduction in a scratch translation unit including that revision's `field/field.c`, initialise
`FieldConfig` with `field_config_default(&cfg,2u,16u,2u,1u)`, set `cfg.flags=FIELD_FLAG_LATERAL`,
`cfg.damp_sh=1`, then `field_init(&f,&cfg)`. Set `f.w_hh_q12[16*i+j]` to zero on the diagonal and to
`512*s[i]*s[j]` elsewhere. Call `cpu_h(&f,zero16,in,zero2,0,out)` with `in[i]=m*s[i]` for each m.
This tests a permitted configuration. It says nothing about whether any trained matrix reached it.
For the real-valued relaxation, bounding the sum of absolute entries per row strictly below one would
give a sufficient sup-norm condition. Quantized stalling needs its own check.

## One pass over spoken and written digits

Each example supplies a rectangular path and then one label. The panel supplies the recording or image
boundaries, the scale, and a finite answer alphabet. The [host instrument](../tools/gesture_panel.py)
uses 256-sample Hann windows at 8 kHz, a stride of 64, an integer radix-two transform, 28 bands, the
span within 100-fold of the loudest frame's energy and quarter-bit levels over the top 12 bits. It uses no
other recording to set a level. Overlap of intervals deals that span into 16 parts. For MNIST the 28 rows
go into 16 parts by the same overlap. The learner receives no speaker or sense flag. A label means the
same digit in both senses. No speaker-wide mean, cross-fold normalization, replay or test correction is used.

For T by D readings x, the area arm first forms

    Zᵢⱼ = TD xᵢⱼ − T rowSumᵢ − D colSumⱼ + total.

The exact kernel is xᵢⱼ = aᵢ + bⱼ. This removes a common time-dependent level and a persistent channel
offset. The statement concerns the readings after the receptor has quantized them. It gives no guarantee
of invariance to physical speakers. The raw arm deliberately keeps the discarded information.

The clock is one more channel at the integer rms magnitude of Z. The C implementation joins adjacent
passages, retaining areas over one, two, four, ... intervals while at least four moments fit in each.
A view is the flattened raw grid, the contrast grid or all the areas at one level. Project each separately
toward unit length. Shift all coordinates together if needed before squaring, use the ceiling of the remaining
norm and truncate toward zero at Q = 65535. A zero view stays zero. The kernel is the cube of the mean
of raw similarity and the average area similarity, with inner products, means and the cube released
toward zero at each indicated division. Before quantization this is a polynomial kernel. The proofs
require no claim that rounding preserves positive semidefiniteness.

Every heard path can leave one balanced correction. At scores s, world label y, strongest other label b and
self-contact k > 0, put

    d = max(0, Q + s_b − s_y)
    m = ceil(ceil(d/2) Q/k).

On a later contact c, move trunc(mc/Q) from b to y. Total response is conserved even on negative contacts.
This is a kernel passive-aggressive update. The deposit is the least integer that closes this particular
margin on re-presentation. Another rival can still win. At zero self-contact nothing is stored.

`transport_step` is the sequential API. It keeps only nonzero corrections and their projected paths.
It uses linear storage in the number of retained paths, with linear work per new path at fixed shape.
The panel caches pairwise contacts on the card for reuse across folds and controls. Its scratch space is
quadratic. For the 6,000 paths there are 3,738 coordinates per path. No label enters the card kernel.

### Results and controls

Six independent fits, holding out each of the six FSDD speakers in turn. Each hears 2,500 recordings
and answers 500. The sight-only arm hears the first 2,500 training images and answers the first 500 test
images. The joint arm interleaves the same two training sets and uses one state with ten outputs. The 500
images repeat across fits. Sound order is take, speaker, digit. Reverse changes training order only.

| Reader | Spoken out of 3,000 | Written out of 500 |
|---|---:|---:|
| Cell counts with Laplace smoothing, eight training quantiles | 2,107 | 409 |
| Nearest by the combined contact | 2,301 | 449 |
| Sum of combined contacts by label | 2,214 | 395 |
| Raw grid, same correction | 2,358 | 461 |
| Contrast grid | 2,427 | **470** |
| Raw and contrast | 2,469 | **470** |
| Areas alone | 2,401 | 456 |
| Raw and absolute areas, orientation erased | 2,395 | 453 |
| Raw and oriented areas, linear | 2,522 | 440 |
| Raw and oriented areas, cubic | **2,602** | 463 |

| Held speaker | george | jackson | lucas | nicolas | theo | yweweler |
|---|---:|---:|---:|---:|---:|---:|
| Sound alone | 412 | 438 | 464 | 395 | 450 | 443 |
| Sound alone reversed | 399 | 442 | 452 | 394 | 445 | 449 |
| Joint sound | 411 | 440 | 459 | 396 | 451 | 435 |
| Joint sight | 463 | 463 | 461 | 465 | 463 | 462 |
| Joint sound reversed | 392 | 439 | 453 | 393 | 435 | 449 |
| Joint sight reversed | 479 | 478 | 477 | 478 | 476 | 479 |

**The receptor matters.** On the earlier 8 × 33 eight-level lattice rasters, this same combined correction
gets 1,669 and a plain count table gets 2,056. On the new instrument keeping orientation buys 207 over
absolute areas. These are exploratory results. I used the same folds to investigate bands, timing,
centering and kernel powers before fixing the integer implementation. They need independent replication.
The experiment does not demonstrate positive cross-modal transfer, automatic segmentation, speech synthesis
or a new result on the full Athena panel.

## Returning a symbol

[Live](../src/transport/live.c) learns from every next symbol inside a row. A permanent covector selected
by the last symbol reads each occurrence's pointed row, its analogue restricted to the two adjacent
contacts and a constant. The best occurrence speaks for its port. Silence competes at score zero for a
symbol outside the row. Distinct ports tied for first place abstain. The correction is along the feature
difference of the true and rival occurrences, rounded up by the same margin rule using the squared
length of that difference. There is no vocabulary parameter for the answer itself.

Separately, each complete teaching row refines a partition of ports by their counts in that row.
A class with exactly two members proposes a reversible pair, directed by first arrival. A matching return
restores the path before the most recent outstanding departure. This built-in operation is equivalent to
a stack with learned pairs. No stack state, answer slots, names to choose from or products of a verb
and a question are supplied in the prompt. Equal counts can occur accidentally, a malformed row can split
a real pair, and the current partition refinement is quadratic in vocabulary size. This is an experimental
readout for bounded episodes.

The [stream control](../tools/return_panel.py) teaches 2,048 relations, plus 39 balanced words of depth at
most three, separately. The symbols are words and punctuation. The harness supplies boundaries.
All 1,024 questions in each group use names and openers absent from teaching. The misleading clause in
an interruption is nested 4 to 32 levels *inside* the relation. The second curriculum adds zero to two
filler symbols after the second name during teaching. The gap test inserts one to eight unfamiliar symbols.

| Group | Fixed teaching | With filler | Directions pooled | Without restoration, fixed |
|---|---:|---:|---:|---:|
| Flat | 1,024 | 1,024 | 512 | 1,024 |
| Same prompts, names exchanged | 1,024 | 1,024 | 512 | 1,024 |
| Interruption | 1,024 | 1,024 | 512 | 256 |
| Unmarked gap | 512 | 1,024 | 512 | 512 |

Asked which port would close next at depth 64, the receiver gets 12 of 12, then 756 of 756 just after
a closer, against 250 without restoration. It abstains on all 12 empty paths. This measures the identity
of a return conditional on closing. The learner does not predict when the world will close.

On 2,048 lines from the existing English school with openers, the eight `bind` prompts give 6 correct.
The additional `xfresh`, `xbind2`, `xbind3` sheets give 8/16, 7/17, 7/16. Total 28/57, pooled 29/57.
These are predictions of whole supplied units, so comparison with free letter writes would be misleading.

## A live receiver in the byte wave

`relay_step` calls `simplex_tell_whole` and then `simplex_step` for both hearing and writing. It points
at the last occurrence of each symbol among the most recent bit-length-of-time events. At signed score z
in units of 1/65536 the tilt is (1 + z⁺)/(1 + z⁻). Only the last occurrence of a symbol gets back its
indicator less its share of the tilted wave. The transpose of the same running sums carries that residual
to the active weights. The update divides by the integer square root of the receiver's count, and by
the passage length as well for the wide row. This is a local error rule. No upstream gradient is retained.
`recency` learns only the constant for symbols still present. `pooled` adds the two directions.

I split the first 2 MiB of each stream into four disjoint 512 KiB pieces. For every piece and arm a fresh
learner hears every byte once. Each byte of the second half is scored before its update. Add one unit to every
port and 256 to the wave for the log score, since even the base has zero shares. The program also counts
these zeros separately. Each entry is millibits per byte, truncated.

| Stream | Simplex | Recency | Pooled | Oriented |
|---|---|---|---|---|
| Python | 1498, 1284, 1603, 1589 | 1487, 1280, 1596, 1581 | 1480, 1274, 1586, 1570 | 1479, 1270, 1584, 1569 |
| Web | 2310, 2327, 2300, 2082 | 2301, 2317, 2291, 2075 | 2299, 2315, 2290, 2072 | 2298, 2316, 2291, 2073 |

All eight beat the base. Direction helps over pooling on code by 1–4 millibits. On web prose it loses
one millibit on three pieces. Pairs absent from a piece's first half are a weak spot. On the first code
piece their cost rises from 5,877 to 5,895 millibits, with a uniform byte code at 8,000. The pair subset
is selected using the outcome. It is a diagnostic, not a coding strategy.

Here are the four full 160-byte continuations at the first web cut, with line breaks and a trailing space escaped. They still
drift between topics and formats. A lower code length gives no warrant for a claim of coherent prose.

```text
simplex writes  then $1,60000   100   000    Old_age   Offline                 #case |word1| ==0 and 2006-11-138\x0a\x0aPubMed Abstract | CrossRef Full Text | Google Scholar\x0a\x0a51. I\x20
recency writes  take the best the same list as the might be his hairstylesheet" hits="1" branch="False" />\x0a        <line number="27" how to process Olympic occurs were reviews
pooled writes  tell me in the prevalence of CA was a new file served as the management Sciences, unrealize your server started the second on to see the ones between the follo
oriented writes  then file that read at least one of the enable it is a map on the documentation in the area at the value the previous case it helps any patients with certain t
```

## Reproduction

The small checks need no recordings. The larger probes use local datasets supplied by the caller.
The command `card=here` runs the kernel on the processor. Use `card` for the large panel on an available GPU.

```sh
make -j4 check
make check-card
bash tools/lean_check.sh HolonicsResearch.HNN.OrderedContact
python3 tools/return_panel.py build/transport
python3 tools/gesture_panel.py "$RECORDINGS" "$MNIST" > build/paths
python3 tools/gesture_panel.py table < build/paths
build/transport card panel < build/paths
for input in "$CODE" "$WEB"; do
    for piece in 0 1 2 3; do
        dd if="$input" bs=524288 skip="$piece" count=1 status=none | build/transport bytes write
    done
done
```

`RECORDINGS` holds the 3,000 WAV files. `MNIST` holds the original gzipped IDX files. For the optional
earlier sound control, pass `earlier "$WORLD_DIR"` to the gesture tool. For the additional English rows
pass the panel TSV as the second argument to the return tool. The latter two controls need the earlier
local experiment files. No data or transcripts ship with this branch.

| Input | SHA-256 |
|---|---|
| Generated joint paths | `b316a422a1deb480acb5109103e4958aefab158babbf491c5dc5add546762da7` |
| Earlier sound paths | `101ec2b599795d7a2ad6edba643945665a13e883b53f41d726550d817fee742f` |
| First 2 MiB of code | `377980b842277a5be1be151c60f0ec60338d29885c0b1071d3d80c124d81ba70` |
| First 2 MiB of web | `65bc38f995b3b808d41045f563e596f748963706f8381a3424c9768b19821832` |
