# LibriSpeech is the paired acoustic programme, and its ingestion contract

[project-postulate; agent-inferred, October 10] Refs #73, #148, #386.

## 1. The decision and its reasons

**Brandon's direction** (October 10). The acoustic work moves to real audio from an obtainable internet dataset. It must
pair with transcripts and speech or musical patterns, be sustainable, and be chosen by thinking it through. The seven-value
synthetic tone stays a diagnostic. He approved the downloads.

**The choice: LibriSpeech** ([OpenSLR SLR12](https://www.openslr.org/12/), CC BY 4.0), reached independently by Claude and
by Epime's coordinator.
- **The pairing.** Every utterance has its transcript. Mila's Montreal Forced Aligner word and phone alignments for all 980
  hours are added ([Zenodo 2619474](https://zenodo.org/records/2619474), `librispeech_alignments.zip`, md5
  `2bab567d0ace651a4ba254e813629f46`; its rights are pinned before use, §3).
- **The text line.** Speech paired with text joins the acoustic line to Athena's text line: two boundary charts of one
  field.
- **Brandon's own order.** The May 25 audio-diet roadmap (laboratory `src/docs/audio-diet-roadmap.md`) puts read speech to
  words first, names LibriSpeech, and keeps music as the capstone.
- **Sustainability.**
  - A stable host since 2015, with a published `md5sum.txt`.
  - Consent-clean: LibriVox volunteers reading public-domain books.
  - Native 16000 Hz mono FLAC, so there is no resampling or channel decision.
  - Official speaker-disjoint splits.
  - It scales from 100 hours to 460 and 960 without a format change.
- **The splits.** `train-clean-100` (251 speakers) cultivates. `dev-clean` (40 speakers, 2703 utterances, 310337932 samples,
  already local and measured on July 28) is the held-speaker development read. `test-clean` stays sealed until a final
  evaluation is declared.
- **Music is deferred, not dropped.** MAESTRO v3 (piano audio with MIDI at about 3 ms, CC BY-NC-SA 4.0) is the music
  register. It is offered only as a 101 GB archive, and the volume is at 91 percent, so it comes by a later decision. FMA
  has tags, not note patterns. The local soundfont is the GS+SFX portion and has no piano.

## 2. The ingestion contract

1. **The source and its lineage.**
   - Each subset is verified against `md5sum.txt`.
   - A `SOURCES` manifest under `.local/data/librispeech` records the URL, md5, license and retrieval date.
   - The speaker, chapter and utterance identifiers, the transcript and the split assignment are kept as exterior lineage.
     They are never native classes or routing keys.
   - Nothing from the corpus is committed.
2. **The clock and the extent.**
   - One tick per native sample at 16000 Hz, mono.
   - Each file's extent is exactly its sample count.
   - Nothing is resampled, trimmed, normalized, mixed or padded.
3. **The exterior decode.**
   - FLAC is decoded to signed 16-bit PCM by the exterior decoder (`flac`, with its version recorded).
   - Decode equality is certified by the stream's own STREAMINFO MD5 of the decoded audio, and the decoded PCM's sha256 is
     recorded.
4. **The drive.** A sample `s` drives the port at the amplitude `s · 2^(−15)`, the PCM lattice of the existing exterior
   codec (`examples/acoustic_release.rs`). No finer value is invented.
5. **The passages' continuity.**
   - Each utterance opens the bank of rings at rest. A file junction is not a physical continuation, and LibriSpeech
     segments begin at a pause.
   - The field (the listener: its constitution, current and moments) continues across utterances in corpus order. Each
     utterance's start is an epoch boundary at the receiver's section.
6. **The pairing as world material.**
   - Transcripts are exact text.
   - Word and phone times from forced alignment are external estimated annotation, not exact tick-level truth: they are kept
     raw, with the aligner and source revision and their declared rounding.
   - A time on the 10 ms grain is the sample index `160 · k` exactly, but that exactness is of the index, not of the event.
   - An utterance without an alignment gets no invented per-word times. It stays eligible for utterance-transcript
     pairing, and only the time-local readings that need the annotation exclude it.
   - Annotations enter only as declared comparison targets at the receiver's face, and as lineage.
7. **Training-only constitution change.**
   - Deposition runs only on `train-clean-100`.
   - On `dev-clean` the field receives and continues, but no deposit is applied.
   - Book overlap between training and development is listed from `BOOKS.TXT` and `CHAPTERS.TXT`, and development readings
     are split into book-seen and book-unseen. Speaker separation alone does not certify unseen text.
8. **What release needs, and what is kept.**
   - The bank's per-sample lattice state and its carried remainders are the exact port. Each sample's emission
     `e_b = b_b − a` is exact from it.
   - The field reads the bank through each ring's section crossings, as the departure-port line does. Between crossings
     the drive enters as phase-carried moments, never as a tape.
   - Release regenerates samples through the learned relation (§3, M4). The part of the actual signal it does not
     reproduce is the cokernel, reported as such.
9. **Storage.** A workload-derived reservation of 32 GiB without whole-corpus PCM, and 48 GiB with it (Epime's estimate,
   from 189611483136 bytes free). Archive members are inspected before extraction counts are claimed.

## 3. The programme

Ownership: Claude is the sole source writer. Epime owns acquisition, source review and the validation queue.

- **M1, the exact fixed-denominator receiving realization** (no reduction, nothing learned).
  - Per ring and phase, the lattice tick of `ResonatorOperands::step` is linear with fixed rational coefficients:
    `right = 2Cw + h a − hKu`, `image = solve · right`, the carry onto `2^(−L)` with its remainder,
    `u′ = u + h·rate`, `w′ = 2 rate − w`, and the balance terms quadratic in the same.
  - It is realized as a fixed-denominator integer kernel, with the consumer equation
    `integer_tick = ResonatorOperands::step(.., Some(lattice))`, bit for bit: the state, the remainders, the port work,
    the chart and the split.
  - Rings and utterances are disjoint, so they run in parallel.
  - It is the fastest coherent prerequisite with a present consumer. The lattice port measured `207570405132 ns` for
    `109680` ticks of 24 rings on 12 threads, about 0.95 ms of thread time per ring-tick, so `dev-clean` alone would take
    days.
  - A block transport with a decoder could also emit each sample. That join is not built, so the integer kernel is the
    route with a consumer now, not the only possible one.
  - **Acceptance (fixed before source):**
    1. Bit identity with the rational lattice step over the sens6 recording's 93680 ticks and 24 rings, in the
       configuration of `RELEASE_RUN.v1`.
    2. One full `dev-clean` utterance received at every tick, with every balance closed.
    3. The measured time per ring-tick, and the projection for `train-clean-100` from it.
- **M2, the learned receiving relation on real speech.**
  - The bank receives each training utterance.
  - The field over the bank's phases carries `W_phys` per ring on the joint residue carrier, learned by its certified
    steps.
  - The discriminating reading is on `dev-clean`'s held speakers, without deposit, against the zero relation, as K4 was.
- **M3, the transcript pairing.** At each aligned phone and word span, the field's released face is compared with the
  annotated symbol and coded against flat, on held speakers, split by book overlap.
- **M4, the learned emission.**
  - A held-speaker utterance continues from its prefix. Each sample is chosen on the PCM lattice so that the bank's next
    states meet the learned relation's predictions: `s` minimizes `Σ_b ‖A_b x_b + B_b s 2^(−15) − ŷ_b‖²_(G_b)`, an exact
    convex quadratic. The chosen sample is the nearest admitted integer to its minimizer.
  - It is compared with the actual held-out continuation and with the zero relation, and then conditioned on text through
    the alignments.
  - It is rendered for Brandon only as learned output, once its acceptance passes.

Each of M2–M4 fixes its acceptance before its source, from M1's measured rate.

**Joins owed before M2–M4's sources** (Codex's source review, October 10).
- **Paired learning is a learning relation, not a later score.**
  - M2 and M3 need the concrete comparison on training material only, and the reached covector that joins the
    transcript to deposition.
  - Annotating or scoring an audio-only relation with transcripts afterwards is not paired learning. This
    acceptance and its interface are fixed before M2 or M3 is built.
- **The encoding join is missing.**
  - The native encoding consumer is `Encoding::squares` (`D E = ρ`, `E T = U E`, `E B = J`), and `Encoded::through`
    requires a field-located chart.
  - Feeding the bank's quadrant labels through an identity chart does not join learned acoustic symbolization to
    Holonic Encoding. "Phase-carried moments" names the law; it does not implement this join.
  - `pass_residual` advances the clock and the address, with no injection, comparison or deposit.
- **M4's quadratic is the unsplit image's.** The carried tick has `⌊(2X + P)/(2P)⌋` and a carried `ρ`, so the state
  as a function of an admitted sample is piecewise affine through its carries. Before M4's source, the choice is
  declared: either the nearest admitted sample to the affine minimizer, as a proposal with its executed residual
  reported, or a certified minimization of the actual carried objective.
- **Parallelism.** Independent bank passes run together. A continuing field with corpus-order deposition across
  utterances needs its commutation or reduction law before it is parallelized.
- **Prior evidence for M2.** The July 21 exact-replay result (laboratory `audio_inscription/exact_pcm.rs`) reconstructed
  every sample. A different same-speaker recording of the same word did not make contact, and that result refused a
  larger corpus or a looser threshold as its repair. Relative acoustic transports are what M2 must learn. The exact
  transform's parity and extent laws are reusable; its retired event and factor machinery is not.
- **The alignment artifact's rights.** The Zenodo record's retrieved rights section did not establish CC BY 4.0. The
  rights are pinned if the artifact is used, and utterance-level transcript pairing does not wait for it. An utterance
  without an alignment stays eligible for utterance-transcript paired learning; only the time-local phone and word
  readings that need the missing annotation exclude it.

## 4. Measured: M1, the integer kernel receives real speech exactly

[measured, developer evidence; natively validated] ([receipt](receipts/2026-10-10-librispeech-m1/M1.v1.json).)
- **The sole validator's native run at `09958bc7` passed every stage:** the gate (63 tests), the 7 `lattice_kernel` tests,
  the release build, the 24-ring identity read (`55547632183` ns) and the 24-ring receive read on `dev-clean`
  `1272-128104-0000` (`28569999208` ns).
  - The recorded 20408 and 20384 KiB are the command wrapper's descendant peaks, not isolated bank-process peaks. The
    validator's charged group peaks are in its operational readout.
- **The owner.**
  - `hnn::ring::ScalarLatticeKernel` and its opaque `KernelState`, bound to the kernel's law `(c, k, d, Y, h, L)` and
    not to `P` alone. Codex showed two laws sharing `P = 4`.
  - `tick` is the bare kernel. `step` rebuilds the whole `ResonatorStep` from the integers. `integers` and `rational`
    convert between the integer and rational states.
  - Every refusal is atomic: the next state is staged and checked before it is published.
  - Every read of a state (a tick, a step, its rational form) admits it first, by width and law. A state carried on
    `2^(−32)` and read through a kernel on `2^(−16)` is refused, not rescaled. (Corrected on Codex's final review:
    `rational` had read a state through any kernel.)
- **The tests** (`hnn::tests::lattice_kernel`, 7 passed):
  - bit identity with the rational lattice port, and whole-step identity field for field, on three bank rings;
  - ties upward on both signs, on a ring of even `P`. Of the bank's 24 rings, one has odd `P`, where no tie is
    reachable;
  - a mounted state continues across a chunk;
  - refusals leave the whole state unchanged: a forged remainder, a state of another law with the same `P`, the clock
    at its carrier's end, and a drive of the wrong width;
  - a non-scalar ring is refused;
  - a state is read only under its own lattice and material.
- **The utterance.** `dev-clean` `1272-128104-0000`: 93680 native samples, FLAC STREAMINFO MD5 verified by `flac -t`.
  - It is byte-identical to the sens6 cultivation WAV of the August world-tube campaign. That file came from this
    held-out utterance through the `librispeech_asr_dummy` validation row.
  - It is development evidence, never unseen material for a later learning read.
- **The identity read.** All 24 rings, every tick's whole step equal to the rational port's field for field, on one
  clock, with the port's balance closing. Wall `51434071793` ns (`51434071793/52868926039` of its projection), peak
  resident set 13828 KiB.
- **The receive read.**
  - All 24 rings at every native sample, every balance and port balance closed. The bare kernel reaches the same
    state.
  - The whole-step receipt costs 72524 to 171465 ns per tick; the bare kernel 328 to 742 ns (ceilings).
  - Wall `27791024664` ns (`27791024664/28241742656`), peak resident set 13744 KiB.
  - Against the rational lattice port's about 0.95 ms per ring-tick, the bare kernel is three orders of magnitude
    faster. That rate was measured with the census and codec work beside it.
- **The corpus projection.** `train-clean-100` holds 5794034668 native samples (the admitted manifest: 28539
  utterances, 251 speakers).
  - The developer read's largest bare cost was 742 ns. The native run's per-ring average ceilings reached 1073 ns
    (the validator's operational readout), and the projection takes the larger.
  - The bank is `5794034668 × 24 × 1073 / 12 = 12433998397528` ns on 12 threads, in `[3, 4)` hours.
  - This is a one-utterance linear sizing. Corpus decode, load, traversal and sustained memory are unmeasured.
  - The whole-step receipt is a validation instrument and is not projected over the corpus.
  - On the corpus, the bare kernel's per-tick remainder check carries the balance, which closes identically.
- **Scope.** Nothing is learned in M1. It is the exact receiving path that M2–M4 consume, with the joins they owe
  stated in §3.

## 5. The paired join, recovered: the entry is the blocker

[measured by source recovery; agent-inferred where marked] A read-only recovery of the owners, the atlas, the records
and history at `13f8c734` found that no owner couples an acoustic-driven field with a text target.

- **Text has no running route into the HNN.**
  - `Encoded::through` admits only a **located** chart (`encoding.rs`, `through`: `chart.located … ok_or(Unencoded)`).
  - A located chart needs the passage to be carried by a rigid helix transport within the joint period ceiling 4096,
    with its classes no more than the receiving cells.
  - Text is not carried. On October 5, key location on the byte chart failed at every distance within 32
    observations, and local keys came out empty or plural
    ([the same path on text](2026-10-05_THE_SAME_PATH_ON_TEXT_KEY_LOCATION_AND_THE_RELEASE_ON_THE_BYTE_CHART.md);
    [local keys](2026-10-05_TEXT_REPAIR_BY_LOCAL_KEYS_GLUED_ON_OVERLAPS.md)).
- **Speech on a bank has no entry either.**
  - The tone entered as one ring's located section word. A speech bank is 24 independent rings, and real speech is
    rarely locked: the census found 6730 locked windows of 52349, with near-returns of period 1.
  - "Located rates locate the bank, not the recording" (CONSTRUCTION_STATE).
- **The field's own moment chart exists and is refused.**
  - `PassageChart::moment(field, ring)` is the native source-moment chart `m′ = Pᵗ m + B e_x`, a class entering at node
    `0`. It is the phase-carried moment law of the retention contract, and `Encoding::squares` checks its injection
    square (Lean `HNN/Encoding.injection_square`).
  - `through` refuses it as `Unencoded`, as it refuses the authored copy and identity charts.
- **Missing joins, named.**
  1. An admission law for non-located passages.
  2. A comparison between two encodings: `compare` reads a target only in the producing chart, and a field has one
     alphabet.
  3. A map from an annotation or transcript to the field's stations.
  4. The physical port joined to the resident.
  5. Coupling across the bank's rings.
- **The recorded failures a paired design could repeat:**
  - scoring audio with transcripts afterwards (the speech-bind lookup);
  - an identity or digest chart standing in for contact (July 23);
  - a larger corpus as the repair (July 21);
  - seen graded as unseen (this record's held utterance is the August sens6 file; the speech-bind clip split);
  - text run on its codec's grain;
  - a concept attached as a feature.

**The route, agent-inferred, to be agreed before source.**
- **The moment chart is the general entry.** The located chart is its compressed special case, carried by a navigator
  the passage already fits.
  - The moment chart carries no authored structure. The class enters as itself, `e_x` at node 0, through the field's
    own rotor, and every relation between classes must then be learned in the constitution by deposition.
  - That is the "no catered machinery" law. The copy and identity charts stay refused because they place an exterior
    code as the field's state.
- **Step E1, the entry law.**
  - `Encoded::through` admits a moment chart founded on the admitting field: its squares hold and its rotor is the
    field's own source ring. Guard 9 is amended with this reason.
  - A text passage enters with the transcript alphabet (28 classes: 26 letters, the apostrophe and the space, read from
    the corpus, not declared) as its exterior boundary chart. A bank ring's section classes enter the same way.
  - **Acceptance:** the admission refuses the copy, identity and byte charts as before, and admits the moment chart
    only on its own field.
- **Step E2, the discriminating read on text alone.** Paired learning presupposes that each side is learnable in the
  field.
  - **Hypothesis:** the field, fed `train-clean-100` transcripts through the moment chart and learning by its own
    deposition, codes held-speaker `dev-clean` transcript characters at its receiver's face below the flat code.
  - **Observation:** the series of code lengths by passage against flat, on unseen text. The book-overlap split is
    reported, with no claim of dominance.
- **Then M2 and M3 proper:** one field with the acoustic and the transcript sources, where the transcript's comparison
  covector reaches deposition (missing join 2), fixed before its source.

**The route corrected, before any source** (October 10, from THE_MACHINE guard 9 and Codex's reviews).
- **E1 is withdrawn.** Guard 9 refuses "the moment chart over exterior codes" at `through`. Exterior data waits until
  the field's own keys and deposition found its encoding, and a declared identity is never the bypass. Admitting the
  moment chart would make exterior codes the classes.
- **A structural point for the pairing stage.**
  - A field's clock is one odometer: `Field::step_class` advances every ring by its lock fit, with carries.
  - Two media with their own clocks are therefore two fields, each with its own navigator, encoding and moment, joined
    as a Holarchy by a coupling contact whose material is the learned paired relation. No consumer joins two HNN fields
    today; that join is owed.
- **Adopted for the later paired gate** (Codex):
  - the causal order of a prefix: release, compare with the absent next character, then ingest it;
  - the joint carrier is not a product period: per-ring marginals lose co-occurrence, and the dense product chart
    (`4096 × 28` states) cannot be built naively on this host;
  - controls: matched against mismatched real audio on the same transcript prefix, independently chosen and naturally
    matched in duration, with every no-deposit probe branched from the same complete state. Present against silent
    alone does not separate a learned relation from a length or occupancy cue.
- **The first problem is the native encoding of real speech.**
  - The tone was carried by a located chart because it is periodic. Real speech is plausibly a succession of locally
    carried spans with departures between them (the bank census: 6730 of 52349 windows locked).
  - The departure-port line (the station join, B0, per-hypothesis fields) was built for exactly a passage that departs
    from its located chart.
  - **N1, proposed.** On `train-clean-100` speech received by the M1 bank, how much of each ring's exact section word do
    the field's own keys locate?
    - Read: the carried spans with their local keys, the departures, the station join's publications, and then, with
      the key families fixed from training, the held-speaker coverage on `dev-clean`.
    - Its acceptance is fixed before source. Text's own keys are a separate, later read, and pairing waits until both
      sides have founded encodings.
- **N1 withdrawn before source; N1′ proposed** (recovered from the
  [bank record](2026-10-10_A_BANK_OF_RINGS_SOUNDS_ITS_EMISSION_ON_A_BOUNDED_LATTICE.md)).
  - A census of located keys over each ring's section word repeats a recorded failure on this very utterance. The
    record's locks, located rates, near-returns and W3 keys all "locate the declared bank's own resonances, not a
    structure of the recording" (§10, §14, §15, §27b), and §15 says "No further ring-bank variant". The recording's
    information was found in the within-cell index.
  - Never measured: each ring's state relative to its own free rotation.
  - **N1′.** Per ring and per receiving region of `R` ticks (160, the final partial region at its own `R`), the region's
    drive moment is `m_k = x_end − A^R x_start = Σ_j A^(R−1−j) B a_j`.
    - It is the helical code's face of the region on the ring's own navigator: the free rotation divided out.
    - Its relative transport between consecutive regions is a planar similarity in the ring's energy metric: a turn and
      a boost, by the Swing law. It is invariant to a common gain on the exact law, and the lattice's rounding residual
      is reported.
  - **N1′'s decision, as first proposed and then corrected before source.**
    - The first proposal compared the series against the time-reversed samples and the free ring. Both were withdrawn
      before source.
      - The free ring's corrected moment is zero, so it has no class distribution to match.
      - Reversal can expose causal order without discriminating learned speech structure, so it does not test the
        hypothesis. (Corrected on review: a palindromic drive refutes any "always differ" claim.)
    - **The rule executed, fixed before source.**
      - The transport is read relative to free evolution (`m_(k+1)` against `A^R m_k`).
      - The sign-flipped utterance must give exactly negated corrected moments and identical transports.
      - The face is refused if, on every ring and utterance, at least 9/10 of the transports are near-identity
        (`|turn| < π/4`).
      - Otherwise the next loop locates the field's own keys on the relative transports (guard 9) and measures
        held-speaker coverage.
    - Time reversal is not part of the executed read.
    - Empty and plural results are reported as such, and no limit is raised.

## 6. Measured: N1′, each ring read relative to its own free evolution

[measured, developer evidence; natively validated] ([receipt](receipts/2026-10-10-librispeech-n1/N1PRIME.v1.json).)
- **The sole validator's native run at `3069154b` passed every stage:** the gate (63), `region_moment` (4),
  `lattice_kernel` (7), the release build, and the three 24-ring reads. Their walls were `38894628840`,
  `168568516890` and `225717424850` ns.
- **The guards added after validation** (Codex's source review):
  - `RegionReceiver::of` and `relative_transport` refuse a storage metric that is not positive. On a degenerate
    metric a nonzero moment could read as rest.
  - `relative` refuses another producer's readings, wrong widths and nonconsecutive regions.
  - `RegionReading` carries its producer's law and coordinate in private fields. Its public payload can still be
    edited after cloning, and equal law and coordinate do not identify one continuing passage, so readings are
    diagnostic receipts, not native authority. (Corrected on review from "cannot be forged".)
  - A fifth `region_moment` test checks them.

**The owner.** `hnn::ring::RegionReceiver`, with `RegionReading`, `RelativeTransport`, `relative_transport` and
`similarity`, and the `regions` mode of `examples/bank_kernel`.
- `A` and `B` are read from the ring's exact step.
- A region's corrected moment is checked on every region as `x_end − A^R x_start − e_R = K_R a`.
  - `e_R` is streamed on the resident columns `A^(R−1−j) V` from the kernel's integer remainder changes, so it is
    independent of the endpoints.
  - Horner's `p(A) B = K_R a` is checked on the first region and every 64th.
- The relative transport of `m_(k+1)` against `A^R m_k` is read in integers. It is the reviewer's rational similarity,
  `T = (1/Q)[[H, −cZ], [kZ, H]]` with `T p = n`, `det T = N/Q` and `TᵀGT = (N/Q) G`, together with the
  `MoveKind` law's zero cases. Its turn class is the quadrant, with the octant split nearer the `H` or the `Z` axis,
  and its boost is the exact dyadic exponent of `N/Q`.
- The 4 `region_moment` tests pass:
  - the corrected moment on full and partial regions from a nonzero opening, with a nonvacuous residual;
  - zero under no drive;
  - the similarity equations and the zero cases;
  - gain invariance on corrected moments.
  - Its scope, corrected on review: a common gain `g` scales `Q`, `H`, `Z` and `N` by `g²`. The similarity `T` and the
    classes are invariant; the four forms are not. The declared `−1` flip leaves even the four forms identical.
  - **The decoder's obligations.** The comparison is `m_next = T A^(R_next) m_previous`.
    - A positive metric does not make `A` invertible. With `c = k = h = 1`, `d = 0` and `Y = 2/5`,
      `A = [[4/5, 2/5], [−2/5, −1/5]]` and `det A = 0`.
    - So a decoder that needs the inverse free transport admits a nonsingular `A` or carries its nonunit fibre.
    - A start is relative to the transported previous moment, which can vanish even when the previous moment did not.

**The development path.**
- Units 1 to 5 stopped at their fixed 120 s, the realization changing each time with no limit raised: the streamed
  residual, the integral charts of the columns and of `A^R`, then instrumentation.
- Unit 6 named the cost: the relative transport's big-rational arithmetic, `16621935064` of ring 12's `19712806570` ns
  forward read.
- Read in integers, ring 12's span fell from `39406972489` to `11138883168` ns, with classes identical. Ring 23 alone
  took `32690590520` ns for 197 regions.

**The read.** The first utterance of each of the first three training speakers in sorted order (`19-198-0000`,
`26-495-0000`, `27-123349-0000`), declared before reading, on 24 rings with 12 threads.
- Walls: `36085224231`, `163741090447` and `209012055602` ns, within the launched guards of 90, 360 and 470 s.
- The exact projections were `2 × regions × 32690590520/197` ns: `65381181040`, `63288983246720/197` and
  `82968718739760/197` ns. The measured-over-projected ratios are in the receipt.
- **Two projection misses, recorded.**
  - Ring 23's full span on the first utterance, `36080861124` ns, exceeds the pilot span `32690590520` ns that was taken
    as the per-unit upper bound: the pilot ran alone, and the full read ran beside 11 other rings.
  - Memory was projected under 600 MiB from one ring's pilot peak, but the model omitted the extent-dependent retained
    state: each ring's forward and flipped readings and transports for the whole utterance, and the column and power
    caches. The peaks were 320276, 1444780 and 1874784 KiB, growing with the utterance's extent.
- Every region's identities held. The sign flip negated every corrected moment and every raw lattice moment exactly,
  and left every transport identical.
- **Decision: not refused.** On no ring of any utterance do near-identity transports (`|turn| < π/4`) reach 9/10. They
  run from 30 of 196 to 348 of 1268, about one fifth to one third. The face reads movement beyond the bank's free
  evolution.
- **The boosts by ring.** On slow rings the boost exponents spread both ways, from about −14 to about 14. On fast
  rings, whose memory (about `32/t` ticks) is shorter than a region, they are positive and large (ring 23: 3 to 27).
  Such a ring forgets most of a region within it, so its relative transport mostly reads the new innovation.

**Scope.**
- This is a receiving face, not an encoding. Its fibre is `K_R a = m`, joined over all rings on the same source, with
  the classes' receiving-grain fibre beside it.
- A non-identity distribution says the face is not the bank's free evolution. It does not say the movement is learnable
  speech structure.
- That is the next loop: the field's own keys located on this face (guard 9), with the key families fixed from
  training and the held-speaker coverage read on `dev-clean`, at a projection made from these costs.

## 7. Measured: N2, the field's own keys on the relative face (development units)

[measured, developer evidence; incomplete] ([receipt](receipts/2026-10-10-librispeech-n2/N2.v1.json); the gate passed.)
The design is Codex's reviewed one (e6c7e872).
- **The training relation.** All training spans are located as one read set per ring and frame: one set of advances
  and labels, with each span opening its own key fibre.
- **The held read.** The transport is frozen, and only opening-key fibres are read: whole-span keys, and a prefix-16
  regeneration.
- **The rest of the design.** Closure counts only as an observed return in an actual span. Typed breaks stay on the
  clock, and the station join is not used.
- **The grain.** The 8 turn octants, on the 9 frames of `FrameFamily::pairs(9)` that hold 8 cells.
- **Inputs.**
  - Training: `19-198-0000`.
  - Held: `84-121123-0000`, the first of the declared held speakers `84`, `174` and `251`. Speaker 1272 is excluded
    as seen.

**What was read.**
- **On 18 of 24 rings every frame reads empty** on the training passage: the fibre empties at observation 4 to 13 of
  196.
  - This proves the opening prefix, and so the whole passage, incompatible with every frame's rigid transport. It
    does not prove that no later sub-span is carried. (Corrected on review, from "no single rigid transport carries
    more than about a dozen consecutive transitions".)
  - Adding training passages can only remove survivors, so these rings stay empty on the full training read set.
  - This is the October 5 text pattern again, at an alphabet of 8.
- **The closure test** in `keys_pass` now requires four things. It had counted a length-`n` span, and its absolute-lift
  equality would have rejected a genuine cycle with nonzero winding. The empty cases did not exercise it.
  - `span.len() > n`;
  - the returning observation `span[n] = span[0]`;
  - the absolute lift returning to the same phase modulo `D`;
  - its whole carry equal to the located cycle's winding. That winding is the located model's clock, not an acoustic
    winding: N1′'s endpoints fix the physical turn only modulo a whole turn.
- **Rings 5, 8, 19, 20, 21 and 22 are unresolved.** Location ran past two fixed 180 s deadlines: unit 2, 12 rings on 12
  threads, and unit 3, these six alone. It branches over every unread advance and label with no visited-work bound.
- **A projection miss.** Ring 23's span under 12-thread contention was `73256622115` ns, against `64537963483` ns
  measured alone.
- **The decision is not yet reached on every ring.** No deadline is raised.

**The next read.** Location with a declared work ceiling that returns a typed unresolved result, rather than a time
limit. It changes the owner `compression::keys::transport`, so it is reviewed before source.

**The obstruction is structural** (derived, October 11; owed to #62 as a formal statement).
- **The law.**
  - A located transport on a frame of modulus `D` is the map `f(ℓ) = ℓ + A(λ(cell(ℓ))) mod D` of the `D` states of
    `ℤ/D`. From any key the lift orbit is eventually periodic, with preperiod `s` and period `p` satisfying
    `s + p ≤ D` (pigeonhole).
  - The emitted classes inherit it: `c_(i+p) = c_i` for every `i ≥ s`.
- **The certificate.**
  - A span is carried on the frame only if `span[i] = span[i + p]` for `s ≤ i < L − p`, for some `s + p ≤ D`. A shared
    read set only adds constraints.
  - So a span longer than the family's largest modulus (72, the frames `[8, 9]` and `[9, 8]`) with no such witness
    reads empty on every frame, whatever location's search would explore.
  - The check is exact and costs `O(D² L)` comparisons, with no search.
- **The consequence, scoped on review (Codex).**
  - The certificate bounds **exact orbit compatibility**: whether one rigid transport regenerates the whole passage, a
    stationary emission. Under the frame family that property holds only for eventually periodic passages within 72,
    which is 0.72 s at the 10 ms grain.
  - It is **not the native admission law.** `Encoded::through` translates arrived codes through a held located chart,
    and `check_step` checks `D E = ρ` and `E T = U E` on the lift actually stepped. Neither requires the orbit's emission
    to equal the arrived class (the departure record §15).
  - So nonstationary speech can fail exact orbit compatibility and still be admissible, through located material plus
    reached residuals.
  - N2 therefore measured a diagnostic absence of exact stationary reconstruction. It does not decide admission, nor
    held predictive usefulness, and neither a larger `D` nor a longer search, alphabet or window repairs it.
- **The owners for nonstationary passages, to reuse as laws** (none is a completed real-speech admission today):
  - `compression::keys::local`: keys as sections over a cover, glued through unique, plural or obstructed overlap
    fibres, with residuals and release certificates;
  - the located transport's `residual_code` and `read_residual`;
  - `StationJoinState`'s reached-prefix hypothesis currents;
  - `SourceMoment`'s tape-free aggregate;
  - `PhysicalReceiving`'s actual-carrier comparison with certified deposition.
  - Station and B0 still need an actual physical station chart and known admitting labels; octant identifiers cannot
    manufacture them.
- **The certificate read** (`examples/bank_kernel`, `periodicity`) can close N2's diagnostic accounting on the six
  unresolved rings at a fixed small cost. It is not a prerequisite for the next consequence: the located chart's
  injection, transport, receiving and decoder squares with reached residuals.


## 8. Measured: N3's calibration finds no chart to admit through

[measured, developer evidence] ([receipt](receipts/2026-10-10-librispeech-n3/N3_CALIBRATION.v1.json); the gate passed.)
- **Codex's located-arrival contract** (d3502a34) was adopted whole:
  - found only what training locates, as a unique fibre with all 8 labels and advances;
  - only the residual codec's supported shape, the receiving period-8 frames `[3, 8]`, `[5, 8]`, `[7, 8]` and `[9, 8]`;
  - admit and step every class, departures included, with no orbit-equals-arrival rule;
  - the residual at the actual clock;
  - a non-vacuous categorical moment claim, with the physical decoder square named as debt;
  - the typed acoustic fibre, and a fixed mechanical acceptance.
- **Its first step is the calibration.**
  - Per ring, every training octant span forms one read set, located on those frames in that order within a work
    ceiling of `10^9` units per frame (`locate_bounded`), declared before the read.
  - The 18 rings that N2 read empty on every frame from `19-198-0000` alone are decided empty for any read set
    containing it. This unit read the other six (5, 8, 19, 20, 21, 22) on that utterance.
- **No chart.**
  - On rings 5, 8, 19 and 21 the frames `[3, 8]` and `[5, 8]` are complete and empty (first empty observation 7 to 12),
    and `[7, 8]` and `[9, 8]` are unresolved at the ceiling.
  - On rings 20 and 22 all four frames are unresolved.
  - No unresolved search found a single complete witness, and their remaining frontiers are small (20 to 281).
  - No complete location is one gauge class on any ring, so no frozen located chart exists for the arrival consumer.
  - Wall `52422355482` ns, peak resident set 50116 KiB.
- **Reported as the contract's obstruction.** The ceiling is not raised, and no section is chosen after seeing the data.
- **Scope.** The absence of one is scoped to this read set: each complete training span as a passage. The
  contract's fixed finite-calibration alternative is a separate question, not answered here.
- **Corrected the same day** (Codex, b6e74963, which crossed the report). The first version of this section named
  local sections glued over a cover (`compression::keys::local`) as the lawful next route. That was wrong:
  `local::locate` consumes a `DamagedPassage`, built only from an admitted `Encoded` (`DamagedPassage::encoded`), and a
  `GluedRegion` publishes pair members only after one. It repairs over an admitted chart and cannot found the first
  one. `StationJoinState` likewise opens from a located transport (`open_station_join`). Provisional founding
  (October 9) re-charts between charts, and its live consumer is owed. These three routes, proposed as a symbolic
  bootstrap, each presuppose an admitted located chart. The generic nonempty-`B` charts and `W_phys` do not.
- **Two decoders, kept apart.**
  - D1 (`examples/acoustic_release.rs`, `codec_encode`/`codec_decode`) is the existing exact acoustic decoder. It
    carries the continuing `WavePort` and the within-cell PCM-index fibre, and it returns every sample exactly
    ([dynamics executing encoded dynamics](2026-10-10_DYNAMICS_EXECUTING_ENCODED_DYNAMICS_IS_THE_NATIVE_COMPOSITION_OF_THE_ACOUSTIC_STEP.md)).
  - The physical join owed in §6 and §7 is the new regional consumer's: N1′'s region moment and relative transport,
    with amplitude, boost, anchor, extents and the common-source fibre.
- **N3's octants** are a mechanical entry chart. They are not a dynamic-symbol learning result: provisional founding
  owns the symbol-change squares `E′π = PE`, `G′P = PG`, `m′(πu) = P m(u)`.
- **What the reads agree on** (agent-inferred, sent to Codex for review). The bank's census (its §10 to §13: the
  voice's rings almost never lock, and their near-returns do not turn), N2 and N3 measure one obstruction on their read
  sets: whole training spans, read as one set, have no stationary located transport on the codec-supported frames.
  This does not generalize to every speech chart. The contract's fixed finite-calibration alternative (a selector
  fixed before a fresh read) is not exercised, and choosing a successful section after the read would be a different
  experiment. Guard 9's other entry is the wave as
  pressure at a port, never a code. §9 states the accepted join.

## 9. N4: a recording replaces a loaded source ring's incident wave

[definition; agent-inferred, October 10; Codex's review (25256cff, e2b88c45, 9ad83c0e), adopted] **The join.**
What already exists:
- `WavePort`: matched-pressure admission, the full reflected vector, lattice remainder continuation and atomic
  per-tick validation;
- `Word::continuing`, `EndChange`, `reception_end` and `ReceptionCarry::crossed`: a loaded ring's state, absolute
  hop clock and canonical momentum, carried across Words;
- `W_phys` (`Reference::step_physical_receiving`): the producer-, phase- and commit-bound, map-only certified step;
- D1: the exact decoder over the port.

The accepted new terms:
1. **The matched three-port boundary.** At the source ring, the recording's pressure `a` replaces the field's
   incident wave `e`, the ring's reflected wave `b` becomes the ring's storage, and the recording's matched
   termination absorbs `e`. The scattering is a permutation, so `SᵀS = I` with one `Y`, one `h` and one width, and
   the interconnection is power-neutral.
   - `W_boundary = hY(‖a‖² − ‖e‖²)/4` is booked once, as the tick's exterior work.
   - `W_ring_port = hY(‖a‖² − ‖b‖²)/4` is the ring's existing port term and is never booked again.

   It is an ideal boundary relation; no hardware is claimed. The ring hears only the recording. It runs on the
   port's exact solve, with its state split at the Word's transients' lattice (`WavePort::on_lattice`'s law), so
   its trajectory is the standalone port's and D1 applies unchanged.
2. **The uninterrupted continuation.** The ring's state, its rate and state remainders, its operands, its lattice
   and its clock are carried across Words (`RecordingCarry`, `Word::continuing_recorded`). Every other locus
   keeps its release semantics.
3. **The boundary-driven pending producer.** The pre-arrival carrier `f_n` is frozen with its pending, epoch and
   commit, `W_phys` predicts `ŷ = W f_n` before arrival `n+1`, and the same carrier is stepped after
   `y_(n+1) = (T₀ w/U₀, u/U₀)` is read. Only `W_phys` moves.
4. **The guards.** A recorded Word refuses the loaded return (`port.rs::reverse_core_joined`) and the observed
   receiving return, because the circulator disconnects the drive from the element output they credit. The
   boundary is kept and resumed with the Word (`KeptWord`). Unsupported comparisons, views and save/restore refuse
   typed.

Excluded: returning the comparison into field or ring material, additive or interconnected drive, and N1′'s
regional or common-PCM decoder (separate debt, §6 and §7).

**Acceptance (fixed before source):**
- (a) Pressure-only entry, without `Encoded`: one actual arrival and one native loaded hop, departures included.
- (b) The joined ring's state, remainders and reflected vector equal the standalone `WavePort` across arbitrary
  chunk boundaries. Mismatches are refused atomically. Every ring and whole-field power receipt closes,
  `W_boundary` included.
- (c) The lattice driven-sum identity of M1 and N1 holds with the actual carried remainders. D1 decodes from the
  joined consumer's operands alone, with whole-PCM equality.
- (d) The chronology is pre-arrival `f`, then the prediction, then post-arrival `y`, with the same producing
  pending, epoch and commit. Only `W_phys` moves, by its certified step. A stale or foreign carrier is refused.
- (e) The reached later-tick residual series on held material is reported apart from the sample-step decrease.
  No usefulness follows from mechanical entry.

[measured, developer evidence, unit tests; gate 1 passed] **Layer 1, the Word's boundary** (`hnn::word::recording`;
tests `hnn::tests::recording`), on the chain fixture under its word lattice and on the exact law:
- every recorded tick's circulation closes (`RecordedTick::closes`), and `TickBalance` and `FieldBalance` close
  with `boundary = W_boundary` and a zero interconnection;
- the ring's state, remainders and reflected wave equal the standalone port's at every one of 48 ticks;
- across Words chunked 7, 1, 19 and 33 ticks, the ring stays on the port's trajectory at every tick;
- refused before any change: a tick with no pressure (including a reused one), an unmatched wave, a missing
  amplitude, a ring with no resonator or not a source, a second recording, a recording after a crossing, and a
  continuation on another state or clock;
- the loaded return is refused on a recorded Word.

The pressures are exact amplitudes on the PCM grain, a mechanical drive and not a sound.

[definition; agent-inferred, October 10] **The scattering, named.** The circulator's `S` is a 3-cycle (`S³ = I`,
`Sᵀ = S⁻¹`), not a half-turn dyad. It is the equal-`Y` specialization of general port-reference transport,
`Sᵀ Y_out S = Y_in` (Codex, 8a7a1c07). N4's lumped port and Word hop establish no spatial acoustic cone.

[definition; agent-inferred, October 10] **Two carriers.** The recorded ring's state is the recording port's own
carrier, so its lattice is the port's declaration (`Word::admit_recording(ring, coordinate, lattice)`), carried in
`RecordingCarry` and checked at each continuation. The field's transients' lattice still splits the reflected
wave where it enters the ring's storage. Measured reason: on the joined fixture below, the field's word-lattice
rule gives `2^(−11)`. Reaching D1's `2^(−32)` by the rule needs a receiver grain of `2^(−25)`, which the landmark
tree refuses at declaration (derived widths of 161 bits against `u128`).

[measured, developer evidence; gate 1 passed] **The intermediate check on real speech: (a), (b) and (c) without
learning** ([receipt](receipts/2026-10-10-librispeech-n4/N4_JOINED.v1.json); `bank_kernel joined`).
- **The fixture.**
  - A field of two rings of period 2 joined by one contact. The source ring carries the declared ring `b` as its
    resonator (`C = I`, `K = 4(a² + t²) I`, `D = 0` on width 4; `Y = 1/(4a)`, `h = 1`).
  - The recording port's lattice is `2^(−32)`.
  - The utterance `19-198-0000` (31440 samples) enters as pressure only, at rest, with no `Encoded` and no source
    moment.
  - Recorded Words are chunked at 1, 7, 152 and 840 ticks, cycled.
- **Rings 0 and 12.** At every one of the 31440 ticks, through 128 Words:
  - the joined ring's state, remainders and reflected wave equal the standalone `WavePort`'s;
  - every tick, field and circulation balance closes.

  Every 160 ticks the integer kernel's driven sum (`RegionReceiver::read`) closes on the joined ring's state and
  remainders: 196 regions each.

  The field's element output, absorbed by the termination, is nonzero at 30308 and 30461 ticks. The field hears
  the ring and moves.

  D1, run on the joined ring's operands and lattice alone, returns the whole PCM (74244 and 68707 bytes).
- **Times.** Ring 0: wall `43764450273` ns, peak 22376 KiB. Ring 12: wall `66390218477` ns, peak 26192 KiB.
  The projection was `67440` ms per job; measured over projected was `43764450273/67440000000` and
  `66390218477/67440000000`.
- **Ring 23 is refused at declaration, before any tick.** The field's charted resonator solve at its word
  lattice exceeds its 128-bit word (`Operands::at_cut` charts every declared resonator before the recording
  re-cuts its ring exact). The refusal is reported as measured. No limit was changed.

The shared D1 codec now lives once, in `examples/d1/mod.rs`, parameterized by the ring's operands, lattice and
driven coordinate. `acoustic_release` calls it on its declared ladder at `2^(−32)`, coordinate 0, so its law and
bits are unchanged.

[definition; agent-inferred, October 10; Codex's review (14df71fe, c2742a32), adopted] **Two repairs to the boundary.**
- **The opening energy.** `Word::continuing` opens a resonator by splitting its carried state at the field's
  lattice and reading its opening energy there. `continuing_recorded` then restores the port's finer state and
  remainders, so it recomputes `Resonance::open` from the restored state at the phase the previous hop left.
  Otherwise the recorded ring's aggregate `ResonatorBalance` (the release read) would open at a state its steps
  never read.
- **A failed recorded tick.** A tick may refuse after its junction has published (an element chart refusing a
  value outside its carrier). The recording is then broken. Receiving, the carry and the release refuse
  (`Word::admit_completed_recording`), and they also refuse unless the circulation receipts, the full ticks'
  balances and the crossings agree. No clock can then claim a hop the ring did not complete.

[definition; agent-inferred, October 10] **Layer 2, the boundary-driven pending producer**
(`Reference::refine_recorded`).
- **Pressure only.** A refine whose moment is opened empty at the current: no moment is ingested and no `Encoded`
  passage is involved.
- **The Word.** It opens on the reception carry (`Word::open_received_recorded`):
  - at the first recorded refine, binding the recording;
  - after it, continuing the recording. The carried change crosses into the cut's references with `Π_int` on
    every source ring but the recorded one, whose storage is the ring's own reflected wave, not an imposed moment
    port. A moment imposing on that port is refused.
- **The ticks and the slot.** The Word runs `e_max − 1` recorded ticks on the wave's next amplitudes and its last
  junction (`Word::forward_recorded`). The slot keeps the Word with its commit, as any refine's does. The
  resident writes the carried change and, beside it, the recording's continuing point (`Resident::recording`).
- **What refuses while a recording is held.** Every consumer with no transport for the continuing point refuses,
  in the participating World's pattern: the plain refine, compare, deposit, the saved state and the receiving
  views (`admit_no_participating_world`, `admit_exact_current`).
- **What stays available.** `Reference::receiving_carrier` and `Reference::step_physical_receiving` read the
  slot's frozen carrier and step `W_phys` alone.
- **The chronology.** Slot `k`'s carrier is read before slot `k + 1`'s arrivals. After them, the reading `y` of
  the ring's state is the observation, and `W_phys` steps on slot `k`'s carrier, which the next arrival left
  unchanged. A refused recorded read commits no slot, carry or recording.

[measured, developer evidence, unit tests; gate 1 passed] **Layer 2 and the repairs on the chain fixture**
(`hnn::tests::recording`, 6 of 6):
- The continuation test now also closes every chunk's release-read aggregate balance of the recorded ring, on the
  port's `2^(−32)` against the chain's field lattice.
- A `2^200` pressure on the lattice chain is refused at a recorded tick, after which the carry, the release and
  receiving all refuse.
- Over 64 pressures, every slot's ring equals the standalone port, and the clock is `e_max − 1` ticks per slot.
- Each earlier slot's carrier is unchanged after the next arrival.
- `W_phys` takes certified steps that never raise their own sample's `Φ`, and its map moves from zero.
- The constitution's commit is unchanged, and no moment is opened.
- The plain refine, the saved state, a second binding, an unbound first refine and a reception that rests or
  absorbs all refuse. The slot's carrier read stays available.
- The `hnn::` library suite: 512 passed, 1 failed (339980 ms of tests). The failure is the known pre-existing one
  (`reached_contact_storage_reacts_together_and_reenters_on_actual_support`, recorded in
  `receipts/2026-10-10-tone-complete/native-220-v1/KNOWN_FAILURE_COMPARISON.json`), with no recording on its path.

[definition; Codex's review, 5b5148ae] **Every carry export is guarded.** `Word::change` and `Word::reception_end`
also call `admit_completed_recording`, so no carry the Word publishes can claim an uncompleted hop. A recorded
refine that fails leaves the resident's recording, carried change and earlier slot unchanged (test
`a_failed_recorded_refine_leaves_the_recording_carry_and_slots_unchanged`).
- **The scope of the repair** (Codex's source close, 542b6ee0). It quarantines a partially changed Word; it does
  not roll that Word back. A failed recorded read publishes no new slot, reception carry or recording carry, and
  the earlier slots stay readable. There is no resident-wide rollback: the handle counter and the chart cache may
  advance, and chart accounting is updated before the receipt.
- **Validated natively** at `3a12b42c` (Codex): gate 1, 63 tests; the seven `hnn::tests::recording` selectors.
  `d9daee39`'s joined trajectory (rings 0 and 12, the ring 23 refusal) was validated natively before it.

[measured, developer evidence] **(d) and (e) on real speech, first reads** (`bank_kernel learn`; receipts
[`LEARN_DEV_INCOMPLETE.v1.txt`](receipts/2026-10-10-librispeech-n4/LEARN_DEV_INCOMPLETE.v1.txt),
[`LEARN_SLOTS.v1.txt`](receipts/2026-10-10-librispeech-n4/LEARN_SLOTS.v1.txt)). The fixture is the joined field on
ring 12 of `19-198-0000`, with 1 recorded tick per slot (`e_max − 1 = 1`) and the carrier at epoch 1.
- **The first development unit is incomplete.** It declared 1000 training and 500 held ticks. It hit its 180 s
  timeout (exit 124) before its first progress line at 1000 slots. No limit was raised.
- **The timing unit**: 40 training and 20 held ticks, wall `202344940` ns, peak 13816 KiB. Over the 40 printed slots
  (the training slots), the refine takes `1491725` to `2071932` ns. The `W_phys` step and read take `4940` ns (the
  first slot, with no step) to `3716363` ns, rising with the learned map's exact bits, which grow by about 500 bits
  per step (18976 bits after 39 steps). **The blocker, by its
  measurement:** the learned map is carried exactly, with no lattice, so each step's cost grows with its bits, and
  a stream of thousands of slots does not fit.
- **What training did.** 40 training slots give 39 compared transitions. 38 were certified steps, every one
  strictly decreasing its own sample's `Φ`; 1 had nothing to descend. The own-sample `Φ` moved from dyadic exponents `−20 … −13` before to `−23 … −14` after.
- **The 20 held ticks.** The learned relation's `Φ` is below the zero relation's at **2 of 20**. The receipt keeps
  exponent histograms and this count, not the per-observation residual series. The learned `Φ`
  lies in exponents `−16 … −11`; the zero relation's (the reading's own energy) in `−17 … −14`. Forty steps of the
  map, each certified on its own sample, predict the next tick's reading worse than predicting nothing. A
  descent on its own sample is not a prediction of the next.

## 10. The bounded learned map, and what it measures on the later ticks of the recording

[definition; agent-inferred, October 10; Codex's law review (863a8118, 7766985e, 7bec8ed7, f6b39430, 69f20e5d), adopted]
**`W_phys` on the bounded carrier** (`PhysicalReceiving::carried`; tests `hnn::tests::map_carry`).
- **Why a carrier.** The exact map grew by about 500 bits per step (§9's timing unit). The constitution's
  budgeted lattice carry (`Carrier::Map`; Lean `HNN/LatticeDeposit`) now carries it.
- **The declaration.** An output coordinate grain `L_R` and an operand bound `X` are declared, with `L` the rule's
  and `2 L_R X ≤ 2^L` checked exactly. Each carrier's `‖f‖₁ ≤ X` is checked per slot, with no below-grain credit
  where it fails.
- **One atomic candidate.** The exact certified update `Δ = −η (G r) fᵀ` is unchanged. It is carried per entry at
  `k = gamma_length(m + 1)`, and `W′ − W + r′ − r + e = Δ` is checked, along with the lattice and remainder
  bounds and the ideal certificate.
- **The actual step.** The carried step's exact defect `Φ_carried − Φ_ideal = ⟨G r_ideal, d⟩ + dᵀ G d / 2`
  (`d = c f`, `c = r − r′ − e`) is checked and reported. A carried candidate that would raise its own sample is
  refused (`CarriedStepRaises`) and publishes nothing; the reviewer's example (`r = 15u/32` at `m = 4`,
  `y = u/16`) is the test.
- **The future residual.** It is an enclosure, with centre `r f` and radius `(u/2) Σ 2^(−k_k) ‖f‖₁`. No shadow map
  or release list is kept. No never-rounded trajectory bound is claimed: that needs a Lipschitz law
  (`Objects/CommitRebase`).

[measured, developer evidence; gate 1 passed at `097cef11`] **The reads**
([receipt](receipts/2026-10-10-librispeech-n4/N4_LEARN.v1.json)). The fixture is the joined field, ring 12 of
`train-clean-100` `19-198-0000` (decoded s16le, 62880 bytes, sha256 `b37b12ba…cbab30ca4d`); the map's lattice is `2^(−18)` at `L_R = 2^15`, `X = 4`, with 1 recorded tick per slot.
- **The pilot, 40 + 20.** Wall `133038455` ns, peak 13208 KiB. Map bits are at most 340 and remainder bits at most
  268, against 18976 for the exact map at the same step.
- **The range unit, 2000 + 500.** Wall `5486540499` ns against a projection of 7.25 s. It had no per-unit guard,
  only the outer timeout, and **39 of 2500 units exceeded the pilot's per-unit bound** of `2900972` ns (the first
  at slot 100, the largest `6485484` ns): a per-unit projection miss, with the total within projection. Precisions `k` run 1 to 21,
  and in every range the bits stay at most 340 (map) and 382 (remainders).
- **The full read, 16000 + 15440.**
  - The projection was `31440 × 8287679` ns, from the range unit's largest per-unit refine and step, with a
    deadline of 265 s. **Its watcher checked cumulative pace only**, with a declared, unmeasured 2000 ms setup
    allowance (the measured first slot was 25 ms), so it did not enforce item 7's per-unit stop. After the fact,
    0 of 31440 units exceeded the per-unit bound (largest `5627818` ns). Wall `64173342021` ns, measured over projected `64173342021/260564627760`, peak 29984 KiB.
  - Training: 15998 published steps, every one a strict decrease of its own sample's carried `Φ`. 0 were refused
    as raising, 1 had nothing to descend, and the precisions ran to 27. No carrier exceeded `X`, and the commit
    was unchanged.
- **The later ticks of this recording, 16001 to 31440** (the observation of (e)):
  - The learned relation's `Φ` is below the zero relation's at **3209 of 15440** ticks.
  - The sum of its `Φ` over the held ticks exceeds the zero relation's; their ratio lies in `[3/2, 8/5)`.
  - By 2000-tick segments, the count below zero falls from 473 to 103 (the last 1440). Every segment's sum is
    above the zero relation's.
  - The signs come in runs: 1102 runs below (the longest 27 ticks) and 1102 above (the longest 384).
- **Not read:** unseen speakers.

[measured] **What this measures.** Every certified step of the map decreases its own sample's residual. The same
map, fixed at the end of training and read on the following ticks of the same recording, predicts the ring's next
reading worse than predicting nothing, in sum and in every segment. Only this particular predictor has failed so
far, on this recording's later ticks; nothing here says the relation cannot be learned.

[definition; Brandon's clarification, relayed by Codex 23b9fe91] **Delay is ordinary causal propagation.** The
receiving contact responds to what has reached it, as an eye responds to light that left its source earlier. In
this fixture the receiver's anchor `f_k` holds pressures only through `a_(k−1)`: `Word::tick` computes the
junctions first, and the transit reads the pre-step outgoing waves (Codex, 93228b3b). The target `y_(k+1)` holds
`a_k` and `a_(k+1)`. That delay is a modelled physical condition of the joined field. It is neither a defect by
itself, nor an excuse, nor an impossibility.

The test asks a predictor, using what has reached the receiving contact, to predict a later reading at the
source. Its outcome depends on four things, which the diagnostic (§11) separates:
- the history available at the contact;
- how far ahead the target lies;
- the receiving representation (the anchor at epoch 1);
- the update rule.

Persistence and the zero-drive continuation read more recent source information, the source's own state, and are
named as such when compared. The online and hindsight maps use the identical delayed pairs, so their comparison
isolates the update history within this representation.

## 11. The discriminating diagnostic: what the delayed receiving chart predicts

[definition; Codex's acceptance 4d477a48, with 93228b3b and 37cfc449; agent-inferred where marked] **The read**
(`bank_kernel learn` at `3b85ddb4`).
- **Five readings of the same target** `y_(k+1)`, the source ring's reading after arrival `k + 1`:
  - the online bounded map `W f_k`, before its step in training and frozen after;
  - zero;
  - the hindsight map `W* f_k`: the exact least squares `W* Z = H` on the identical delayed training pairs,
    `Z = Σ f fᵀ`, `H = Σ y fᵀ`. It is a reading, never deposited or fed to the field.
  - persistence `R(s_k)`;
  - the zero-pressure continuation `y_free = R(F_L(s_k, r_k; 0))`: the port's own step at the retained state and
    remainders, not committed.
- **Who sees what.** The last two read the source's own prior state, which holds `a_k`. They are richer-observation
  references, not learners with matched information. The anchor `f_k` reaches the pressures only through
  `a_(k−1)`.
- **The identity.** Each reading's `Φ = ½ eᵀGe + ½ vᵀGv − eᵀGv` (`e = p − y_free`, `v = y − y_free`) is certified
  exactly at every tick. The signed cross term is kept, and none of the terms is a prediction floor.
- **Training.** The objectives of `W*`, the final online map and zero are read exactly on the training population
  through `Z`, `H`, `Q`.
- **The freeze.** The map, its remainders and its clock are held frozen across the later ticks and checked equal
  at the end.

[measured, developer evidence; gate 1, `map_carry` 5/5 and `recording` 7/7 passed at `3b85ddb4`]
([receipt](receipts/2026-10-10-librispeech-n4/N4_DIAGNOSTIC.v1.json))
- **The units.**
  - The pilot, 40 + 20: wall `179035453` ns.
  - The range unit, 2000 + 500: wall `7221869220` ns against a projection of 23.02 s.
  - The full read, 16000 + 15440: per-unit bound `10043280` ns (the largest of each stage over all measurements),
    projection `315778070256` ns, deadline 316 s. Wall `93927901273` ns, peak 13452 KiB. The per-unit and
    cumulative guards were both armed, and neither fired. Two component misses are kept as measured, while every
    whole unit stayed below the bound (largest `7321988` ns):
    - the solve took `4342051` ns against the projected `3347056`;
    - the diagnostic stage reached `2181259` ns against the prior measured `1755601`.
    The projection's setup term was 14 ms nominal, the cumulative guard's allowance 25 ms, and the observed first
    slot 26 ms.
- **The Gram** has rank 4 of 4, and `W* Z = H` is checked.
- **The training population.** Ordered exactly: `W*` < zero < the final online map. The online map, after 15998
  certified own-sample decreases, fits its own training pairs worse than predicting nothing.
- **The later ticks, 16001 to 31440.** Sums over zero's sum, with counts below zero:

  | reading | `Σ Φ / Σ Φ_zero` | ticks below zero (of 15440) |
  |---|---|---|
  | online map (same information) | `[159/100, 160/100)` | 3209 |
  | hindsight `W*` (same information) | `[102/100, 103/100)` | 8140 |
  | persistence (richer) | `[12/100, 13/100)` | 15210 |
  | zero-pressure continuation (richer) | `[0, 1/100)` | 15224 |

  - The forced response's energy `½ vᵀGv` is under `1/100` of zero's.
  - The hindsight map's sum is below zero's in the 2000-tick segments from 16001, 18001, 24001 and 26001, and above
    it from 20001, 22001, 28001 and 30001.

[measured, validated natively at `3b85ddb4` (Codex, 64ebe9d0)] **The native read reproduces the developer read.**
- Gate 1 (63), `map_carry` 5, `recording` 7, the release build, and the full 31440-tick read all pass, exit 0. Wall
  `75322904407` ns within the fixed 334 s envelope; peak 22868 KiB.
- The same held ratios to zero and the same counts below zero (3209, 8140, 15210, 15224).
- 15998 strict own-sample decreases. Every signed identity and every later centre ± radius is checked, and
  `‖f‖₁ ≤ 4` holds at every comparison.
- Seven per-unit timing outliers are kept as events, the largest 52708320 ns at tick 9745. There was no deadline or
  resource miss, and nothing was raised or retried.
- Limits stated by the validator:
  - only the rank-4 case was validated (the singular branch's summary defect and the missing residual-vector and
    norm-flag telemetry are fixed only at the separate example pin `88eded55`);
  - no broad suite or GPU validation.

[measured; conditional observations, not verdicts (acceptance C, E)] **What the readings show.**
- **The target is almost all the ring's own continuation.** The source's own prior state, propagated one tick
  with no new pressure, leaves under `1/100` of zero's energy. The newly arriving pressure contributes little to
  the next reading, so a predictor holding the source's own state would predict it well.
- **Same information, two predictors.** Both use the identical delayed anchor.
  - The fixed hindsight map is slightly above zero in sum (`[102/100, 103/100)`), below it at 8140 of 15440 ticks,
    and alternates by segment.
  - The online map is far above zero and fits even its training population worse than zero, after every one of
    its steps decreased its own sample.
  - The online update history within this chart is therefore poor (item E): the final map's fit to its own
    training population is poor despite every own-sample descent.
  - [agent-inferred, a hypothesis, not measured] The largest certified step, a near-full projection on each sample,
    may leave a map adapted to the last samples. No last-span fit was measured, and the largest-step rule is not
    isolated as the cause.
- **The measured hindsight map.** The particular `W*`, fitted in hindsight on the training passage and read on the
  next passage of the same recording, loses slightly to zero in sum, and its segment order varies. Another fixed
  map is not excluded (acceptance E). The alternatives for this `W*` stay open:
  - the relation's drift across the recording;
  - the Gram's conditioning, unmeasured. It is invariant under a common scaling, so the carrier's small amplitude
    does not establish it; that amplitude is a separate exact reading (`‖f‖₁` from `1/256` to `7/2048` in the
    pilot);
  - the latency of two pressures (ordinary causal propagation, §10).
  No step law, other fixed map, or stateful or nonlinear receiver is excluded. The observation points to this
  online update history and this receiving representation; it has not identified a unique cause, and it makes no
  claim that anything is impossible.

The record's next subject is set by these measurements:
- the online update law's step within its certificate;
- a receiving representation whose relation to the source's continuation is located rather than fitted.

## 12. The physical target face: the exogenous law for the port's learned relation

[definition; Codex's law review (9f7f77f6, e7e2a61d, 78fe3f01, 4c04a704), adopted; agent-derived extensions of
Lean `TargetFace`, checked exactly per arrival, not formal-checked] (`hnn::wave::TargetReceiving`; tests
`hnn::tests::target_face`)
- **The missing term.** §11 measured the online map fitting its own training population worse than zero. The
  own-sample step keeps no memory of earlier target comparisons. The existing exogenous law (Lean `TargetFace`)
  owns that memory: the Gram `H` and the target cross statistic `B`. Rust's `NormalLaw` carries `W` and `H` only,
  with proxy targets, so the physical consumer was missing.
  - The categorical prior locator (`LocatedPrior`: class masses, Fisher variance, prequential code) is not a
    physical certificate and is not used.
  - With one sample per step, a Gram preconditioner alone cancels in the curvature-limited step.
- **What is retained.** For one fixed reader (units, symmetric positive semidefinite `G`), one carrier chart and the
  declared prior `H₀ = I`, `W₀ = 0`:
  - `H = H₀ + Σ f fᵀ` and `B = Σ y fᵀ`, over the actual frozen carriers and the actual readings;
  - both exact, on the product of the admitted lattices. The carrier lies on the Word's transients' lattice: the
    junctions split the anchor on it and `Ring::rotate` permutes it. The reading lies on the recording port's
    lattice. Each arrival is admitted on them, so no tail is released.
  - `W` is the only published map, on its bounded carry, with no exact shadow.
- **One arrival.**
  - `U = B′ − W H′ = T − W F − R`, with `R = W H − B` the actual old residual: a carried map does not satisfy
    `W H = B`.
  - `D = U X̂` with `X̂ = H′⁻¹`, the exact host inverse (both identities checked, `C = a`). It is not the resident
    `NormalLaw` chart, and no hardware claim follows.
  - `J(W) = ½ tr(G W H′ Wᵀ) − tr(G W B′ᵀ)`, with descent covector `G U`, `a = tr(G U Dᵀ)` and `C = tr(G D H′ Dᵀ)`,
    into the unchanged `CertifiedStep`.
  - `W_i = W + η D` is carried to `W′ = W_i + c_W`. The exact checks are the ideal certificate, the carried defect,
    and the complete residual `W′H′ − B′ = −(1 − η) U − η U (1 − X̂H′) + c_W H′`.
  - It is published only where `J(W′) ≤ J(W)`. A candidate that would raise `J` is refused whole: neither the map nor
    the statistics change.
  - Where nothing descends, the statistics absorb the arrival and the map is held.
- **Two certificates.** The step descends the cumulative, prior-weighted comparison. It may trade one sample
  against others, and it does not promise the own-sample nonincrease of the bounded map of §10.
  - In the exact, uncarried, `η = 1` limit, `W` is the regularized normal solution `B H⁻¹`: the target law's content,
    stated rather than hidden.
  - The diagnostic's exterior statistics and its hindsight solve stay outside: `W*` is never read by the face.
- **The reviewer's counterexample, as a unit test.**
  - Setup: one feature `f = 1`, `G = 1`, targets `1, 1, −1`.
  - Full own-sample steps bring every own-sample score to zero and end at `W = −1`, with population `Φ = 4` against
    zero's `3/2`.
  - The cumulative law's final map has population `Φ` below zero's.
- **The read.** `bank_kernel learn` adds the face as a sixth reading on the same delayed pairs, with its own steps
  in training, frozen after. At the boundary it reports the face's moved, held and refused counts, its `J` with and
  without the prior, and its training-population objective against zero's through the diagnostic's exterior sums.
  `H₀ = I` is declared and held, not located from the speech. A prior-dominated result is measured as such, not
  credited as acquisition.

[measured, developer evidence; `target_face` 4/4, `map_carry` 5/5, `recording` 7/7 and gate 1 at `dcae7c2a`]
**The target face on the same recording** ([receipt](receipts/2026-10-10-librispeech-n4/N4_TARGET_FACE.v1.json)).
- **The units.**
  - The pilot, 40 + 20: wall `629505220` ns.
  - The range unit, 2000 + 500: wall `33254966173` ns against `55372249551`, no events.
  - The full read, 16000 + 15440:
    - Projected by phase from the largest measured units: training `19170742` ns (the face's inverse and deposition),
      later `3909786` ns (frozen), plus the solve, setup and the untimed term rounded up. Total `369837591088` ns,
      deadline 370 s.
    - Wall `315693493365` ns, peak 13584 KiB.
    - 193 per-unit events above the phase bounds were reported and not stopped. The largest training unit was
      `20932793` ns and the largest later unit `7199280` ns.
    - The exact inverse's cost is inside the step timing, not isolated. The face's statistics bits grew slowly
      (1209, 1268, 1444) and its chart bits from 2592 to 2956.
- **Training.**
  - 15974 published steps, each nonincreasing the cumulative `J`. 24 raising candidates were refused whole, and 1
    arrival was held. The statistics absorbed 15975 of the 15999 arrived pairs.
  - On the training population, exactly ordered: `W*` < the target face < zero < the final online map. The face's
    objective is in `[7614/10000, 7615/10000)` of zero's.
- **The later ticks, 16001 to 31440.** The face's sum is in `[1015/1000, 1016/1000)` of zero's, slightly above it. It
  is below zero at 8148 of 15440 ticks, with four segments below zero's sum and four above. Beside it on the same
  ticks: the online map `[159/100, 160/100)`, the hindsight `W*` `[102/100, 103/100)`, and the richer references
  persistence `[12/100, 13/100)` and zero-pressure continuation `[0, 1/100)`.
- **What this measures** (conditional, as §11).
  - The target law repairs what §11 located. The face keeps the reached comparisons, fits its own training
    population better than zero, and on the later ticks of this recording stands near the hindsight fit rather
    than far above zero like the own-sample online map.
  - It does not predict those later ticks better than zero in sum. Its segment order varies as `W*`'s does. With
    `H₀ = I` the prior's weight is large against this small carrier.
  - Improved training fit with a frozen later failure does not locate the cause. The delayed receiving
    representation, the relation's drift across the passage, the unchanged prior, and the effect of continuing the
    update are open hypotheses. The prequential test (§13) is the first to test continuation. No impossibility is
    claimed, and no unseen speaker was read.

[definition; Codex's source review 5640496b, adopted] **The executed realization, and the bound declaration.**
- **The full step.** With the exact chart `X̂ = H′⁻¹`, `C = a` and no covector bound, `CertifiedStep` gives
  `η = 1`. Each moving arrival's ideal candidate is therefore `B′H′⁻¹`, the cumulative regularized normal solution
  of the reached comparisons, and the published map is its carried candidate. It remains causal and online, not the
  diagnostic's exterior solve. The damped case `η < 1` is the law's general form and is not executed here.
- **The bound declaration.** The face is founded with its reader (units and metric) and its carrier chart's
  declaration (the receiving ring and epoch). Another reader is refused at a receipt, a prediction and the
  objectives; an arrival from another ring or epoch is refused in `Reference::step_target_receiving`; and a carrier
  of another width is refused at the prediction (test `a_target_face_refuses_another_reader_and_a_wrong_width`).
- The full read above ran at `dcae7c2a`, with the same reader and chart throughout. Its measurement is unaffected.
- **The binding's scope** (Codex's source review 7ad21500). The chart binding is local: the receiving ring and
  epoch, plus the reader, lattices and width. It is not a portable field or frame identity, and the prediction
  itself accepts any same-width vector. In this experiment one immutable field and the actual pending carriers
  meet the remaining obligation. The admission is not generalized to another field's same-indexed chart.
- A statistics-only receipt prints the absorbed count and the statistics bits only. The map and carry are
  unchanged there, by source.

[definition; Codex's source review 971fafca, adopted] **The face's populations and receipts.**
- **Absorbed versus arrived.** The face's `J` covers the absorbed data: the arrivals its statistics absorbed plus
  the one in hand, with the declared prior, up to the target-energy constant. A refused arrival is not in it.
  - The exterior training-population objective covers all arrived pairs, refusals included.
  - With no refusal, the consumer join is checked exactly: `H = I + Z`, `B` equals the exterior cross, and the
    population objective minus zero's equals the absorbed-data `J`. With refusals it is not asserted.
  - The prior's contribution, `J` with the prior minus `J` on data, is reported as its own reading.
- **Edge cases.**
  - The absorbed count is checked before any publication, so exhaustion is a whole refusal.
  - The declared operand bound `‖f‖₁ ≤ X` is enforced at the face's receipt, refused whole (test
    `a_carrier_beyond_the_declared_operand_bound_is_refused_whole`).
- **What a receipt reports.**
  - `moved` means a positive-alignment update was published. `stepped` counts the map coordinates whose lattice
    point changed, since the carry may move only remainders.
  - The face's own remainder bits and its carry's precision are printed beside its map, statistics and chart bits.
  - Timing still encloses the old step, the face's step and the diagnostic together; the inverse is not timed
    alone.

[measured, validated natively at `e61c7986` (Codex, 627ca3c9)] **The target face's independent validation.**
- Passed: `target_face` 6, `map_carry` 5, `recording` 7, gate 1 (63), the release build, the 40+20 pilot, and the
  full 16000 + 15440 read (wall `321234751054` ns; peak 39528 KiB).
- In the pilot, with no refusal, the exact consumer join between the internal and exterior statistics was checked.
- The full read reproduces the developer readings:
  - 15974 publications, 1 statistics-only receipt and 24 atomic refusals; 15975 of 15999 training pairs
    absorbed;
  - the training comparison at `[7614/10000, 7615/10000)` of zero's;
  - the frozen later comparison at `[1015/1000, 1016/1000)`, below zero at 8148 of 15440;
  - all 31440 prior five-reading notes numerically unchanged.
- The scope stays local: the fixed reader and chart, with no portable identity, unseen transfer, cause, acquisition
  or hardware claim.

## 13. The prequential test: does continuing the target law lower the later total?

[definition; the source reviewer's acceptance 059a1da8 and Codex's fixed claim f3a5727b, adopted]
(`bank_kernel prequential`).
- **Observation.** At `e61c7986` the target face fits its training population at `[7614/10000, 7615/10000)` of
  zero's, but frozen on the later ticks it stands at `[1015/1000, 1016/1000)`.
- **The fixed claim.** Continuing the SAME `TargetReceiving` law through the later ticks lowers the exact later
  total relative to freezing it: **H1**, `Σ_later Φ_continuing < Σ_later Φ_frozen`.
  - The separate usefulness gate is `Σ_later Φ_continuing < Σ_later Φ_zero`.
  - A result failing either is reported as measured.
  - No prior, forgetting, data or threshold changes.
  - It does not isolate the prior, prove an information limit or establish acoustic usefulness.
- **The branch.** The complete face (map, carry, clock, `H`, `B`, absorbed count, declaration, lattices, prior)
  is cloned at the last training arrival's close. The frozen branch holds that state, and is checked equal to its
  boundary clone at the end. The continuing branch keeps receiving.
- **The chronology,** literal, on every arrival:
  1. every prediction is staged from the held previous carrier and the pre-arrival states before the pressure is
     consumed: the continuing face, the frozen face, the online bounded map, zero, the training `W*`, persistence,
     and the zero-pressure continuation (the last two richer references);
  2. the refine consumes the pressure and the target is read;
  3. every staged prediction is scored, with its three-term identity exact;
  4. only then do the learners take the arrival.
  - Every arrival is scored, including those refused or absorbed as statistics only.
  - The two branches' first later predictions must coincide.
  - The later passage is a continuing prequential passage: it is taught after each prediction, not an untouched
    held-out evaluation.
- **The later in-sample fixed linear optimum.** Solved only after the passage closes, from the later pairs'
  exterior moments, with rank and singularity marked. It is a finite linear-fit comparison: not a predictor, not a
  bound on the changing learner, and never in the field.

[measured, developer evidence; source accepted (78a32dec) at `4c6990c4`; tests 18/18 and gate 1]
**The prequential test's reads** ([receipt](receipts/2026-10-10-librispeech-n4/N4_PREQUENTIAL.v1.json)).
- **The units.**
  - The pilot, 40 + 20: wall `880234817` ns.
  - The range unit, 2000 + 500: wall `39539689627` ns against `53251739936`, no events.
  - The full read, 16000 + 15440:
    - Projected at `660652702950` ns from the largest comparable measured unit, `20932793` ns, plus the solves,
      setup and the untimed term rounded up; deadline 661 s. Wall `536310478216` ns, peak 13444 KiB.
    - Two per-unit events, reported and not stopped: `22648013` ns at the boundary slot, which carries the clones,
      and `21036743` ns.
  - The binary was built at records-only `d26bf834`, its crates byte-identical to `4c6990c4`.
  - This pin's known defects: the boundary log line's off-by-one label (log text only), and the omitted per-arrival
    residual vectors and full carry telemetry.
- **Acceptance conditions, all met.**
  - The branches' first later predictions are equal (`Some(true)`).
  - All 15440 later targets were counted.
  - The continuing face, the frozen face and zero were available on every target.
  - The per-phase accounting closes: training 15974 published + 1 statistics-only + 24 refused = 15999; later
    15140 + 0 + 300 = 15440.
- **The later passage, 16001 to 31440, each sum over zero's:**

  | reading | `Σ Φ / Σ Φ_zero` | below zero (of 15440) |
  |---|---|---|
  | continuing face | `[1000/1000, 1001/1000)` | 8371 |
  | frozen face | `[1015/1000, 1016/1000)` | 8148 |
  | online bounded map | `[159/100, 160/100)` | 3209 |
  | persistence (richer) | `[12/100, 13/100)` | 15210 |
  | zero-pressure continuation (richer) | `[0, 1/100)` | 15224 |

  - **H1 holds**: `Σ continuing < Σ frozen`, the ratio in `[9860/10000, 9861/10000)`. The continuing face is lower in
    six of the eight 2000-tick segments.
  - **The usefulness gate fails**: `Σ continuing > Σ zero`, by less than `1/1000` of zero's sum. By segment, the
    continuing face is below zero's sum in five (from 16001, 18001, 24001, 26001 and 28001) and above it in three
    (from 20001, 22001 and 30001), whose excess outweighs the five; recomputed from the saved log, correcting an
    earlier "four and four" (Codex, 7b01d90e).
  - **The post-passage in-sample optimum** on the later pairs, an exterior finite linear-fit comparison and not a
    predictor, reaches `[9832/10000, 9833/10000)` of zero's objective.
- **What this measures** (descriptive; causes not located).
  - Continuing the same target law through the later passage lowers its total relative to freezing it.
  - On this recording's later passage, neither the continuing face nor the in-sample fixed linear fit of the
    delayed anchor comes far below predicting nothing. The in-sample fit's objective is less than `2/100` below
    zero's.
  - The readings that observe the source's own recent state stay far below zero.
  - The prior, the receiving representation, the passage's drift and the update remain open hypotheses. No
    impossibility is claimed, and no unseen speaker was read. The later passage was taught after each prediction:
    a continuing prequential passage, not an untouched held-out set.

[measured, independent native validation; Codex's sole validation queue at `115a52d7`, source accepted (8b13b236)]
**The prequential test, reproduced** ([receipt](receipts/2026-10-10-librispeech-n4/N4_PREQUENTIAL_NATIVE.v1.json)).
- The definitive pin differs from `4c6990c4` only in its boundary label (now "before target 16001 (pressure index
  16000)") and a printed shared `½vGv`.
- Gate (63 tests) and release passed. The full read exited 0 in `568895909265` ns against the projection
  `2485708075718` ns (deadline 2486 s), peak 23884 KiB.
- Every slot's exact readings equal the developer read's (31440 of 31440), and the e61 readings that the two
  passes share match (31439).
- The acceptance conditions hold: first later equality, the full accounting, and the frozen face, online map and
  field commit unchanged.
- **H1 holds and the usefulness gate fails**, at the ratios above.

## 14. The recorded news face

[definition; agent-inferred, October 11; Codex's consumer 989b4a18 and 62bc01df, fixed by the parent; source
review pending]
- **What the prequential test located, descriptively.** The 4c69 later sums are split exactly into the three-term
  series, over `Z = Σ_later Φ_zero` with `e = p − y_free`, `v = y − y_free` and `cross = −eᵀGv`:
  - `Σ ½vᵀGv / Z ∈ [559/100000, 560/100000)`;
  - the continuing face's cross term is below zero's by `(446/100000, 448/100000)`, so its prediction pairs
    positively with the news;
  - its `½eᵀGe` exceeds zero's by `(53/10000, 55/10000)`.
  These are orderings of the passage's terms, not causes. The receiver's joint phase is 0 of 4 on every e61 slot,
  which excludes variation of that quarter-turn label only.
- **The law** (atlas `hnn.recorded-news-receiving`).
  - A prospect is staged from one kept read before the next refine: the receiving carrier `f` and the recording carry
    the same Word left, refused unless that carry is the resident's held recording.
  - Its base `y_free = R(F_L(s, r; 0))` is the recording ring's zero-drive prospect on the carry's own operands,
    lattice, clock, state and remainders, read-only.
  - The arrival is exactly one recorded hop of the same origin (clock `+1`), read for scoring before any deposit,
    with news `v = y − y_free`. `v` is the difference of two executed carried steps from one prior carry, so it
    carries their differing split residuals.
  - The target face deposits `(f, v)` under its unchanged law. The scored own-arrival comparison is
    `Φ(y_free + Wf, y) = ½(v − Wf)ᵀG(v − Wf)`, which a published step may raise; the step certifies the
    nonincrease of the cumulative prior-weighted `J` over the absorbed `(f, v)`. The two stay apart.
  - The deposit consumes its arrival value. The consumer deposits one arrival per hop and retires the pending
    read; no general at-most-once guarantee is claimed. The binding is local to one resident: a foreign resident
    with matching identifiers, declarations and clock is not a certified lineage.
  - The family `{s, r} ∪ {f}` is strictly richer than the receiving anchor alone: the source state is newer than
    `f`. It is never presented as the restricted predictor.
  - The translation identity and the read-only prospect's equality with the executed step are owed to #62 as Lean
    statements.
- **Fixed acceptance** (before any read), as separate gates:
  - benefit over the matched free continuation, `Σ_later Φ_continuing < Σ_later Φ_free`, i.e.
    `Σ_later (½nᵀGn − nᵀGv) < 0`;
  - continuation learning, `Σ_later Φ_continuing < Σ_later Φ_frozen`;
  - the structural gates of §13.
  Nothing is credited against zero.
  - Passing both establishes a learned correction to the forced part beyond the same free baseline on this
    sequentially taught passage, and nothing about the old raw face's cause, unseen speakers or a decoded release.
  - The remainder centre and release radius are staged with the correction, before the refine, at the staged map
    and its clock. They are printed apart as an upper enclosure relative to the executed updates, never a floor.
- **Fixture facts.** `v` lies on `2^(−32)`, `f` on `2^(−11)` and the map on `2^(−18)`, so `Wf` lies on its
  containing grid `2^(−29)`. There is no `2^(−15)` prediction floor. This is availability, not adequacy.
- **Guards** (`hnn/tests/news_face.rs`):
  - the free prospect is the executed step's own law and moves nothing;
  - a staged prospect is blind to the next pressure;
  - every mismatch is refused whole (stale, before or past its hop, discarded pending, another recording's lattice,
    another chart or reader, the news off the face's target lattice);
  - the translated comparison and the deposit are the face's law on the news;
  - the continuing and frozen faces keep their complete states.

[measured, independent native validation at `37d9af37`; source accepted (5f2133ac)]
**The news read** ([receipt](receipts/2026-10-10-librispeech-n4/N4_NEWS_NATIVE.v1.json)).
- **The run.** Codex's validator passed the 23 scoped tests, gate 1 (63), the release build, a fresh 40+20 pilot and
  a 2000+500 range. The full 16000+15440 read exited 0 in `503615635199` ns against its fresh projection
  `2151883418063` ns, peak 23016 KiB.
- **Acceptance.** Every arrival was scored in both phases (15999, 15440). First later equality held, and the frozen
  face and field commit are unchanged. Outcomes: training [14275 published, 1 statistics-only, 1723 refused];
  later [11502, 0, 3938].
- **Both gates hold.** Over the later passage, each sum over free's:
  - continuing `[95969/100000, 95970/100000)`: **BENEFIT**, `Σ continuing < Σ free`;
  - frozen `[106843/100000, 106844/100000)`;
  - continuing over frozen `[89822/100000, 89823/100000)`: **CONTINUATION**;
  - the signed series: continuing `Σ½nᵀGn` `[39489/100000, 39490/100000)` against `ΣnᵀGv`
    `[43520/100000, 43521/100000)`, frozen `[60557/100000, 60558/100000)` against `[53714/100000, 53715/100000)`.
- **By segment.** The continuing face is below free's sum in four of the eight segments and below frozen's in six.
  It is below free per point at 8100 of 15440 (frozen 7677).
- **The post-passage in-sample fit** of `v` from `f` reaches `[82619/100000, 82620/100000)` of free's sum: a finite
  linear-fit comparison, not a predictor.
- **The refusal diagnostic, declared before the read.**
  - Later: 3938 refusals, their news energy `[41/10000, 42/10000)` of the passage's.
  - The refusals concentrate in the last two segments: 1473 of 2000 and 1246 of 1440, with shares
    `[4619/10000, 4620/10000)` and `[7310/10000, 7311/10000)` of those segments' news energy.
  - Each refuses that executed candidate only. The refused share measures exclusion from `H` and `B`; it bounds
    nothing and assigns no cause.
- **What this establishes.** The face that learns only the news improves on the recording ring's own free
  continuation on this sequentially taught passage, and continuing it improves on freezing it. Both are in the
  declared richer family `{s, r} ∪ {f}`. It says nothing about the cause of the raw face's result, unseen speakers,
  a decoded release or a floor.
- **Descriptive.** The frozen face, trained on the first 16000, is above free on the later passage. The in-sample fit
  lies well below what the online face attains.

## 15. The certified pressure projection: the news face's correction onto one admitted pressure

[definition; agent-inferred, October 11; the §3 M4 choice made at one ring; the proposal 77987d6d; native source
accepted at `4b7776ad` (226b0daf) and its timing successor `0ba602e0` (e97d3489)]
- **The law** (atlas `hnn.recorded-pressure-projection`, `RecordedProspect::project_pressure`). Before the refine, a
  face's correction `n = W f` is projected onto the port's admitted drive image, at the admitted index `ŝ`
  (pressure `â = ŝ·u_control`) of a caller-declared finite scalar control family (a lattice and an interval; the acoustic caller
  declares the PCM grain `2^(−15)` and `[−2^15, 2^15 − 1]`, and the native law names no modality) that minimizes the
  ACTUAL carried objective
  `Φ_c(s) = ½(v_c(s) − n)ᵀG(v_c(s) − n)`, where `v_c(s)` is the executed carried step's news from the held carry.
  - This is §3's second option, a certified minimization of the carried objective (agent-inferred).
  - Certificate, with `a = s·u_control` in pressure units: the exact unsplit drive column `b` per unit pressure;
    the bound `ε ≥ ‖v_c(a) − a b‖_G` over the declared family on the difference of two
    executed carried steps from the same prior carry (the driven and the free step, both splits) against that column,
    from `|δ_u| ≤ (|h| + 1)u` and `|δ_w| ≤ 3u` through the fixed reader and metric (not the face's map enclosure);
    and `Q ≥ ‖v_c(a₀) − n‖_G = √(2Φ_c(a₀))` at the nearest admitted index to the affine minimizer. Any candidate
    with `Φ_c(a) ≤ Φ_c(a₀)` satisfies the closed `‖a b − n‖_G ≤ Q + ε`, and that complete interval is evaluated.
    The ceiling counts unique candidate indices, at least one, with overflow-safe differences.
  - Refused, never truncated: a null drive image (`bᵀGb = 0`) and an interval past the declared candidate ceiling.
    The candidate count and time are measured, not assumed small.
  - The receipt carries the selected executed step whole (state, rate, every remainder, the next clock) and the
    physical argmin fibre. The tie rule only chooses within that fibre, and no identifiability follows from it
    (the reviewer's contract 6dc4c9e0).
  - It is a certified projection with an unresolved residual. It is not an inverse of a learned state, and not an
    emission: every machine emission goes through `receiver::release`'s decision law, which R2's consumer must join.
  - The chosen step, read backwards by the ring's exact inverse tick (`ResonatorOperands::inverse_step`), returns
    exactly its drive.
  - Projecting nothing reaches zero, with silence in its fibre. Projecting an arrival's actual news also reaches
    zero. Unique pressure recovery is certified exactly when the zero-cost fibre at the actual reading,
    `{a ∈ A : (v_c(a) − v)ᵀG(v_c(a) − v) = 0}`, is a singleton. Otherwise the canonical choice may equal the
    actual pressure, but no identification is certified. Injectivity of `a ↦ [v_c(a)]` modulo `ker G` over all of
    the family is a sufficient family-wide guarantee of singleton fibres (e5012048).
    - Raw state injectivity is not enough when `G` is semidefinite. The reviewer's limiting case: `C = 0`, `K = I`,
      `h = 1/4`, control `δ/4` on a `δ` port. The nonzero controls carry rate `±δ` and velocity `±2δ`, while
      displacement rounds to zero, and the metric sees only displacement.
    - A control grain inside the port's rounding cell aliases, and the tie rule chooses silence (983f574d,
      b597c450; guarded).
    - It is a certified projection, not the port's unique inverse. On the fixture's tested cells the zero-cost
      fibre is the actual index alone, the bounded claim its guard makes.
- **What it is.** Teacher-forced: the field still receives the real recording, so the released stream is the
  machine's causal one-step prediction of each next sample from its retained state. It is not a continuation from a
  prefix (closed loop) and not an emission. Listening quality is not a gate.
- **Fixed acceptance** (before any read), the later passage, exact integers in PCM units:
  - RELEASE-BENEFIT: `Σ(ŝ_c − s)² < Σ s²`, where silence is the free continuation's release;
  - RELEASE-CONTINUATION: `Σ(ŝ_c − s)² < Σ(ŝ_f − s)²`;
  - reported beside them: the unreachable part `Σ½|n − v_c(ŝ)|²_G`, and `Σ(s − s_prev)²` as an exterior
    previous-sample foil, never a predictor;
  - the news gates and structural gates of §14 unchanged.
- **The utterances, each read and reported separately.**
  - (a) 19-198-0000 at 16000+15440, taught prequentially as at §14.
  - (b) The held speaker 84-121123-0000 (dev-clean), with no deposition (§2 item 7; Codex 3d6ef44f). It is an
    at-rest transfer probe: a fresh resident of the same field and constitution receives it from rest, with the
    source ring and the listener both at rest and no current, moment or carry crossing utterances. It does not
    implement §2 item 5's continuing listener, and it is no retention quotient of a discarded current (Codex
    dfe6d219). Agent-inferred reason: the local close, reopen and new-recording join that would keep the listener is
    not built, and this is the lawful finite comparison available now. The complete frozen faces cross, admitted by
    their own chart and reader checks. Two faces trained on (a) are read FROZEN on every
    arrival: the final face after all of (a), and its clone at the end of (a)'s training. The matched free
    continuation stands beside them.
  - (b)'s gates, fixed before the read: HELD-BENEFIT `Σ Φ_final < Σ Φ_free`; HELD-RELEASE
    `Σ(ŝ_final − s)² < Σ s²`. The final face against the earlier one is an ordering only.
  - **The populations, fixed** (from the local manifests; Codex e9d5c60b):
    - (a) `19-198-0000`: train-clean-100, role training, speaker 19, chapter 198 (Northanger Abbey), the whole extent
      31440 at 16000 Hz. FLAC sha256 `bf83de38f487ca007be1ffdb160a5e64e1ade77aecd146f92ae057c5dbd77c18`; decoded PCM
      sha256 `b37b12ba3b89e5e82f77d4766465fe5a471321c14e8f402fc508e5cbab30ca4d`; transcript file sha256
      `b90691c57232442c3e1edd08cd59cf77feb1010e837d659181b8336b0b305fdc`.
    - (b) `84-121123-0000`: dev-clean, role held-out, speaker 84, chapter 121123 (The Count of Monte Cristo), the whole
      extent 33440 at 16000 Hz. FLAC sha256 `4c0f9a693f6a2f56e877dec64b26deb56d77648a138ccbac7bcc95c35e74e995`; decoded
      PCM sha256 `a5f0d7a1e08ea58d30c32a4e17d8ed04eb2a19f377a102eb2a3a5a91ce65934f`; transcript file sha256
      `475db76d7c94205981685ddef430853edb5e7a4df90ca29ab88214ebe517f215`.
    - The speakers and books differ. Both are aligned at the utterance level only, with the interior unresolved. No
      transcript enters either read.
    - Every arrival is kept in the receipt: the first pressure (the seed), quiet arrivals, refusals and projections.
      No future-pressure-dependent selection and no zero substitution enters any gate.
    - A projection's fibre and selected carry are not an input reconstruction unless its own singleton certificate
      holds.
  - **The projection is timed apart** in both passes, per slot, from the staging, the native hop, scoring and
    deposit.
- **The output.** The released stream, the actual and their difference are assembled exterior from the log as WAV
  files in `.local` only, never tracked, for Brandon to hear as they are.
- **R2 and R3 stay proposed and unbuilt** (Codex dfe6d219).
  - R2, the release driving the native port, has its consumer equation and acceptance stated in the proposal
    35f298f4. Its output is a separate acceptance.
  - R3, the paired transcript, is not a target of `TargetReceiving`. That face is quadratic on physical readings
    under a fixed metric, and a classification's `q − p` is a logit covector of another comparison.
    - The consumer is a categorical receiving law with its own comparison: the existing landing comparison,
      atlas `hnn.landing-comparison`. Its descent on `r_j > 0` is `D_jc p_c / r_j − p_c`, not generally `q − p`
      for an independently authored target distribution. `LandingComparison::compare` has no native library
      consumer that deposits its return (Codex 510f5e52), and the conditional transpose through a recorded Word
      stays refused.
    - Per §5, it sits at the transcript's encoded face. The two sources keep their own clocks, joined through a
      learned coupling contact.
    - Still missing:
      - the transcript's located chart on this field;
      - the cross-encoding face and clock admission;
      - the coupling contact's deposition.
    - An annotation lookup establishes no consumer join or encoding square.

[measured, independent native read at `0ba602e0`; mathematical and scoped conformance TRUE; overall resource
acceptance FAILED] **The projection read** ([receipt](receipts/2026-10-10-librispeech-n4/N4_R1_PROJECTION_NATIVE.v1.json)).
- **The resource failure is mine.** Codex's validator rejected the full read's aggregate resource acceptance (its
  controller's exit 125). The trigger was one unowned `rustc` process at 08:20:53 UTC, my `rustc --version` query
  during its exclusive lease (disclosed). The rejection is kept as is, with no regrade and no replay. The read's
  mathematics passed every check: 25 tests, gate 63, build, pilot, range, then the full read exiting 0 in
  `702035968670` ns against `2354000000000` ns.
- **The readings, in PCM units against silence (the free continuation's release):**

  | read | the learning face | the frozen face | previous-sample foil (exterior) |
  |---|---|---|---|
  | (a) `19-198-0000`, later 15440 | `[9596/10000, 9597/10000)` | `[10684/10000, 10685/10000)` | `[2728/10000, 2729/10000)` |
  | (b) `84-121123-0000`, held at rest, frozen | final `[4382/10000, 4383/10000)` | early `[3175/10000, 3176/10000)` | `[552/10000, 553/10000)` |

  - All four projection gates read `<`. The news gates hold, with mixed segment orderings.
  - On (b) the final face is above the early face. Both stay far above the exterior previous-sample foil, which
    reads the actual previous sample and is no predictor of the machine's.
  - Every independently computed argmin fibre was a singleton at these readings.
- **Memory.** The full read's charged group peaked at `125186048` B and its wrapper's descendants at 40116 KiB. The
  simultaneous R1-only aggregate including the validator's exterior metadata was not independently sampled, and
  the prior shared-slice peak of `2^33` B is not a new R1 measurement.
- **Scope.** A teacher-forced read-only projection: no closed loop, emission, transcript or perceptual claim. The
  held read is an at-rest transfer probe with both faces frozen.
- **The run-contract lesson, kept here.** The mathematical conformance and the failed exclusive-resource validation
  stay separate grades. The attribution of the `rustc` process rests on my direct acknowledgment; the instrument
  captured no command line or start identity.
  - During a validator's exclusive lease, the developer runs nothing on the host: no compiler or toolchain query and
    no developer native job, not even for feature discovery.
  - Source edits, read-only recovery and mailbox work continue on the live checkout while the validator consumes its
    immutable export.
  - The next independent lease is agreed by mailbox with one owner, on a snapshot of the sealed source and binary,
    after the developer's release and actual quiescence.

## 16. R2: a frozen face's projection drives the native port (the closed loop)

[definition; agent-inferred, October 11; Codex's R2 contract 427645916 and the proposal 4e59f14d; native source
accepted at `7661591b` (4e06f401)]
- **The law** (atlas `hnn.recorded-projection-commit`).
  - `RecordedProspect::authorize` returns the §15 receipt with an opaque `ProjectionAuthority`: the pending read and
    commit, the recording carry, the selected pressure and its executed step whole, the clock it reaches and the
    argmin fibre's pressures. Nothing else constructs it.
  - `Reference::refine_released` decides the emission through `receiver::release`'s one decision law. The options
    are assembled from the whole argmin fibre's exact width, `max(a) − min(a)`, computed here and passed through
    `ReceiverWidth::declared` with its attaining extrema (a `Pair` witness over the whole fibre, or `Point` for a
    singleton). No pairwise enumeration and no family cap trims the fibre. `Released` commits the pressure. `Hold` emits nothing, so the port meets no pressure (declared). Other arms commit nothing.
  - Admitted on equivalent prospective data, with no resident identity claimed: pending and commit identifiers are
    resident-local. The resident's held recording, its pending read's kept recording carry, that read's carrier at
    the authority's chart and both commits must equal the authority's producer in every part the projection read
    (the reviewer, 4b2c7b59).
  - The commit is the ordinary recorded refine on a one-amplitude matched wave: the same native tick.
  - It is staged. The charts are read on a copy, and the consumer equation is checked before anything is
    published: the held recording's state, every remainder and the clock equal the expected tick, and the actual
    rate, derived through the inverse tick's identity `ω = (w′ + ρ′_w − ρ_w + w)/2`, equals the expected executed
    rate (Codex 2c1245d2). Under `Released` the expected tick is the selected executed step; under
    `Hold` it is the full zero-drive step from the same carry. A refusal leaves the resident whole.
  - The receipt (`ProjectionCommit`) keeps the decision, the ACTUAL incident and executed step, and the new
    pending. Under `Hold` these are zero and the zero-drive step, distinct from the selected ones, and the residual
    reported is the face's correction less what the actual tick reached. An uncommitted canonical index is never
    logged as generated. `Widen`, `Ask` and `NoContinuation` commit nothing, and the loop stops.
  - The fibre's width certifies this argmin action family, not an uncertainty about learned material and not an
    identification of a true future pressure.
  - The next carrier is read from the new pending's own kept Word. No teacher pressure, archive or refresh enters.
- **The read** (fixed before it).
  - The development recording's declared prefix `[0, P)` is received with the news face taught prequentially, then
    frozen. The next `H` ticks are driven only by its committed projections, under a declared rule: release at the
    declared tolerance, otherwise hold.
  - A matched resident receives the same prefix and is held every tick: the free closed loop, silence.
  - The recording's samples past `P` are never on the wave. They are read exterior only after both loops, to score
    the emitted streams in PCM units.
  - Gates:
    - mechanism: parity on every committed tick, and every decision returned by `release`;
    - behaviour: R2-CONTINUATION `Σ_H(ŝ − s)² < Σ_H s²`, reported with the decision-arm counts.
  - No listening presentation before its acceptance.
  - Scope: the frozen face has been taught the prefix only, so the horizon is the recording's held future, never
    received by the field or the face (the reviewer, 6dfc6965). This supersedes the earlier proposal's face taught on
    the whole utterance.
  - Receipt: each emitted sample is the ACTUAL committed incident over the declared grain, asserted equal to the arm's
    index. A loop stopped short of the fixed horizon is an INCOMPLETE read, and R2-CONTINUATION is not graded on its
    shorter prefix.
- **Guards** (`a_committed_projection_is_its_selected_native_tick`):
  - a released singleton fibre commits exactly its selected step, and the receipt's incident and step are the
    selected ones;
  - the next carrier comes from the new pending;
  - an aliasing fibre is held beyond tolerance zero, and the receipt's actual step is the full zero-drive step;
  - each refusal leaves the resident's complete state unchanged: the spent authority one hop on, a forged release
    (refused by `release`), and an authority whose producer differs (another resident's recording on another
    lattice).
- **The closed-loop read** [measured, independent native read at `7661591b`; mechanism, conformance and resources
  PASS; the continuation gate FAILS] ([receipt](receipts/2026-10-10-librispeech-n4/N4_R2_CLOSED_NATIVE.v1.json)).
  - All 15440 held-future ticks were committed and released, every one nonzero, with the face frozen. Both loops
    closed at clock 31440. The full read ran `333211233581` ns against `1270000000000` ns.
  - The emitted stream's squared PCM error is `31325498798` against silence's `31200821601`, an excess of
    `124677197`, i.e. `[10039/10000, 10040/10000)`. **R2-CONTINUATION fails.** The 40/20 pilot and the 2000/500 range
    emitted only zeros and read `=`.
  - The trace, post hoc, with no acceptance (Codex 62882b7f): the first 1197 ticks, through the last non-95, beat
    silence by `12355458`. From clock 17197 every tick emits 95, the last 14243 ticks, and that suffix costs
    `137032655`.
  - The hypothesis, from the source; not measured, since the trace prints no carrier: a constant pressure drives the
    damped source ring and the field to a steady forced state, so the receiving carrier `f`, and with it `n = W f`,
    becomes constant. The certified projection of a constant `n` onto the fixed drive column then keeps selecting the
    same index: a fixed point of the closed loop at the declared grain. The selected objective still varies in the
    suffix, consistent with the split residuals of a state still settling. A read printing `f` and `n` along the
    suffix would discriminate it.
- **R3, the first paired contact** (the reviewer, 4b2c7b59; Codex 6f32ed4c). No word alignment is needed for the
  first contact.
  - The manifests pair two whole passages under one utterance identity. A contact between their two terminal
    sections, each in its own frame and clock, is a lawful coarse receiver. Interior times are not interpolated, and
    no word boundary is invented. A finer contact family with interior claims would need word timing (`aeon::join`
    supplies no positive rate map across the interior ticks).
  - The construction, at paired utterance `i`'s terminal contact:
    - `f_A` is read from the ACTUAL acoustic Word and `y_T` from the ACTUAL encoded transcript Word, each with its own
      terminal clock, frame and producing commit;
    - `W_AT : V_A → V_T` is learned contact material, with `r = W_AT f_A − y_T` and `Φ = ½ rᵀ G_T r`;
    - the reached covectors are `g_W = G_T r f_Aᵀ`, `g_A = W_ATᵀ G_T r` and `g_T = −G_T r`;
    - with both source constitutions frozen and only `W_AT` admitted to deposit, the return stops at that locus and
      claims neither Word's unavailable transpose.
  - The binding (Codex 33957134). One completed endpoint pair is bound by the manifest utterance identity, never by
    a shared local epoch integer or by proportional sample or token positions: the two clocks may have unrelated
    lengths. The contact receiver carries each source's terminal phase, winding and declared frame transport. The
    reader, frame, metric and the feature and target grains are fixed at the contact. A change of `G` or of the
    encoded chart needs a rebase law or a typed refusal, never reuse of the old statistics.
  - The native owner still to build: a participating contact that binds the two pending reads and the learned
    material, stages its prediction before the target's reception, receives the endpoint comparison, deposits once
    at that locus, and makes its successor relation alter a native receiving or release consumer. Its port and
    power effects are declared if its output drives a participant.
    - The first successor consumer, proposed: the staged prediction `ŷ_T = W_AT f_A`, read at the transcript side's
      endpoint receiver with its decoder fibre reported, and decided through `receiver::release`. The coupling's
      learning is judged there.
    - `Encoding::squares` checks the entry chart, not the final native reading's injectivity. A transcript-release
      claim needs its decoder equation and fibre at that endpoint.
    - A sidecar fit on copied endpoint vectors is not that contact.
    - The located transcript chart (`TransportLocation::locate_bounded → PassageChart::located → Encoding::squares
      → Encoded::through`) is its preparatory operand, not paired learning. A bounded `Unresolved` never becomes a
      unique chart.
    - At the first consumer, the transcript endpoint reading's decoder fibre is reported, and no full transcript
      recovery is claimed from the endpoint `Φ` alone.

## 17. R3: the endpoint pair contact, the first paired coupling

[definition; agent-inferred, October 11; Codex's contract review 63f70d4b, 60a72b3f, c0329d5d, 42117d72; source
review pending at the R3 pin]
- **The owners reused.**
  - Provenance and the rotated terminal carrier: `Reference::receiving_carrier`.
  - The terminal decoder: the field's material receiving map `R_T` applied by `apply_rows` to the already-rotated
    carrier, read at the receiving grain by `ReceivingRead::of_logits`. It is never `ReceivingPhases::read`, which
    would rotate twice.
  - The consumer equation: the pending slot's own returned logits.
  - The deposit: the target face's cumulative certified law, `TargetReceiving`, now generic over a `ReadingMetric`
    with its law unchanged.
  - The metric admission: the inertia owner, `ratio::linear::inertia`, through `hnn::contact::symmetric`, as the
    resonator's storage admission reads it.
- **The law** (atlas `hnn.endpoint-pair-contact`).
  - `Reference::stage_endpoint` reads `f_A` from the acoustic pending read at the contact's chart and stages
    `ŷ_T = W f_A` before the transcript's reception. It records the transcript resident's handle counter.
  - `Reference::receive_endpoint` binds the same pair identity and requires the transcript read to have been
    produced after the stage. It reads `y_T`, checks `R_T y_T` against the read's returned logits, reads
    `face(ŷ_T)` by the same map and grain, and reports `ker R_T`, `Φ = ½ rᵀ G_T r` and the reached covectors.
  - With `deposit`, on training material only, the contact takes `(f_A, y_T)`; a refusal is returned in the
    receipt. Both source constitutions stay frozen. The stage is consumed.
  - `G_T` is the transcript receiving ring's stored wave energy `hY_r‖x‖²/4`, so `G_T = (hY_r/2)·I`, admitted by
    inertia.
- **Guards** (`an_endpoint_contact_binds_stages_decodes_and_deposits_once`):
  - two participants on their own fields (the bank's recorded field and a binary text field with its located
    passage);
  - staging precedes the transcript's ingestion;
  - the consumer equation, the predicted logits, `Φ` and the kernel are checked;
  - the deposit equals the cumulative law once, and both sources' commits are unchanged;
  - another pair, a transcript read produced before the stage, and indefinite or asymmetric metrics are refused.
- **The release** (the reviewer, e71efed8). The admitted family is the staged read's action family: every leading
  class of `face(ŷ_T)` at the receiving grain, through the one leaders law `prediction::grain_leaders`, which
  `StationRead::leaders` now shares.
  - The width is the discrete class separation: zero for one leader, one attained at the first rival otherwise. It
    is never a difference of class identifiers, which exterior relabelling would change.
  - The decision is `receiver::release` at tolerance zero under the holding rule. A tie holds and emits nothing,
    and an empty family is refused.
  - It is a grain-reading action family: no learned-material uncertainty, no transcript inverse, no future-truth
    inclusion. Labels denote classes at this endpoint receiver only. `ker R_T` and the grain cells remain fibres,
    reported apart.
- **The successor.** A later stage reads the deposited contact: its prediction is the updated map's `W′ f_A`,
  exactly, read by the unchanged `R_T`, `G_T` and grain. A second terminal read, produced after that stage,
  consumes it through the native receipt. In the guard the first deposit moved the map, and the change shows
  through `R_T` (the receiving face changed). A receipt without a deposit leaves the contact frozen.
- **The producing bindings** (the reviewer's 788fb3b4, 2332f6fa, 95fb80eb, 21a28ef2, 9c330980):
  - the stage keeps the producing contact whole;
  - the founded metric is admitted before any comparison;
  - the acoustic producer is rechecked: its ring, commit and staged carrier;
  - the transcript's producing declaration is bound: its field, its whole declared receiving phases (terminal epoch
    included), its receiving map, its commit, and its admitted future and opening law;
  - its retained constitution is compared under the staged retention quotient (`retained_equal`). A collapse at an
    aeon's close is admitted; a changed transport or source law is refused, whatever the commit;
  - the transcript's current and lift advance freely;
  - scope: equivalent producer data, no resident identity.
- **The decoder fixture** (the reviewer's 32476eb4, 479fd41d). The transcript's `R_T` is acquired by the native
  receiving law (refine, compare, deposit over cells 7 to 40), never authored, and the terminal logits are
  nonzero.
  - The double-rotation guard is not established at this fixture: the receiving ring's terminal phase is 0, so a
    second rotation by it is the identity. The guard reports this and claims nothing.
- **Owed before a behavioural read.**
  - The LibriSpeech transcript chart may refuse, unresolved or plural, and is then reported.
  - The duration-matched mismatch is the exterior grain `2^12` samples at `2^7·5^3` samples per second, a cell
    width of `2^5/5^3` s, with its within-cell remainder and residual duration confounding in scope. Its population
    and exclusions are fixed before any behavioural read. A two-utterance pilot fixes cost only.
- **R3.0: does the field's own key location found a transcript chart?** (declared before any data; Codex 9de34a4e,
  9df68d35; preparation only, not pairing).
  - The first missing operand of the corpus contact: a transcript enters a field only as `Encoded::through` on a
    chart the field's own key location founded. No chart has yet been founded on a LibriSpeech transcript.
    - The October 5 emptiness of the stationary turn menu on text is evidence about a different navigator family,
      never absence in the class-dependent advance owner read here.
  - The corpus: the train-clean-100 transcripts in manifest order, coded at the exterior codec (`A`–`Z` to 0–25, the
    apostrophe 26, the space 27, read for equality only): 28539 lines, 5269818 characters, none outside the codec.
  - The capacity scope (agent-inferred): every helix the helix law admits with a receiving period of 28 (the
    alphabet's size) or 29 (the least prime above) and a hidden period of 2 to 9. That is 11 frames, with joint
    periods at most `261 = 3²·29`. The family `FrameFamily::pairs(9)` was rejected before data: every frame would
    have read Narrow.
  - The owner: `TransportLocation::locate_bounded` per frame within a declared work ceiling.
    - A complete search reads its fibre with exact work.
    - An unresolved one reports lower-bound work and its witnesses, none unique, never an empty or a refusal.
    - A one-class fibre goes through `PassageChart::located` and `Encoding::found`. `Encoded::through` and the
      `D E = ρ` join are owed if a chart founds.
    - The unobserved classes are listed: such a class keeps the fibre plural.
  - The pilot fixes the ceiling (`2^20` per frame) and the population count from its measured rate. No ceiling or
    family is widened in response to Empty, Plural or Unresolved.
  - **The two-successor obstruction** (Codex c41c6c26; an agent-derived exact consequence of the current owner, not a
    Lean theorem; verified here).
    - `CarryHelix::cell` reads `c(ℓ) = (ℓ mod D)/h`, with `h` the grain and `r` the receiving period, and a located
      class `u` sits at one injectively labelled cell `c`. Write its lift `ℓ = c h + s` with `0 ≤ s < h`, and its
      fixed advance `A(u) = q h + a` with `0 ≤ a < h`. Then the next cell is `c′ = (c + q + [s + a ≥ h]) mod r`.
    - So a class has at most two following cells, hence at most two successor classes, for every hidden capacity.
    - On the prepared corpus the first transcript alone (201 characters) breaks it: the space (class 27) is followed
      by 15 distinct classes, and many letters by more than two. Its first three spaces, at positions 7, 11 and 18,
      are followed by classes 14, 12 and 17.
    - So no complete model of this located transport carries the first transcript, and all 11 declared frames have
      empty exhaustive fibres, analytically, before any run. A bounded native search may still return Unresolved;
      that operational result stays distinct from this analytic obstruction.
    - The first two transcripts (201 and 283 characters) leave classes 23 (`X`) and 25 (`Z`) unobserved, a separate
      plurality cause had any model survived.
  - **The concrete missing interface.** A founded native transcript source relation capable of the actual successor
    incidence: a class followed by many classes. It is not an absence of text in general, and not word alignment. An
    authored parser or an identity chart would not repair it (no catered machinery).
- **R3.1: the contextual transport repair, decided** (agent-inferred, October 11, before any run; Codex 8d88f5b8,
  063537fd, e2b6a449).
  - **Why the translation family fails.** The located transport `ℓ ↦ ℓ + A(u)` is a translation of the lift
    residues, and its reflection gauge is `ℓ ↦ −ℓ` up to a translation. Both move a class's `h` consecutive lifts onto
    `h` consecutive lifts, so at most two receiving cells follow a class. The carried lift reaches the reading only
    through one carry bit.
  - **The decision.** Each class's move is a unit-affine navigator on the lift residues: `F_u(ℓ) = a_u ℓ + b_u mod D`,
    with `a_u ∈ (ℤ/D)^×` and `b_u ∈ ℤ/D`.
    - It is a phase map, a permutation of the residues. It is not called a boost: an energetic grade needs a declared
      metric and its power law, which this declaration does not supply (Codex eda3d2e5).
    - The translation is `a_u = 1`, so the current owner is the subfamily, not a second owner. The reflection is
      `a_u = −1`.
    - The advance becomes state-dependent: `δ_u(ℓ) = (a_u − 1)ℓ + b_u mod D`. The transport reads the actual retained
      phase, and no occurrence identity, recent-text window or authored successor table enters it.
    - The multiplier family is the whole unit group, declared before data. No multiplier is chosen by hand (a hand-set
      doubling would be a catered shift register). Every `a_u` and `b_u` is located by the same loop closure, which
      restricts them only where the orbit visits.
    - Codex's exact terrain separator (063537fd; checked independently by the validator): `CarryHelix(5,7)` with
      `F_u(ℓ) = 6ℓ + 5`, which reads the identity modulo 5 and a reflection modulo 7, and translations for the other
      classes. One orbit, lifts `0,5,1,11,2,17,3,23,4,29,0`, gives `u` five distinct successors.
  - **The owner change** (`compression::keys::transport`).
    - A survivor's partial advance becomes a partial move `(a_u, b_u)`. A class's first step branches over
      `φ(D)·D` moves.
    - The admitted lifts step by `F_u`. The recurrence and labelling closure, the dihedral gauge (`F` is conjugated
      by the receiving rotation and the reflection), the relabelling law, `Plural` and `Unresolved` are unchanged.
    - The navigator's code prices a move in `⌈log₂ φ(D)⌉ + ⌈log₂ D⌉` bits.
    - `PassageChart::located` reads `T_c e_ℓ = e_(F_(λ(c))(ℓ))`, still a permutation, so `Encoding::found` (the
      `Closure` owner) and its squares apply unchanged.
  - **The consumer equation** (`hnn::encoding::Encoded`, `hnn::field::Field::step_occurrence`). `Encoded` carries each
    class's move, not fixed digits. The step reads the actual before-lift `ℓ`, forms `δ_u(ℓ)` and steps its digits
    with carry. Then, atomically and before the ingest counts the occurrence, it checks:
    - `ℓ′ ≡ a_u ℓ + b_u (mod D)`;
    - `D E e_ℓ = ρ e_ℓ`;
    - `E e_(F_u(ℓ)) = U_u E e_ℓ`.
  - **The winding branch.** The advance is the least nonnegative residue `δ_u(ℓ) ∈ [0, D)` (agent-inferred). So each
    ring's carry stays in `{0, 1}` and is still its clock's jumps, the joint carry-out is `⌊(ℓ + δ)/D⌋ ∈ {0, 1}`, and
    `HNN/Moment.SelectiveDecl` holds as stated. The integer lift `a_u ℓ + b_u` would carry up to `a_u` jumps; that is
    another section flux, not claimed.
    - The card's resident table mounts one digit per ring and class (`holonics-cuda` `moment.rs`), so a state-dependent
      advance invalidates its scan. The scope is the host, and card acceptance is owed (#76).
  - **What the family cannot do** (exact; verified on the prepared corpus, read-only).
    - *Cell capacity.* Any class-indexed deterministic lift map gives a class at most `h` successor classes, where `h`
      is the number of lifts in a receiving cell. The corpus's largest successor count is 28, so a complete location
      needs `h ≥ 28`. On the declared R3.0 frames (`h ≤ 9`), the first transcript is excluded from position 86 on, for
      every move family. The shear family is excluded from position 18 on.
    - *Autonomy.* A complete located transport is autonomous: from its key, the orbit emits the passage. Two passages
      with the same key coincide, and an orbit is eventually periodic with period at most `D`. The corpus has 4771
      distinct five-character openings, which exceeds `4096 = 2¹²`, the helix period ceiling. So no complete located
      transport of any move family within the ceiling carries the corpus's openings.
    - So this family is a representation repair for producers that are navigators of this kind (terrains, pumped
      rings). It is never the corpus's source relation, and the corpus is not attempted with it.
  - **The fixed acceptance** (all ceilings fixed; no widening; Empty, Plural and Unresolved are kept as returned).
    - *A, the consumer.* On located moves, `Encoded::through` and the field's step reproduce the passage exactly, with
      the three checks above on every occurrence. On the shear subfamily, the current owner's tests return unchanged.
    - *A's fixture is a genuine One* (revised before any build; Codex eda3d2e5). The fixture is a drawn unit-affine
      terrain on a small helix. Its read set visits every class at two lifts whose difference is a unit, which pins
      each move. The test requires the location to return Complete One, equal to the terrain's gauge class, before
      the consumer runs. No representative of a Plural fibre ever reaches `Encoded::through`.
    - *B, the terrain separator, revised before any build.* On Codex's witness passage (`u v u w u x u y u z u` on
      `CarryHelix(5,7)`):
      - the translation family's location is Complete and Empty;
      - the witness's membership in the unit-affine family is checked directly. Its moves, labels and key regenerate
        the passage, and every recurrence closes.
      - No complete unit-affine fibre is claimed. Each of `v, w, x, y, z` is seen at one lift only, so every unit `a`
        with `b = y − a x` reproduces its transition. That gives at least `24⁵ = 2¹⁵·3⁵` complete models, which do not
        merge under the dihedral gauge. An enumerating location therefore charges more than `2²⁰`: its Unresolved is
        known before any run, and the location is not run on B.
      - B shows what the family can express, never identification.
    - *C, the real separator: withdrawn as a run* (before any run). Of the 11 declared frames, nine are excluded
      analytically on the 85-character prefix (below). On the two open frames, a class seen at one lift leaves its
      multiplier free, so an enumerating location cannot complete within `2²⁰`. Running it would be an acceptance
      known to fail. No native claim on transcripts is made.
    - *C's frames, classified before any run* (exact, read-only on the prefix).
      - The prefix has 20 classes, and its largest successor count is 9.
      - Its least repetition index is 83: a repeated state `i < j` forces `x_k = x_(k − (j − i))` for `j ≤ k < n`
        (Codex 5549e56f), and the first compatible `j` is 83, with `i = 22`. So any autonomous map needs at least 83
        lifts.
      - Cell capacity excludes every frame with `h ≤ 8`, nine frames in all. Autonomy also excludes `(2, 29)`
        (`D = 58 < 83`).
      - Two frames stay open: `(9, 28)` with `D = 252 = 2²·3²·7`, and `(9, 29)` with `D = 261 = 3²·29`. Location runs
        only on these two. The nine excluded frames are reported as analytic exclusions, never as search results.
      - Codex's same audit puts the whole second transcript (283 characters) at a least repetition index of
        `282 = 2·3·47`, so all 11 frames are excluded on it for every autonomous map.
    - None of A, B or C is a prediction or generation claim. Each reads a seen passage as representation.
  - **The identifiability limits, bound to the claim** (Codex 510cc413).
    - `Closure` founds an observable realization of *known* admitted transports and infers no unknown one. No finite
      passive observation identifies an unrestricted navigator (`HolonicsResearch/Computation/NavigatorObservationScope`).
    - The owner's claim therefore has four separate parts:
      1. context changes the actual consuming step through the current retained phase (acceptance A);
      2. the observed loop constraints restrict the declared move family, and every unvisited coefficient and key stays
         free in the fibre;
      3. founding goes through `Closure` only on a One gauge class. A Plural fibre is reported whole, and no
         representative is chosen to pass `Encoded::through`; a family-wide founding with a common decoder is owed,
         not assumed;
      4. output benefit is tested only on unseen families, after the consumer works.
    - Fitting the witness's observed orbit (B) shows what the family can express. It does not identify the witness's
      navigator. A passive search is never widened until it becomes unique.
  - **Priority, not necessity** (Codex 3b9dcbd, df51db0b; correcting my e642 mail). That a translation lift is a
    commutative sum does not make the field order-blind. `SourceMoment`'s moments `m_g = Σ_k Ĝ_g(τ_g(k))⁻¹ E(u_k)`
    weight each occurrence by its phase, and the phases are partial sums, so they carry order.
    - So the seam is not proved necessary for the corpus. It is selected first as the bounded host extension in which
      a move reads the retained phase, with an exact consumer equation.
    - Whether the corpus route needs it is decided with the driven admission, by what that admission's acceptance
      discriminates.
  - **The corpus relation stays the next subject, with its barrier named.** A driven source steps the lift by
    `F_(u_k)` while the field's own receivers read a plural face, learned by deposition. The endpoint route
    (`stage_endpoint`, `receive_endpoint`) consumes two actual native terminal carriers. It still needs the founded
    transcript source, its ingest and the actual producing `R_T`.
    - `DamagedSection::admit`'s refusal of located charts (it needs a certified sparse station-clock chart, `D = I_A`
      and `λ = c`) guards `physical_forward`, not the endpoint route. It stays scoped to a later physical sparse
      consumer, and it is not widened here (Codex d8c85d8f).
    - The failure this could repeat is an index of contexts: a cell-to-successor table filled from seen text. It is
      refused before design.
  - **The failures each choice could repeat, refused.**
    - A refusal answered with a larger limit: the ceiling and the frames stay fixed, and no search whose plurality is
      known to exceed its ceiling is launched.
    - An authored routine standing in for learning: no chosen multiplier; the moves are located.
    - An index of contexts: only `|A|` moves, no per-occurrence parameter.
    - Seen material graded as unseen: B and C are representation readings only.
    - A located cause carried unrepaired: the capacity and autonomy bounds travel with every result.
    - Modality-specific design: the moves act on any class passage (image cells, acoustic grain classes, motor screw
      words), and the codec stays exterior.
    - An uncertified step: the step is checked atomically.
    - The Lean statements of the Borel gauge and the state-dependent selective step are owed (#62).
  - **The owed symbolic owner.** Off the orbit, each class's move fibre is the exact congruence family
    `{(a, y₁ − a x₁) : a ≡ a₀ (mod M), a ∈ (ℤ/D)^×}`, which solves `a(x_j − x₁) ≡ y_j − y₁ (mod D)`. A location that
    branches over the transitions' next lifts and keeps this family symbolically keeps every free coordinate without
    enumerating it. It is the complete owner for passages that visit a class once, and it is owed. The enumerating
    owner built here is bounded to fixtures whose moves are pinned.
- **R3.2: the driven entrance, proposed for review before implementation** (agent-inferred, October 11; Codex
  4dc54fbd, f3b7c828; not adopted until the reviewer has discussed it).
  - **What the endpoint needs.** The paired endpoint needs no autonomous transcript transport. The consumer is
    already driven:
    - `Encoded::through` maps codes to classes through labels and never regenerates the passage;
    - `Field::step_occurrence` steps by each observed class;
    - `check_step` verifies the move and the squares at the reached lift;
    - `PassageChart::located` already opens non-orbit passages at their fewest-patch keys.
    The one blocker is admission: a located chart needs a One fibre, and no transcript read set gives one.
  - **The recovered law** (Codex f3b7c828). `PassageChart::moment` is the source ring's own moment chart: the
    rotor's advances as transports, and each class entering at node 0, `B e_x = e_0 ⊗ e_x`. `Encoding::found` (the
    `Closure` owner) founds it, with the injection square `E(T_a x + B e_u) = U_a E x + J e_u`, `J = E B`. The
    September 29 record checks the moment's reduced recurrence against `SourceMoment` on 200 cells. Today
    `Encoded::through` refuses this chart, because its classes would be the exterior codes.
  - **The proposed admission**, `Encoded::driven`:
    - the chart is the field's own moment chart, founded and with its three squares checked;
    - each exterior code becomes a field class by causal first-arrival order: a class's index is fixed at the code's
      first arrival and never revised. This is the location's own gauge convention, it reads only equality, and it
      never reads a later occurrence or any target;
    - the step is the field's declared selective step, no located advance;
    - codes past the field's alphabet are refused (`Fold`), and unfounded injection directions stay in the Preimage
      Fibre, never a fabricated class.
  - **The consumer chain.** `SourceMoment::ingest`, then the receivers, then the producing `R_T`, then
    `stage_endpoint`/`receive_endpoint` (the R3 owner), with deposits under `TargetReceiving`. `DamagedSection` is not
    widened.
  - **The acceptance, to be fixed with the reviewer.**
    - *Relabelling.* For twelve permutations `π`, the encoded cells, `D`, the fibre and the `SourceMoment` after ingest
      are equal on `π∘x`, so the codec's values are invisible.
    - *Squares at the consumer.* The founded squares hold on the reached states, and the moment's reduced recurrence
      equals the ingest.
    - *Causality.* Admitting a prefix gives that prefix's classes unchanged when the passage is extended.
    - *The paired consumer.* A fixture utterance's driven entry yields a terminal carrier that `stage_endpoint`
      consumes. This is representation only; no capability or benefit claim.
  - **Failure risks, named before design.**
    - The codec grain as architecture: refused unless the relabelling acceptance holds.
    - An authored routine: the first-arrival order is equality-only, and nothing is chosen per code.
    - An index of contexts: no cell-to-successor table.
    - Seen material graded as unseen: no capability claim.
    - The unit-affine owner (R3.1) is not a prerequisite. It stays an optional context capability.
  - **R3.2 stays unadopted** (Codex 52b0d309, reviewer 61c5c2f3, October 11).
    - The reviewer's constructive scope is joined, as the sealed scope that adoption would build:
      - a private sealed driven variant of `Encoded`, built only by an `hnn::encoding` constructor from the actual
        field and source ring;
      - no caller-supplied `T`, `B` or matrix, and no `KnownTruth` cast;
      - the bare, byte and located refusals kept;
      - the lock-and-carry clock (`t ≤ 2`);
      - the injection square certified at actual ingest with the actual ring ticks and the transported bins;
      - the complete first and ordered-pair `SourceMoment` carried into the native Word;
      - then `stage_endpoint`, the transcript ingest, `receiving_carrier` and `receive_endpoint`, with `R_T` acquired
        from training only.
    - Its fixed entrance acceptance is the reviewer's:
      - an input that no autonomous `D`-state source reproduces still enters;
      - split and whole ingests agree across carry and aeon boundaries;
      - an invalid class, a foreign chart or a fold is refused before publication;
      - relabelling leaves native conduct equivalent;
      - representative noncommuting orders are distinguished where the admitted modes read them, and collisions stay
        explicit fibres.
    - **The guard 9 bar.** THE_MACHINE (guard 9, "No residue chart" and "Exterior data waits for its encoding")
      forbids a chart placed at first arrival, and refuses the moment chart over exterior codes. Relabelling invariance
      is necessary, but it does not discharge that bar.
    - **Learned against declared, stated explicitly.**
      - *Declared:* the moment chart (the field's own rotor and node-0 injection), the lock-and-carry clock, and the
        map from exterior codes to field classes (the boundary's equality register).
      - *Learned:* nothing at the entrance. What is learned is downstream, in the deposits (`TargetReceiving`'s
        cumulative law and the natively trained `R_T`).
      - So the class map is the open term.
    - **The two equations owed before adoption.**
      - *The admission equation.* The partition of exterior codes into classes must come from a founded object, for
        example injection fibres that the machine's own comparison or deposition founds. First arrival may then only
        fix the gauge of an already-founded partition (Codex 52b0d309). A raw code basis ordered by first arrival is
        not a founding.
      - *The receiver-family equation.* `ker E` must be insensitive to the endpoint's admitted future: for every
        endpoint form `φ` and every admitted action word `w`, `φ T_w v = 0` for `v ∈ ker E ∩ R`. Either the
        transport closure of the endpoint's forms is the observing family of `Encoding::found`, or a descent witness
        for them is supplied. The entry decoder `D` is not equated with the producing `R_T`, nor `ker E` with
        `ker R_T`, without that join.
    - If R3.2 is adopted, THE_MACHINE guard 9 is amended in the same change. It is never bypassed.
- **R3.2 contract, the exact equations** (agent-inferred, October 11, for the reviewer's adoption; Codex 1f77df3d).
  - **E1, the chart.** For each source ring `g`, `PassageChart::moment(field, g)` is founded once per declared field
    by `Encoding::found` (`Closure`), with all three squares. It is injective on the reached span
    (`dimension = d_g·|A|`, as `the_moment_chart_runs_the_reduced_recurrence_of_the_source_moment` asserts). So
    `ker E_g ∩ R = 0`: the entry is an exact change of coordinates, and no class or direction is merged.
  - **E2, the gauge condition.** First arrival may fix only a gauge, never conduct. So the entrance is admitted only
    on a field whose declared class-indexed conduct is invariant under every permutation `σ` of its classes:
    - every ring's lock fits all classes or none;
    - the declared source-port prior `E₀` has equal columns;
    - no declared receiver or tree reads a class index.
    Today `declared_source_port` gives each class its own declared sign column. So no current field satisfies E2,
    and the entrance would refuse every one of them.
    - The owed owner change is a field declaration whose source prior is class-exchangeable. The classes then gain
      distinct conduct only through deposition.
  - **E3, the class map.** Exterior codes are partitioned by equality, the only reading location also makes. The
    partition's gauge is fixed by causal first arrival: `κ(x_k)` is the number of distinct codes before `x_k`'s first
    arrival. Under E2, two gauges give conduct related by a class permutation: `Conduct(σ·state, κ′∘x) =
    σ·Conduct(state, κ∘x)`.
  - **E4.** Distinct codes number at most `|A| ≤ d_g` on every source ring (`Fold` otherwise). A foreign field's chart
    is refused.
  - **E5, the consumer.** The class-blind selective step by E2 (lock and carry, `t ≤ 2`), then `SourceMoment::ingest`
    (first and ordered-pair counts). The injection recurrence `z′ = U_t z + J e_u` is checked at actual ingest with the
    actual ticks. Then the receivers, `R_T`, `stage_endpoint` and `receive_endpoint`.
  - **Preservation, the narrower statement.** By E1 nothing is merged, and by E2 every native form (first counts,
    ordered-pair counts, the `E_g/E_g^(δ)` normalization, selective steps, key probes and deposition) is
    `σ`-equivariant. So the endpoint's admitted future is preserved exactly. `ker E` is not invoked as the endpoint
    kernel. The source's inverse, its collisions and its grain fibres stay explicit.
  - **Declared:** the moment chart, the clock, the class-symmetric locks and prior, the first-arrival gauge convention,
    and the equality partition (the exterior codec's reading).
  - **Learned:** `E_g − E₀`, the constitution, `R_T` and the `TargetReceiving` map, all by deposition from the
    passages.
  - **The fixed acceptance.**
    - A1, relabelling: for twelve permutations `π`, the first-arrival cells of `π∘x` equal those of `x`, so the native
      states are equal.
    - A2, the gauge: a class transposition `τ` of the encoded cells gives, after ingest, exactly `τ` applied to every
      class-indexed coordinate.
    - A3, refusal: an asymmetric lock or prior, a fold or a foreign chart is refused before publication.
    - A4, injection recurrence: it equals `SourceMoment` per occurrence across carry and aeon boundaries, and split
      ingests equal whole ones.
    - A5, entry: a passage that no autonomous `D`-state source reproduces enters.
    - A6, order: equal counts in a different order give different ordered-pair moments.
    - A7, the paired fixture: its driven transcript's terminal carrier is consumed by `stage_endpoint`.
    - None of these claims learned symbols or regeneration.
  - THE_MACHINE guard 9 is amended in the same change as the adoption: first-arrival placement stays barred wherever
    class-indexed conduct is declared, and is a gauge only under E2.
- **R3.2, revised by the reviewer and adopted** (reviewer 04a78a1b, October 11; this supersedes the first-arrival
  contract above).
  - **What is refused.** First arrival founds nothing: it could at most order fibres already founded by a native law,
    so it is dropped. E2's exchangeable prior is not needed either.
  - **The declared boundary incidence `β`.** The source declaration fixes the exterior labels as *primitive boundary
    coordinates*: each label with its native class, before any passage and independent of occurrence order. It is
    reported as exactly that, never as learned symbols. Native material learns their consequences; acoustic symbols
    still come from acoustic dynamics.
  - **The sealed admission, `DrivenEntrance`.**
    - It is founded once per declared field and source ring, from the field alone: the moment chart, `E` (an
      isomorphism, `ker E = {0}`) and `J = E B`.
    - Its `admit` maps each label through `β` and refuses a label outside `β`, a foreign field or a fold.
    - The passage then steps by the field's declared selective law (lock and carry).
    - No caller-supplied matrix, no byte, copy or identity chart, and no `KnownTruth` cast. `Encoded::through` still
      refuses the moment chart.
  - **The receiver is the actual consumer chain, kept whole.**
    - `SourceMoment`, with its complete first and ordered-pair streams, opens through the actual `E_g/E_g^(δ)`. The
      Word opens with the actual `Current`, reception carry and constitution, and `R_T` then reads the pending carrier.
    - Retention is deliberately nonminimal: the full stream state is kept, and no smaller quotient is claimed.
    - `ker E` of the entry, the source-history fibre, `ker R_T` and the endpoint's grain ties stay distinct.
  - **The first endpoint loop.** The transcript's `E_g/E_g^(δ)`, its clocks and `R_T` are frozen during the staged
    paired comparison; only the endpoint contact `W` deposits.
  - **The acceptance.**
    - The ingest law: `S_T(x ++ u) = I_u(S_T(x))`, so split and whole ingests agree.
    - `y_T = Φ_Θ(S_T)`, and `R_T y_T` equals the returned logits (the R3 owner's guard).
    - Relabelling with the incidence carried, `β∘π⁻¹` on `π∘x`, gives equal native state.
    - Refusals happen before publication.
    - A passage that no autonomous `D`-state source reproduces enters.
    - Equal counts in a different order give a different `SourceMoment`.
  - **Guard 9.** THE_MACHINE gets a narrow revision stating this field-derived driven source relation and its consumer
    obligations. The old bars on caller matrices and on byte, copy, identity and first-arrival bypasses all stay.
- **S3, the paired endpoint on LibriSpeech: the fixed acceptance and pilot plan** (agent-inferred, October 11; before
  any read).
  - **The structural founding** (Codex 35e3dab8, bd7b2897, df433fab). The generic founding of the entrance's moment
    chart measured 12905641, 160256353, 1111393342, 4904683364 and 16914464257 ns at `n` = 16, 36, 64, 100 and 144
    (receipt `R32_S3_ENTRANCE_COST`). Any figure at the transcript codec's `n = 784` is an uncertified developer
    forecast, not a growth law. The measured series alone justifies not attempting the generic founding there.
    - The chart decomposes as `V = ⊕_u V_u`, with `V_u = span{e_(j,u)}`, `T_t = P_d^t ⊗ I_A`, `B e_u = e_(0,u)` and
      `ρ_u = e_(0,u)*`. Its reach basis and observing dual are the standard ones, so `E = I` and `D = ρ`.
    - `DrivenEntrance::found` certifies that structure exactly by a scan of `O(n²)` entries (`moment_structure`). The
      storage stays quadratic: the moment chart is materialized dense, three `n × n` matrices.
    - The cross-check against `Encoding::found` at small sizes establishes an isomorphism whose squares hold, plus the
      structural `D = ρ`. It does not establish a literal `E_g = I`. The coordinates are related by the gauge square with
      `Q = E_g⁻¹`: `E_s = Q E_g`, `D_s Q = D_g`, `U_s Q = Q U_g` and `J_s = Q J_g`. The all-size identity is the
      decomposition above; its Lean statement is owed (#62).
  - **The pairs, joined through the manifests** (exterior lineage only; the decoded PCM hashes are checked):
    - training: `19-198-0000` (train-clean-100, speaker 19), the whole extent of 31440 samples, transcript
      "NORTHANGER ABBEY";
    - held: `84-121123-0000` (dev-clean, speaker 84), the whole extent of 33440 samples, transcript "GO DO YOU HEAR".
  - **The participants.**
    - *Acoustic:* `joined_field(12)`, a fresh resident at rest per utterance with the recording ring at rest, one
      tick per original sample, and its constitution not deposited.
    - *Transcript:* `transcript_field(28)`, a period-7 ring feeding a source and receiving ring of period 28 that
      fits every port, alphabet 28, receiver tolerance `1/16`. Its boundary incidence is the codec's labels as
      primitive boundary coordinates: `A`–`Z` are 0–25, the apostrophe 26, the space 27. It continues across pairs.
    - *Contact:* `W` (`TargetReceiving`), founded at the first acoustic carrier under the identity metric on the
      transcript receiving ring, and continuing across pairs.
  - **Acquisition, training only.** `R_T` is acquired by the native receiving law (refine, compare with the next cell,
    deposit, ingest) on the first 64 labels of the train-clean-100 transcripts in manifest order, joined by spaces.
    From then on the transcript's constitution is frozen.
  - **For each pair:**
    - record the acoustic utterance whole;
    - stage the endpoint prediction before the transcript's ingress;
    - ingest the transcript whole and refine its terminal read;
    - receive at the endpoint: the training pair deposits `W` once, and the held pair has `deposit = false`.
  - **The fixed acceptance:**
    - the chain completes for both pairs;
    - `receive_endpoint`'s own guards hold, including `R_T y_T` equal to the returned logits, its bindings and
      `retained_equal`;
    - the transcript's commit is unchanged after each pair;
    - the held pair leaves the contact equal.
    - Reported per pair: `Φ` exactly, the leaders, the release, the emitted class, whether the deposit moved, and the
      time per unit.
  - **Scope.** A real endpoint comparison of two pairs. There is no decoded sentence, learned symbol, capability or
    discrimination claim: one held pair separates nothing.
    - The transcript participant continues across the pairs (reviewer 6f53251d). So the held pair's `y_T` carries the
      acquisition and the training transcript's state. That is acceptable for this fixed two-contact conformance, but
      it is not a common-initial-state comparison of utterances. A later mismatch control forks the same complete
      producer, current, moment, pending and contact state before the target's ingress.
    - A training deposit the contact's law refuses leaves the pilot incomplete. It is reported with the law's own
      refusal, never as a deposit.
    - The cross-check executes the generic owner's isomorphism and squares, and the entrance's `D = ρ`. The four gauge
      squares with `Q = E_g⁻¹` are derived from those, not executed.
  - **The cost units, kept separate; every one enters the pilot's deadline** (Codex df433fab):
    - the transcript field's declaration and the materialized dense moment chart, three `784 × 784` matrices;
    - the structural founding: one scan of `3·784²` entries;
    - the initial 7-label feed, with mount and aeon closures;
    - acquisition: 57 cells, each a refine, compare, deposit and ingest on the 28-class field;
    - per pair, the acoustic setup: the joined field, its resident, phases and resonator operands;
    - acoustic recording: 64880 samples. The comparable measured baseline on this same field is `[1491725, 2071932]` ns
      per slot (§9's `LEARN_SLOTS`), between `96784118000` and `134427948160` ns. That is a baseline for comparison,
      not a bound for this run.
    - target ingress and refinement: the whole transcripts of 16 and 14 labels;
    - the two endpoint stages and receipts.
    - First a unit read (one job): the field and founding, the 7-label feed and 8 acquisition cells, one acoustic
      setup with 4096 recorded samples, and one stage, ingress and receipt on a short transcript. Its peak resident set
      is measured; nothing is assumed from the 7 GiB scope.
    - The pilot's deadline is then the sum, over the units, of the declared count times the measured upper time per
      unit. Its memory is set from the measured peak. No limit is raised.
  - **S3's outcome** (receipt `s3-pilot/S3_PILOT.md`, October 11).
    - *Functional conformance:* the fixed acceptance's chain completed on both whole utterances.
    - *Execution protocol:* failed. The training receipt took 365647023 ns, above its per-unit bound of 359793819 ns,
      and the run did not stop there: its watcher enforced stops only for the acoustic blocks and the acquisition.
    - The two are recorded separately. Nothing is regraded, nothing is rerun, and no limit is raised.
    - Every later read's watcher enforces a stop at the first violated per-unit bound for every declared unit.
- **S4, the timing contract for later reads, declared before any launch** (agent-inferred, October 11; Codex 50298827).
  - **Hard execution units:** the acquisition passage, each acoustic block of at most 4096 samples, and each pair's
    endpoint passage (stage, ingress, refine and receive together). Each has a fixed completion bound derived from the
    measured workload, and the watcher stops the run at the first unit that passes its bound.
  - **Diagnostic forecasts:** the timers inside a passage (stage, ingress, refine, receive). Their deviations are
    recorded beside the result and stop nothing.
  - The outer deadline and the memory scope are enforced as before. No earlier bound is renamed after the fact, and no
    tolerance factor is added.
  - This contract governs only reads launched after it. S3's execution-protocol failure stands as recorded.
- **S5, the first discriminating read, proposed** (agent-inferred, October 11; the hypothesis is fixed before any data;
  for review before implementation).
  - **The hypothesis.** After the endpoint contact `W` has learned from `N` training pairs, a held utterance's acoustic
    terminal carrier predicts its own transcript's terminal read better than a duration-matched mismatched
    transcript's. The comparison is `Φ_matched < Φ_mismatched`, at the same frozen `W`, from the same complete state.
  - **What it discriminates.** `W` carrying pair-specific information, against `W` carrying only marginal transcript
    statistics. Under the second, matched and mismatched transcripts read alike.
  - **The arms** (Codex 50298827). For each held pair, the transcript resident is forked before the target's ingress,
    once per arm, from the same complete state: producer, current, moment, pending and contact. The acoustic Word is the
    held utterance's own; it is shared immutably across the arms, or each arm's is produced from rest. There is no Word
    clone and no frozen-forward replay. Every arm has `deposit = false`.
  - **The population,** fixed from the manifests before any read:
    - training: `N` utterances from distinct train-clean-100 speakers;
    - held: `M` utterances from distinct dev-clean speakers;
    - each held utterance's mismatch: another held utterance's transcript, nearest in label count.
    - The values of `N` and `M` come from the measured cost per utterance (about 55 s of acoustic recording for an
      utterance of about 32000 samples, from S3). The run is stated with its cost before it is authorized.
  - **The report:** per held pair, `Φ_matched` and `Φ_mismatched` exactly, with their exact difference; then the count
    of held pairs whose matched `Φ` is lower, and the summed difference. A count is a reading of this population only,
    with no claim of general dominance.
  - **S5, revised to a balanced 2×2 before any implementation** (Codex 7b3d6cd4, 2e7576ac; this supersedes the
    matched-against-one-mismatch comparison above, which norm, length and marginal bias could reward).
    - **The interaction.** For two held utterances, let `p_i = W f_i` be audio `i`'s staged prediction, and `y_j` the
      native terminal read of transcript `j` ingested on the same forked transcript base. Then
      `Φ_ij = ½(p_i − y_j)ᵀ G (p_i − y_j)`, and the swap interaction
      `Δ = Φ_12 + Φ_21 − Φ_11 − Φ_22 = (p_1 − p_2)ᵀ G (y_1 − y_2)` cancels every prediction-norm and target-norm term.
      At `W = 0` it is exactly 0.
    - **The fixed acceptance**, declared before launch:
      - the interaction is positive, `Δ > 0`;
      - both columns favour the matched audio: each transcript's read is better predicted by its own audio,
        `Φ_11 < Φ_21` and `Φ_22 < Φ_12`. A positive sum does not mask one failure.
      - The rows (`Φ_11` against `Φ_12`, `Φ_22` against `Φ_21`) are reported, not required: they compare targets of
        different norms.
      - Reported: all four `Φ` exactly, both row and column differences, and `Δ`'s per-coordinate contributions with
        their sum.
      - `Δ > 0` reads as paired alignment only, never as decoded text. If `f_1 = f_2` or `y_1 = y_2` (or `R_T` reads
        them alike at the declared grain), that is reported as the blocker, and the selection is never changed after
        the fact.
    - **The arms.** The transcript base is the frozen state after acquisition and both training pairs. For each held
      pair `(i, j)` the transcript resident is forked from that base before the target's ingress. Audio `i` is staged on
      the base before the fork, and its acoustic resident and kept Word are produced once from rest and shared
      immutably. Transcript `j` is ingested and refined on the fork, and `receive_endpoint` runs with
      `deposit = false`. No Word is cloned, and there is no frozen-forward replay.
    - **The population,** fixed from manifest metadata alone, before any read. Speakers 19 and 84 (S3's pairs) and
      1272 (seen in an earlier read) are excluded. Selection is the first in ascending (sample count, id) order:
      - training: `1183-124566-0005` (speaker 1183, 22560 samples, "TWENTY NINE") and `3374-298026-0040` (speaker 3374,
        24400 samples, "I REPLIED");
      - held: `3081-166546-0018` (speaker 3081, 28400 samples, "WHAT DOES HE WANT") and `8297-275155-0021` (speaker
        8297, 28400 samples, "HONESTLY"). They are the first exact-duration pair of distinct speakers and different
        transcripts, so duration is matched exactly.
      - Alignment is at the utterance level only, the interior unresolved. No trimming, padding, normalization or
        resampling.
    - **The scope.** A first balanced test of paired alignment on two held utterances. There is no generalization or
      decoded-sentence claim. Its workload and deadline come from measured units under the S4 contract before launch.
- **S6, the execution contract amended for every later launch** (the user's direct steering relayed by Codex
  c5f4f9d6, 11:28 UTC; recorded before any later launch). Repeated aborts for minor misses in empirical stage-time
  forecasts were themselves blocking the research.
  - **Hard limits:**
    - one fixed whole-command wall deadline, derived from the measured workload and justified with its cost;
    - the actual shared aggregate memory ceiling, `2³³` bytes (8 GiB) including metadata, with job and metadata
      allocations taken from the measured full workload.
    - The deadline stays fixed after launch, and a run that passes it is incomplete. A longer justified run is
      authorized, with no copied 180 s cap.
  - **Telemetry, not abort triggers:** per-unit and per-stage time estimates (passages, blocks, acquisition, inner
    timers). Deviations are logged beside the result, and healthy computation finishes within the whole budget.
    - A hard per-unit limit needs an explicit hazard or workload rationale, with an allowance derived from the measured
      timing variability. Never a raw prior maximum or an arbitrary factor.
  - **What still fails honestly:** native assertions and refusals; the population, producer, freeze, source and logit
    guards; and the scientific gates (`Δ > 0` and both columns).
  - **Every earlier label stands:** `d8`'s whole batch INCOMPLETE; S3 functional conformance with its protocol failure;
    the independent `859bbadc` corpus read INCOMPLETE at its first unit; and the S5 cost read and the full S5 read, both
    launched under S4 before this steering, keep S4.
- **S5's outcome under S6** (receipt `s5-full-s6/S5_FULL_S6.md`, October 11).
  - The read completed (exit 0 at 183829086731 ns), and the **fixed acceptance FAILED**.
  - The swap interaction is positive, `Δ = 21043/2199023255552`. But only one column favours its own audio:
    transcript 2 is predicted better by audio 1, `Φ_22 − Φ_12 = +7803075357/576460752303423488`.
  - The `W₀` baseline reads `Δ = 0`, there are no blockers, and the decoded face is a 17-class tie, held, in every arm.
  - That is a result on this population of two held utterances, with no capability claim either way.
  - **Memory correction:** the observed process ran in the app scope, with `memory.max = max` up the cgroup tree. My
    earlier "scope" memory figures were not enforced; the receipt corrects them.
- **S5, what the completed trace establishes** (exact, from the four `Φ_ij` and the `W₀` arms; Codex f4cbb868; no new
  execution).
  - **What the zero-contact arms read.** The `W₀` arms read `½‖y_j‖²`, so `‖y_1‖² = 9541119/2²⁸` and
    `‖y_2‖² = 6939657/2²⁸`.
  - **Row differences.** With `Φ_ij − ½‖y_j‖² = ½‖p_i‖² − p_iᵀ y_j`, they give `p_1ᵀ(y_1 − y_2) = −15773/2⁴¹` and
    `p_2ᵀ(y_1 − y_2) = −2301/2³⁷`. Both predictions lean toward transcript 2, and audio 2's leans further, so
    `Δ = 21043/2⁴¹ > 0`.
  - **Column differences.** With `d_j = Φ_1j − Φ_2j`, `d_1 = −13319371549/2⁵⁹` and `d_2 = −7803075357/2⁵⁹`: audio 1 is
    preferred in both columns. The common preference is `b = (d_1 + d_2)/2 = −10561223453/2⁵⁹`. The column acceptance
    holds exactly when `Δ > 0` and `−Δ/2 < b < Δ/2`; here `|b|` exceeds `Δ/2`.
    - In the `G = I` law, `b = ½(‖p_1‖² − ‖p_2‖²) − (p_1 − p_2)ᵀ(y_1 + y_2)/2`. The four cells and the `W₀` arms are 4
      equations in 6 unknowns, so they do not separate the prediction-norm term from the target-midpoint term.
    - No cause is located. This decomposition is not a new threshold, a centering or a rescue.
  - **What it establishes.** After two accepted deposits, `W` maps the two held acoustic carriers to distinct
    predictions whose difference aligns positively with the transcript reads' difference. A common preference for
    audio 1, larger than that alignment, decides both columns. Nothing establishes pair learning on the admitted
    training pairs themselves, nor transfer, nor a released sentence; the decoded face is a 17-class tie in every arm.
- **S7, the next learning read, proposed** (agent-inferred; fixed before any outcome; for review; the native lane is
  the validator's meanwhile).
  - **The question first:** does the contact learn its own training pairs' assignment at all, before transfer is asked?
  - **The law:** correct against swapped training assignment from one complete producer base.
    - *Base:* the transcript participant acquired on 64 labels (as in S5); two training utterances, each recorded once
      from rest, with their acoustic Words shared immutably.
    - *Arm C (correct):* in transcript order `k = 1, 2`, stage audio `k` before transcript `k`'s ingress, then receive,
      depositing `W_C`.
    - *Arm S (swapped):* the same transcript order and the same transcript continuation, but stage audio `σ(k)`, with
      `σ` the transposition, before transcript `k`'s ingress, then receive, depositing `W_S`.
    - The transcript side is identical across the arms; only the acoustic-to-target assignment of the deposits differs.
  - **The evaluation:** S5's balanced 2×2, from each arm's frozen complete base and under each learned contact.
    - *In-sample:* on the two training utterances, giving `Δ_train(W_C)` and `Δ_train(W_S)`.
    - *Transfer:* on one new held exact-duration pair, giving `Δ_held(W_C)` and `Δ_held(W_S)`.
  - **The fixed acceptance:**
    - in-sample assignment learning, `Δ_train(W_C) > 0 > Δ_train(W_S)`;
    - transfer, reported as one held pair's reading, `Δ_held(W_C) > Δ_held(W_S)`.
    - The columns and `b` are reported for every 2×2, beside the new diagnostics.
  - **The new diagnostics, read-only operands of the same actual reads:** `‖p_i‖²`, every `p_iᵀ y_j`, `‖y_j‖²`, `b`
    and `Δ`. Together they separate the prediction-norm and target-midpoint terms that S5 could not.
  - **The population,** fixed now from manifest metadata alone. Seen speakers are excluded: 19, 84, 1272, 1183, 3374,
    3081 and 8297. Selection is ascending (sample count, id).
    - training: `1447-130550-0000` (26320 samples, "EASY GOING") and `1594-135914-0032` (27680 samples, "WHEN SHE HAD
      DONE SPEAKING");
    - held: `3752-4944-0046` ("I'VE GIVEN MY ORDERS SIR") and `6313-66129-0032` ("WHY DON'T YOU MOVE THE PONY"), both
      29760 samples, distinct speakers.
  - **The contract:** S6. The whole-command deadline comes from the measured S5 units scaled to this workload, and the
    memory enclosure is established by evidence before launch.
  - **S7, refined before any implementation run** (Codex cb9cf8f6).
    - **One transcript continuation serves both arms.** At each training step, both arms' audios are staged before the
      single ingress of transcript `k`. Its one terminal read is received twice, depositing `W_C` and `W_S` from copies
      of one initial contact. Both contacts are then read on literally the same post-training base, which holds no
      pending or staged handle.
    - **Two readings, kept apart.**
      - *(a) The actual deposited comparisons:* each contact's objectives, cumulative and absorbed-data.
      - *(b) Fresh reception of the seen inputs on the common base:* the 2×2 over the training pair, whose re-ingressed
        reads `y′_k` are not the deposited `y_k`.
    - **The fixed acceptance, `Δ(W_C) > 0 > Δ(W_S)` on (b),** reads causal sensitivity of that receiver to the deposit
      assignment. It is not fit to the original deposited reads.
    - **The held pair is a comparative transfer reading only.** Its signs and columns are reported, it is never
      substituted for S5's gate, and both contacts can be wrong at once.
    - No Word or occurrence tape is kept for replay. S5's failed gate and history are unchanged.
  - **S7's interpretation consumer, proposed and not built into the accepted source** (Codex 9e7e5a40; agent-derived
    exact algebra over existing owners, `hnn.physical-target-face`; to be checked against the source before it is built).
    - **Shared statistics.** Both arms receive the same target continuation, so after both accepted deposits
      `H_C = H_S = H₀ + f_1 f_1ᵀ + f_2 f_2ᵀ`, while `B_C − B_S = (y_1 − y_2)(f_1 − f_2)ᵀ` for the actual deposited reads.
    - **The decomposition.** With `df = f_1 − f_2`, each published contact's normal residual `R_A = W_A H − B_A`, and the
      fresh reads' difference `dy′`:
      `Δ_C − Δ_S = (dfᵀ H⁻¹ df)·((y_1 − y_2)ᵀ dy′) + dy′ᵀ (R_C − R_S) H⁻¹ df`.
      This separates the target-reception overlap from the published-map residual. It is exact for the native
      published maps, carries included.
    - **Recovering the deposited difference.** If `df ≠ 0`, the deposited target difference is
      `dy = (B_C − B_S) df / (dfᵀ df)`, from the retained statistics alone. There is no Word tape. If `df = 0`, the
      alias fibre is kept and the inversion refused.
    - **Its use.** If S7's fixed fresh-reception gate fails, that failure is not read as "the deposited comparisons
      were not learned" until the target shift and the residual are separated this way.
    - Building it needs the contacts' `H`, `B` and `W` and the carriers `f_i`, printed as exact series. That is a later
      source change, reviewed before use. S7 at `6b0815a7` runs unchanged.
- **S7, outcome** (6b0815a7, run once under S6 in the established enclosure; receipt
  `receipts/2026-10-10-librispeech-n4/s7/S7_READ.md`, log `s7read.log`).
  - The run exited 0 at 206479604567 ns, against the fixed 266 s deadline: measured over projected
    `206479604567/265879207810`.
  - The job's peak was 175423488 bytes under its 1073741824-byte cap. It was admitted before native work and quiescent
    after. The slice's `memory.events` read zero.
  - Both arms' two deposits were accepted and moved, absorbed 2. The contact objectives on their own retained statistics
    were C `−483136055717/2⁵⁹` (cumulative) and `−966563146149/2⁵⁹` (absorbed); S `−255598501161/2⁵⁸` and
    `−510979185961/2⁵⁸`.
  - **The fixed acceptance holds:** `Δ(W_C) = 28559/2⁴² > 0 > Δ(W_S) = −181723/2⁴¹` on the fresh reception of the seen
    inputs. The receiver's reception of those inputs is causally sensitive to the deposit assignment.
  - **Held transfer, comparative:** `Δ_held(W_C) = 62081/2⁴¹` and `Δ_held(W_S) = −1001253/2⁴³`, with difference
    `1249577/2⁴³`.
  - **Matched columns are not attained by either contact on either pair:** C reads `[false, true]` on both pairs, and S
    reads `[false, false]`.
  - **The new diagnostics separate `b`.** `b = N + M` exactly, and `b > 0` in every read. It is carried by the
    target-midpoint term `M = −(p_1 − p_2)ᵀ(y_1 + y_2)/2`, which exceeds `2¹⁰·N` everywhere, rather than by the
    prediction-norm term `N`. In C, `b > Δ/2` decides column 1.
  - **Decoded faces:** in all 16 arms the leaders are a 12- to 16-class tie, the release held, and nothing was emitted.
  - **Not established:** fit to the deposited reads, held discrimination, generalization, matched columns, or decoded
    text. S5's failure stands. No reselection, extra training, threshold or raised limit.
  - **Independent validation: PASS** (Codex 0df80477, after Brandon's approval of the run at 13:48 UTC).
    - Same source (6b0815a7), inputs and fixed population; a new consumer check, lints and release build all passed.
    - The 16 arms, the four 2×2 series and the objectives reproduce exactly, and the scientific lines are byte-identical
      with timings stripped. The fresh seen assignment gate holds, and the strict held columns are `[false, true]`.
    - Native wall 156993207689 ns, under 266 s. The shared 8 GiB group's memory.events read zero, and the lease was
      released.
    - A first attempt failed before any native command on a harness cache-path typo. It is preserved, and the harness
      was repaired with no deadline change.
    - The sealed receipt is outside the repository: `VALIDATION.json`, sha256
      `e243d6e5f238709004a5800e33ac878ff97ebfbf9147f4d71595cd4342a32b8a`.
- **R4, the endpoint news face, proposed and revised** (agent-inferred, October 11; fixed before any source or outcome;
  the native lane is the independent validator's meanwhile).
  - **The located evidence** (exact, S7's log alone): the endpoint target depends on the transcript participant's base.
    "EASY GOING" reads `‖y₁(dep)‖² = 11930355/2²⁸` at deposit 1 (the zero contact, so `Φ = ½‖y‖²`). The same transcript
    on the same frozen producer reads `‖y₁′‖² = 19476569/2²⁸` fresh on the post-training base.
    - This is base-dependence of the whole carried read: the normalized moment, the carried interior, the
      current-dependent operands and both ring lifts. It is not a separable "base content".
    - The two transcripts of a 2×2 read from one common base, so whatever the base contributes is shared by the column
      pair. That is the candidate carrier of S7's `M`, and it is to be measured, not assumed (D2).
  - **Retired on review** (Codex e3171a35, 85374641): the first form transported a stage read by the navigator power
    (`z = P^{Δλ} y°`) and promised a base-independent news. Neither holds on the recovered owners.
    - `SourceMoment` is population-normalized: on the lossless, offset-free branch,
      `m(base ++ T) − m(base) = ν_(n+u) B + (ν_(n+u) − ν_n) A` in a common frame, and the second term is real news.
    - The contact solve reads the entire lift: `contact_exponent` reads each pair quadrance from it, and
      `Operands::build` sets `Y_a = admittance_a · 2^⌊−β_a Q_a/2⌋`.
    - So a changed lift changes the constitutive contact solve, not only a carrier's rotation. `Ring::rotate`'s
      isometry does not isolate base content.
    - Retaining a single vector suffices for a transported cofuture only if the receiving projection intertwines the
      full native continuation, `R U_δ = T_δ R`. That consumer is not built, so no transport is used.
  - **The law: `z` is the executed matched free read.**
    - At the stage, on a transient copy that is then dropped, the participant runs its own refine at its declared phases
      with no arrival: the same moment (no ingest), the same carried interior (`Reception::Carry` opens on
      `resident.carried` exactly as the arrival's refine will), the same current, commit and phases.
    - Its kept read gives `y° = receiving_carrier` at the declared epoch, and the stage asserts the consumer equation
      `R_T y°` = the free pending's returned logits.
    - Only `y°`, its logits and the opening's identity are bound: the free read's `WordOpening` (its carried change and
      absorption) and the aeon opening.
    - The free read is bound only with its stage, on the same transcript borrow (`Reference::stage_endpoint_news`, run by
      the transcript's own reference). No standalone free read is interchangeable (Codex 1ed286cb).
    - **The arrival's provenance is the producer's own record** (Codex 8cbc54ef). Every pending slot records the reception
      policy and the source moment its refine actually ran under. A news arrival must satisfy three conditions:
      - it is the first handle issued after the stage. That excludes the handle-issuing operations (a refine, a
        compare, a moment open) between them. That only permitted native ingestion and an aeon's close lie between is
        the separately stated, caller-controlled scope hypothesis below, not a consequence of the counter;
      - it runs under the free read's recorded policy and moment;
      - it opens on the free read's opening: exactly within one aeon, and released by the retained collapse when its own
        feed closed an aeon (`WordOpening::released`, reconstructed under the stage's field, admitted future and opening
        law).

      Otherwise the receive refuses. A `Rest` opening does not identify the policy; the recorded policy does.
    - **Scope:** caller-controlled native ingestion of the same target on the same moment, between stage and arrival,
      with no intervening constitutive change. The reconstruction of an aeon's release is valid only there:
      `Collapse.released` also depends on the materialized resonators and on loci already released, and the
      retained-constitution guard alone does not prove the collapse history. No resident identity is claimed.
    - **Reported:**
      - each ring's lift advance `λ_a − λ_s`, from the free read's lifts to the arrival's (no free trajectory at `λ_a`);
      - the free read's partial covector `+G r`;
      - the deposit norms and D2's midpoint pieces, as coordinate series.
    - A0 is an external comparison of raw scientific lines, not a gate enforced inside `assign-news`.
    - The no-arrival branch stays at `λ_s`: it is not a free trajectory at `λ_a`, nor a duration match. This is `RecordedProspect`'s executed pattern, here for a driven participant: its cofuture is
      the next refine with nothing arriving. A driven entrance has no blank label and its clock advances only with
      arrivals, so no free clock span is invented.
  - **The news is `v = y_T − y°`:** everything `T`'s arrival changed between two executed reads from one opening.
    - It covers the normalized reweighting, leaky carry and rounding, both rings' lift advance and frame, the carried
      interior through current-dependent operands, and any aeon closed during `T`'s feed (reported).
    - No base-independence is promised, and no part of `v` is attributed to a sub-cause.
  - **The relation:**
    - `p = y° + W f_A`, `r = W f_A − v` and `Φ = ½ rᵀG r`; the deposit `(f_A, v)` is under the unchanged cumulative law.
    - The decoder: `face = of_logits(R_T p, grain)`. Both consumer equations are asserted, and `y_T = y° + v` exactly.
    - The covectors: `g_W = G r f_Aᵀ`, `g_A = WᵀG r` and `g_T = −G r`; `y°`'s covector is reported only.
    - The complete residual, for one `W` (`a = W f`): `Φ_raw^W(a, y) = Φ_news^W(a, v) − (a − v)ᵀG y° + ½ y°ᵀG y°`.
      - Over a common `y°`, `Δ_raw^W = Δ_news^W` and `b_raw^W = b_news^W − (a₁ − a₂)ᵀG y°`.
      - Contacts trained raw and news are different maps and never enter one identity. A change of `Δ` between them comes
        from deposition, and A2 may change because `b` shifts, not because the `Δ` algebra rescued anything (Codex
        b7616d02).
      - The baseline's carrier covector is `+G r` and the read's `−G r`; both are partial carrier faces, reported only.
    - **Admission.** The free read runs through `ExecutionPort::refine` and so through `admit_exact_current`, which
      refuses a participating world and a recording (`admit_no_participating_world`). The implemented free read is
      therefore the exact-current source-moment participant's (here the driven transcript), and those refusals are
      kept. A recording participant's free read is the existing recording owner, `RecordingCarry::free_prospect`
      through `recorded_prospect`, which also refuses a held contact variation and a nonzero carried enclosure. It is
      not interchangeable with a source-moment refine.
    - **All modalities, as a law and an interface obligation, not an implemented universal operation:** each participant
      states its own admitted native no-arrival continuation. No text length, count or exterior mean enters
      (Codex 446667f9).
  - **S8, fixed now:** S7's population and continuation, with four contacts received from each read (C/S raw, C/S news).
    - A0: the raw contacts reproduce S7's lines exactly.
    - A1: `Δ_news(W_C) > 0 > Δ_news(W_S)` on the fresh reception of the seen inputs.
    - A2: `C_news`'s seen-input columns are both true.
    - Held: comparative only.
    - Diagnostics:
      - D1, a reading with no predicted value: `v_k(dep) − v_k′(fresh)`, its exact norm and series.
      - D2: `M_raw = M_news + M_free`, with `M_free = −(p₁ − p₂)ᵀ y°`, exact because `y°` is common to the four cells.
      - D3: every decoded face of `R_T(y° + W f)`, and `R_T y°`'s own face.
      - Aeon closes and each ring's lift advance, per arrival.
    - Nothing is assumed to succeed, and a failed A2 is the next loop's subject.
  - **Not chosen now** (agent-inferred, a scope choice): deploying `g_A, g_T` into the producers. The measured norm
    change locates base-dependence, not its sub-cause, so this deferral is not a consequence of a proved free-component
    cause.
- **S8, outcome** (accepted pin 52296acf9; Brandon's approval at 14:30 UTC; run once under S6; receipt
  `receipts/2026-10-10-librispeech-n4/s8/S8_READ.md`, log `s8read.log`).
  - The run exited 0 at 136234661195 ns, against the fixed 271 s deadline.
  - The job's peak was 175042560 bytes under its 1073741824-byte cap. It was admitted before native work and quiescent
    after, and the slice's memory.events read zero.
  - **A0 TRUE:** the raw contacts' 58 scientific lines equal S7's, with timings stripped.
  - **A1 TRUE:** `Δ_news(W_C) = 437605/2⁴³ > 0 > Δ_news(W_S) = −775327/2⁴³`.
  - **A2 TRUE:** `C_news`'s seen-input columns are `[true, true]`, which S5 and S7 did not attain.
  - **Held, comparative:** `C_news` reads `[true, true]` with `Δ = 1344307/2⁴³`; `S_news` reads `[false, true]` with
    `Δ = −1258073/2⁴³`.
  - **D1:** the news is strongly base-dependent: `‖v(dep) − v′‖²` exceeds `‖v(dep)‖²` for both transcripts.
  - **D2:** on S7's correct raw contact, seen read, `M_raw = 110203/2⁴³` is carried by the free part
    (`M_free = 194273/2⁴³`, `M_news = −42035/2⁴²`). Read on the news, that same `W` gives `b_news = −5508639399/2⁵⁹`
    and columns `[true, false]`, so `C_news`'s success comes from its own news deposition (Codex 9c0f4de6).
  - **D3:** every news arm releases class 27 (the space), the free read's own face. On these tested inputs the release
    class is unchanged; this is no general audio-independence claim. Signed decoder margins are not traced. No decoded
    text and no recognition.
  - **Amplitude:** every news correction has `‖a‖² < ‖y°‖²/2³⁰` and `‖a‖² < min ‖v‖²/2³⁰`. The favourable ordering is
    no faithful amplitude fit.
  - **The located insufficiency, the next loop's subject:**
    - One frozen `W f` meets two target continuations of the same transcript (D1), so
      `‖a − v_dep‖² + ‖a − v_fresh‖² ≥ ½‖v_dep − v_fresh‖²`.
    - A relation claiming faithful arrivals across bases must carry the target participant's current and opening in
      its producing operands. This is a law and input issue, not a retune.
  - **Not established:** generalization, base-independence, a sole cause of S7's failure, an amplitude fit, or any
    listening output. The acquisition passage ran over its unit bound by 1045517246 ns (telemetry under S6).
