# LibriSpeech is the paired acoustic programme, and its ingestion contract

[project-postulate; agent-inferred, October 10] Refs #73, #148, #386.

## 1. The decision and its reasons

**Brandon's direction** (October 10). The acoustic work moves to real audio from an obtainable internet dataset. It must
pair with transcripts and speech or musical patterns, be sustainable, and be chosen by thinking it through. The seven-value
synthetic tone stays a diagnostic. He approved the downloads.

**The choice: LibriSpeech** ([OpenSLR SLR12](https://www.openslr.org/12/), CC BY 4.0), reached independently by Claude and
by Epime's coordinator.
- **The pairing.** Every utterance has its transcript. Mila's Montreal Forced Aligner word and phone alignments for all 980
  hours are added ([Zenodo 2619474](https://zenodo.org/records/2619474), CC BY 4.0, `librispeech_alignments.zip`, md5
  `2bab567d0ace651a4ba254e813629f46`).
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
   - An utterance without an alignment gets no invented per-word times. It is excluded from the paired readings and still
     received.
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
