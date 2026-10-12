# R6 contract, proposed: one joined field restores the coupled machine

[proposal; agent-inferred technical decisions, October 11; Claude, reconciled with the independent audit's synthesis
and Codex's reviews (b19a3e64, ed0b873d, 0a1d5da7). It is source-only: no code and no run from this lane. Earlier
forms of this record are in git history, and "History" below lists what was abandoned.]

## Authorship and the restoration map

This contract restores Brandon's existing design. Brandon, 15:09 UTC: "your recommendation has been my clearly
communicated intention the entire time". The S3–S8 narrowing was ours; the equations and owners below are our
technical decisions.

| Brandon's intention | Our S3–S8 narrowing | The restoration |
|---|---|---|
| continuous coupled learning | the acoustic producer frozen, and the transcript producer frozen after acquisition; two `W`-only deposits; `g_A` and `g_T` reported, never consumed | the conditional producing return; certified material publication; a changed later consequence |
| phase-rich waves and time | every sample enters ordered native dynamics, but the learner gets only a last-epoch four-coordinate carrier | the actual regional, phase-rich receiving family, with its unresolved fibre retained. No claim that ingress was order-blind or phase-free, and no uncertified ring 0 forgetting claim |
| revisable sensory interfaces | the autonomous-location capability gate used as an admission prerequisite; fixed scopes with no revision or recovery consumer (the driven entrance corrected one route) | immediate exact admission, a provisional declared chart, and lawful revision from reached failure evidence; the valid consistency and adjoint guards kept |
| generation and action coupled to learning | the endpoint class receipt never enters continuation; R2's action exists, but its learner is frozen (`bank_kernel.rs:1822`) | a decoded consequence published before the target, a committed continuation, and its received comparison returned into material learning |
| mutual comparison of participants | the target's opening, moment and phase affect `v` but are omitted from `W`'s input; returns stop at the contact | both participants in one joined field, with frames bound or rebased as stated below |
| continuation from the retained learned whole | the contact lives outside `Resident` (`wave/target.rs:217`); no source-detached remount | the remount contents stated below, with no source replay |

The qualifications remain binding:
- the memory table of the self-audit holds in `Q` (`33/31` against `G`, plus the lattice residuals), and ring 0's
  memory is unproved;
- the autonomy obstruction is family-scoped;
- region receipts are not a native source;
- `η = 1`, and all four executed contacts had `2¹⁵ < P/D < 2¹⁶`.

## The decision

**The external endpoint contact is replaced by one joined field.**
- The recorded audio ring and the transcript's driven-entrance ring are coupled by declared contacts. The transcript
  ring's receiver `R` is the decoder.
- The comparison is the transcript's own arrival at the receiver's face.
- Its return runs through the joined Word, under the recording's scatter law, to the field's material.
- Learning is certified material publication, retained in the resident.
- Both inputs, the decoded consequence before each arrival, the comparison, the material change, the continuation and
  the remount form **one acceptance**. The steps in the dependency map are dependencies of that acceptance, not
  separate capability milestones.

## The path and its exact equations

### Forward

- **The recording's scatter at the loaded source ring** (`word/recording.rs:1-24`; atlas
  `hnn.word-recording-boundary`):
  - incoming `(a, b, e)` (pressure, ring, field) leave as `(e, a, b)`, with `S` a permutation and `SᵀS = I`;
  - the pressure `a` drives the ring's resonator on its declared coordinate;
  - the ring's reflected `b` becomes that ring's storage, which the field hears;
  - the field's element output `e` is absorbed by the matched termination.
- **The ring hears only the recording**, so its trajectory, remainders and `b` equal the standalone `WavePort`'s on
  the same operands, lattice and coordinate.
- **The transcript ring** steps by its driven arrivals (`DrivenEntrance`, the moment chart, the stream law
  `S(x ++ u) = I_u(S(x))`).
- **The field** steps its contacts and receiving rings with the operands of the contemporary constitution
  (`Operands::build`, `contact_exponent` reading the whole lift).
- **The decoder:** before an arrival, the receiver's faces at the current pending read are the logits `R y` at the
  grain, and `receiver::release` gives Released `ĉ` or Hold. This is the published pre-arrival consequence.

### The conditional transpose (the owed return, `word/recording.rs:33`; `port.rs:1306-1309` refuses it today)

- **At reception, the pressure is exterior data,** so `δa = 0`.
- **The recorded ring's material is excluded from deposition** (`Π_int′`), so its state, remainders and `b` do not
  vary with any deposited material: `δb = 0` for every admitted material variation.
- **The field's states, the transcript ring and `e` are endogenous.** Their variations under material are the
  ordinary Word's.
- **Only one edge returns zero:** the loaded drive from the field's element output into the recorded resonator. An
  unrecorded loaded ring would return the resonator's drive covector into `e`. Under the circulator, `e` is absorbed
  and the resonator hears `a`, so that edge's return is zero.
- **Everything else is the ordinary transpose:** every other locus, every contact and the boundary's energy books.
- **The pairing to prove** (M2's law test, with its Lean statement owed to #62): over one recorded Word from its
  actual received opening `x₀` (its carried change and remainders) to its end, for every admitted material
  variation `δθ`,
  `⟨ψ_end, δx_end⟩ = ⟨ψ_0, δx_0⟩ + Σ_ticks ⟨ψ_{t+1}, (∂_θ F_t) δθ⟩ + ⟨ψ, δ(split residual)⟩`,
  with `ψ` propagated by the conditional transpose and the lattice split's residual terms carried exactly.
- **Generated action is a different provenance.** Under `refine_released` the committed incident is the projection's
  decision, a function of the field's state over its fibre, not data. No derivative through that discrete decision is
  claimed. The action's consequence enters learning only as the comparison at its returned arrival.

### The decoded release becomes a committed continuation (M3, restored as a missing interface; Codex 114c0a1e)

- **No existing owner turns a character release into a native action.** `refine_released` takes a
  `ProjectionAuthority` for a scalar pressure. Its only public producer, `RecordedProspect::authorize`
  (`reference.rs:1192-1213`), and `project_pressure` (`:1176-1184`) both require a `TargetReceiving` readout, which
  R6 removes.
- `physical/action.rs` (a prepared source port with its actual world returning `p − q`) is a pressure-control owner
  at its own exact identity-chart, fixed-frame scope. It does not take a character release.
- **M3, then, is the lawful joined-decoder-to-continuation authority.**
  - `receiver::release` decides over the leaders of `R y` at the grain.
  - A Released class `ĉ` is committed as the transcript ring's next driven arrival, through the entrance's declared
    incidence, with release provenance (decision, fibre, clock and commit). A Hold commits no arrival.
  - **Its returned-comparison consumer.**
    - In teaching, it is the field's next pre-arrival face against the actual next transcript arrival.
    - In generation, a committed release is an admitted action, not new target truth (Codex 9bc6509f). A teaching
      comparison then uses only an actually returned receiver consequence at its own section, carrying that
      provenance: an exterior arrival that came back.
    - Feeding the field's own decoded label back and grading it as independent truth would be self-echo, and is
      refused.
    - With no returned exterior consequence, generation deposits nothing. Mutual comparison stays between
      participants.
  - Reading a character and scoring an exterior edit count is not this join. M8's edit count is only the evaluation
    reading of the emitted sequence.

### Material publication (existing owners at their certified scope)

- **Scope correction** (Codex f57dde1a). The existing chain publishes the **contacts'** `C`, `K` and `D` only.
  - `contact_only` (`word/continuation.rs:876` and after) admits `Channel` loci only, with no linear, receiving or
    landmark steps.
  - `ContactCut::prepare` (`:688-692`) requires every resonator operand unchanged.
  - The receiving rings' material is not published by this chain. Frozen recorded material is narrower again, and is
    never called acoustic resonator plasticity.
- **`C`, `K` and `D` of the contacts:**
  - the chain (Codex 9fe1e06b): `physical/contact.rs::communicate_contact` → `word.compare_contacts_landing` →
    `ContactCut` continuation → `resident.publish_reception` (`contact.rs:267-299`). A declared field receiver observes
    a full-tick native passage, then changes the reached `C`, `K` and `D` through the existing contact return. Native
    recording admission is barred at `contact.rs:134` (`admit_no_participating_world`);
  - `Word::return_contact` (`word/continuation.rs:454`): the pulled-back covector on the actual producing operands;
  - `FiniteDecrease`, admitted only if its re-read of the declared comparison from the Word's own opening is no worse
    classically and strictly better in one part;
  - `Constitution::first_reach` (`hnn.first-reach-split`).
- **The receiver `R`, the source ports and the pair outputs:** `physical.rs::PhysicalLearning`
  (`Receiving`, `SourcePorts`, `PairOutputs`; `physical.rs:38-41`, `:225-234`).
- **The scoped evidence:** the second publication moved one lattice cell in each of `C`, `K` and `D` and changed the
  later response in 8 realified coordinates (one fixture, two publications, one observation). The direct contact return drops `J_open`; the held-variation route carries it (M2 brief, "Existing solutions recovered").
- **`FiniteDecrease`'s bound and its scope** (`continuation.rs:1117-1133`).
  - The bound concerns the same declared source, opening and comparison, with full producing and candidate bindings.
    It does not prove a changed later perception or a continuation benefit.
  - `LandingRefusal::ChartedOperands` (`:1186-1187`) excludes lattice and split operands. The recording's pressure
    and state lattice is explicit (`recording.rs:273-279`).
  - So recorded speech needs **M2′**: the split, carried comparison and decrease law for charted operands, joined as
    their consumer. The exact-only fixture stays valid, and its guard stays.

## Clocks and correspondence

- **Native clocks.**
  - The recorded ring ticks once per sample, on the recording's continuing point (`Resident::recording`).
  - The transcript ring advances once per driven arrival.
  - Three clocks are bound separately (Codex c20a0b6e): the recording's `n`, the Word's ticks and the driven lift `τ`.
    A declared, possibly plural correspondence `α : k → n` joins them, and no sparse identity is assumed. That the
    navigator's lift advances once per recorded sample is not yet proved (M2 brief, J2).
- **Revised (Codex edb577fa): alignment is optional.** Unaligned utterances enter paired learning immediately, with
  their correspondence unresolved and kept (M8, extended to teaching). An alignment, where present, narrows the fibre,
  and its rights block only that annotation consumer. The joined field's acceptance holds at its fixed-recording scope
  only (M2 brief, "Reconciled").
- **Training correspondence, where an alignment exists** (declared, exterior lineage; M4):
  - Word alignment fixes each word's region interval. Word times plus the character order inside each word do not fix
    the characters' arrival times (Codex 114c0a1e).
  - So the correspondence inside a word stays **plural**: the word's characters arrive, in order, within its declared
    interval. The comparison reads the word's interval as one section with that monotone, unresolved placement, unless
    M4's boundary chart declares per-character times.
  - No unique native clock is inferred from word times.
  - Annotations enter only as the declared comparison schedule and as lineage (ingestion contract §2.6). The
    artifact's rights are pinned before use; until then the real-corpus step is blocked, not substituted.
  - The decoded consequence at that region is published before the character is ingested.
- **Evaluation correspondence** (native; missing interface M8):
  - With no alignment, the field releases or holds at each region by its release law, giving a native emission clock.
  - The emitted sequence is compared with the transcript by exact monotone matching (an exact edit count: matches,
    substitutions, insertions and deletions).
- **The whole output is shown:** every held utterance's emitted character sequence, released or not, together with
  its counts, even if the gate fails.

## Frame coherence under changing `C`, `K`, `D` and `R`

- **Publication.**
  - A publication increments the commit, and `forget_kept_reads` drops every kept read at the older commit.
  - A pending comparison then re-reads at the contemporary constitution, under the existing kept-read rule, and the
    re-read uses the contemporary operands.
- **The decoder.**
  - `R` is part of the constitution (`receiving_map`). Releases are read at the contemporary `R`, and a release read
    at an older commit is refused, not reinterpreted.
- **The source charts.**
  - The driven entrance binds the field's declared incidence (`encoding.rs:1285-1291`), which material publication
    does not change. A changed incidence refuses the entrance.
  - The recording's chart is its operands, lattice and coordinate, never deposited.
- **Units and the native prior** (corrected on Codex 114c0a1e).
  - `FiniteDecrease` compares the re-read before and after in one declared metric. That does not by itself settle
    feature-unit covariance, nor remove a prior-dominated direction.
  - The native constitution carries `NormalLaw` maps with their Gram `H` (`constitution.rs:437`, `:493`, `:502`,
    `:2111-2143`).
    - `with_prior` founds `H₀ = I`, whose scale is the features' amplitude unit: a prior `c² I` on features `c f` reads
      as `I` on `f` (Lean `HNN/ReceivingPrior`).
    - `with_scaled_prior` and `with_receiving_prior` (`:2172-2218`) found the declared scale.
    - `LocatedPrior` and `phase_statistics` also live in the law.
  - So the prior is the native `NormalLaw`'s founding scale in the features' amplitude unit, founded at the field's
    declared scale from the measured feature amplitude (the existing receiving-prior records). It is not a learning-rate
    knob, and not a matter of lattice and grain alone.
  - The `NormalLaw` state (maps, Gram, remainders, phase statistics) is retained in the resident and carried at
    remount (M7).
  - No external statistics are retained. Covectors are consumed by their publication or refused.
  - **A changed chart:** a change of a feature chart, under which the native Gram, phase statistics or covectors would
    need transport, is **bound and refused** until its transport exists. That transport belongs to M6, together with
    the chart enlargement.
- **The remount contents** (missing interface M7). A source-detached cold remount of the joined whole must carry the
  recording's continuing point (when it continues), the transcript's moment, `R` with its charts, the field's
  incidence, the current and its clocks, and the unresolved fibres.
  - `continuing_state` (`reference/passage.rs:25`) refuses a held recording and a receiving chart today. That refusal
    stays until the transport of both joins.

## Failure evidence: what is retained, and which consumer can use it

| Event | Retained | Consumer | Status |
|---|---|---|---|
| zero-alignment comparison (zero covector) | the receipt only | none; no direction exists | lawful; nothing to learn |
| a rejected alternative landing (the `FiniteDecrease` candidate inadmissible, or its continuation refused) | the original certified continuation on the same cut, **published** as actual material (`contact.rs:273-290`, `:296-299`); `landing.outcome` kept in the receipt; no second candidate | the existing consumer itself | existing at its scope |
| a rejected comparison (the whole comparison refused, no publication) | the blind carry (`contact.rs:304-307`); the refusal receipt | none | existing |
| no certified material move (no candidate and no certified continuation that moves) | the executed motion; the receipt | the first-reach split's finite candidate at its declared grain (`Constitution::first_reach`), within one pass | existing at its scope |
| ambiguous release (Hold, a plural fibre) | the executed motion; the fibre whole | the comparison at the face is defined whether or not released, so a Hold arrival still deposits through the same return | existing; the R6 law test checks it |
| an undeclared label (`EncodingError::Unencoded` at the entrance) | the refusal receipt | provisional chart enlargement under the retention contract's recoverability hypothesis (`ELEMENTARY_OBJECTS.md:815-830`) | **missing interface M6** |
| a refusal of the forward step | named; whether the recorded resident stays whole is `refine_recorded`'s to certify | — | owed |
| protocol or resource stop | the executed prefix; the last certified publication | none (INCOMPLETE) | lawful |

Printing an error is not learning from failure. Where the consumer is missing (M6), the relation is not closed, and
R6 says so.

## Dependency map (one acceptance)

| | Dependency | Existing owners | Missing |
|---|---|---|---|
| 1 | The recording's conditional pairing with carry and residual, a reached material publication and a changed later response | scatter law; `Word::return_contact`; `communicate_contact`; `FiniteDecrease`; `first_reach` | **M2**: the conditional transpose. **M2b**: recorded compare and deposit admission with the continuing point transported (`interaction.rs:35-65`, `contact.rs:134`), never by removing the guard. **M2′**: the charted-operand split, carried comparison and decrease law. A changed later response is shown by its own fixture, not inferred from `FiniteDecrease`'s bound |
| 2 | The target's state and clocks inside the relation: the joined field's frames, chart, statistics and covector handling as above | `DrivenEntrance`; the kept-read rule; `receiving_map` | **J1**: an explicit encoded-versus-pressure source-role join. `DrivenEntrance::found` demands one `field.sources` ring (`encoding.rs:1260-1262`), and `Word::admit_recording` requires the recording's ring in `field.sources` (`recording.rs:304-305`). The join declares each source ring's role, and its stream law and its input energy and clock provenance cover both |
| 3 | A unit- and frame-consistent prior: the material's declared lattice and grain | `FiniteDecrease`; `first_reach`; the lattice owners | none beyond 1 and 2 |
| 4 | A revisable entrance, residual founding, a recoverable future, and Hold teaching | retention contract; first reach | **M6** chart enlargement; **M8** the native emission and monotone comparison consumer |
| 5 | Output port, returned consequence, material change, later behaviour, and source-detached remount of the whole | `receiver::release`; `communicate_contact`; `refine_released` (scalar pressure only) | **M3** the joined-decoder-to-continuation authority and its returned-comparison consumer; **M7** continuing state with recording, receiving chart and `NormalLaw` state; **M4** the alignment chart (word intervals, plural within) and its rights |

## The decisive comparison (fixed before any run)

- **Units:** whole held utterances, from distinct dev-clean speakers.
- **Per utterance:**
  - the exact counts of correct pre-arrival releases (training schedule) and of edit operations (evaluation emission);
  - the summed comparison `Φ`, with its series.
- **Arms:**
  - **J:** the joined field taught on training speech and transcripts.
  - **T:** the same with zero pressure in place of the audio.
  - **X:** taught on audio whose 160-sample blocks are permuted within each utterance by a declared seed. This keeps
    duration and the multiset of blocks, and no other statistic is claimed.
  - **I:** the declared initial material, with no publication.
- **Hypotheses, as exact orderings per utterance:**
  - *H_content:* J's counts are strictly better than T's, X's and I's.
  - *H_geometry:* J's equal T's.
  - *H_block-structure:* J's equal X's.
  - *H_no-learning:* J's equal I's exactly.
  - *H_prior:* J's material moved, yet its counts equal I's. Moving is not success.
- No probability is claimed over correlated arrivals.
- The whole emitted output of every arm is shown.

## History (abandoned proposals, kept for the record)

- The acoustic-only loop (prequential news under learned, initial, scrambled and reversed material) as a first stage:
  abandoned. No audio-only capability is a prerequisite.
- Joining the transcript only after an acoustic loop passes, M3 as a later stage, and listening only after a gate:
  abandoned. All are inside the one acceptance above, and M3 is a missing interface of that acceptance.
- "The prior becomes the material's lattice and grain": withdrawn. The native `NormalLaw` prior scale governs.
- A unique character clock from word times: withdrawn. The within-word correspondence stays plural.
- "A failed update loses its covector, the honest cost of having no tape": withdrawn as a claim. It is replaced by the
  failure table, with its consumers and missing interfaces.
- "Zero response derivative of the whole boundary": withdrawn. Only the loaded-drive-to-element-output edge returns
  zero.
- "Spectrum preserved" and "duration artefacts excluded" for block permutation: withdrawn. Only duration and the block
  multiset are kept.
- R5 stays an optional regional association measurement, neither prerequisite nor substitute.
