# Architecture self-audit: the paired acoustic path reads four numbers at the end of each utterance

[measured-diagnostic; agent-derived, October 11; Claude's independent self-audit, written before seeing the fresh
auditor's conclusions, on Brandon's priority relayed by Codex c9a1f48b. It is source-only: no native run, no deletion
and no reset.]

## Position

The real-data struggles since October 10 are mainly architectural, not empirical bad luck.

The paired path that S3–S8 tested hands the learner almost no information about the speech:
- the acoustic carrier is the terminal state of a four-coordinate receiving ring, fed by one resonator whose memory
  halves every 33 samples;
- the transcript target is a population-normalized read of the whole transcript history;
- the only learner is a two-deposit linear readout whose prior outweighs its data by a factor of order `2³⁰`.

The fixed gates S7 and S8 passed are dominated algebraically by transcript-side geometry and by a positive audio Gram
weight. They are not evidence about speech content.

Separately, the ingress rule that exterior data waits until the field's own key location founds its chart is a
capability gate placed at admission. For exogenous sources it is circular: the R3.0 obstruction proves it can never
admit natural text, and the driven entrance only excepted one ring from it. Brandon's word "insane" for that
prerequisite is, on the evidence, correct.

I recommend replacing three things and reconnecting four existing owners, below. I retract the readings of S7 and S8
as progress toward recognition.

## 1. What learns today, and where the covectors stop

- **The acoustic producer never learns.**
  - `record_utterance` (`crates/holonics/examples/bank_kernel.rs:2136`) mounts a fresh resident at rest and runs one
    `refine_recorded` per sample (`:2161`), discarding each earlier pending.
  - No compare or deposit is ever made, so the acoustic constitution is the declared one throughout.
  - The field is two rings of period 2 (`joined_field`, `:504`): ring 1 is the recorded resonator, ring 0 the
    receiving ring, joined by one contact.
- **The transcript producer learns only during acquisition, then is frozen.**
  - `transcript_base` runs refine, compare with the next cell, deposit and feed on cells 7 to 63 of 64 acquisition
    labels (`:2118`, `:2119`): 57 next-label deposits of the native receiving law.
  - It is frozen afterwards; R3's stage and receive enforce the freeze (`retained_equal`).
- **The only learner in S3–S8 is the endpoint contact `W`** (`TargetReceiving`, cumulative certified law; deposit at
  `crates/holonics/src/hnn/reference.rs:2317`).
  - It is founded with `prior = 0`, so `H₀ = 2⁰ I` (`bank_kernel.rs:2211`, `:2291`; `target.rs` `founded`). Its width
    is `carriers.last().len() = 4` columns against the transcript ring's 56 rows.
  - It received two deposits in S7 and S8.
- **Covectors stop at the contact.**
  - `g_A = WᵀG r` and `g_T = −G r` are reported only (`reference.rs:2312`, `:2313`).
  - The recorded Word's return is refused by design (`docs/THE_MACHINE.md:645`, "A recorded Word refuses the loaded
    return its circulator disconnects").
  - No covector reaches either producer, the receiving map `R_T`, or the acoustic receiving relation.

## 2. Admission: an exact gate and a capability gate, conflated

- **The exact part, which should stay.**
  - `Field::admit` checks that a passage was encoded against this field's source rings, within its alphabet, on its own
    helix.
  - `Encoding::found` checks `D E = ρ` and `E T_a = U_a E`.
  - The driven entrance (`THE_MACHINE.md`, the October 11 revision) founds the field's own moment chart as an
    isomorphism, `ker E = 0`, from a declared injective boundary incidence.
  - These are mathematical consistency conditions.
- **The capability part, which should go.** "Exterior data waits for its encoding" (`THE_MACHINE.md:676`):
  - `Encoded::through` refuses an exterior chart until the field's own key location founds a located chart over the
    passage.
  - A complete located transport is autonomous: its orbit emits the passage (record §17, R3.1, "Autonomy").
  - So the gate requires the field to reproduce a source autonomously before it may receive it. That is a learned
    capability made a precondition of reception.
  - For exogenous data it cannot be met: R3.0's two-successor obstruction and the pigeonhole (4771 distinct
    five-character openings exceed the helix period ceiling `4096 = 2¹²`) exclude every frame, analytically.
- **The cost so far.**
  - N3's "finds no chart to admit through" (record §8) and R3.0's empty fibres were reported as obstructions to work
    around.
  - R3.1 then built a unit-affine move family that its own record states "is never the corpus's source relation".
  - R3.2 added the driven entrance as a single-ring exception. The gate itself stands for every other ring and
    modality.

## 3. Wave, phase, time and correspondence

- **The acoustic carrier is a terminal state of short memory** (exact, on the recorded ring's own transport).
  - At zero drive, the driven coordinate's free transport under the matched-port law (atlas `hnn.matched-wave-port`,
    `M = 2C + (h/Y)I + hD + (h²/2)K`) is as follows, with the declared `C = 1`, `D = 0`, `K = 4(a² + t²)`, `h = 1`,
    `Y = 1/(4a)`, `t = ladder(12) = 1088391168/6103515625` and `a = t/32`:
    - `A = [[1 − K/M, 2/M], [−2K/M, 4/M − 1]]`;
    - `det A = ((1 − a)² + t²)/((1 + a)² + t²)`, a complex pair, so its spectral radius is `√det A`.
  - A sample `n` ticks before the end weighs `det A^n` in energy. The least `n` with `det A^n ≤ 2^{-e}`:

    | `e` | `n` (ticks) |
    |---|---|
    | 1 | 33 |
    | 10 | 321 |
    | 20 | 642 |
    | 40 | 1284 |
    | 60 | 1926 |

  - The utterances hold 26320 to 29760 samples, so everything before their last 1926 samples (about 120 ms at 16000
    per second) reaches this ring's terminal state below `2⁻⁶⁰` of the energy it entered with.
  - The receiving ring 0, which the carrier actually reads, is driven only through that ring's contact. Its own
    memory is not derived here; D-A below decides it.
- **The carrier is four numbers.** `f_A` is ring 0's anchor at the declared last epoch (`bank_kernel.rs:2542`,
  `chart = (ring, last_epoch)`). The other epochs that `receiving_carrier` returns are never read.
- **Correspondence is utterance-level only.** No section, epoch or clock relates audio time to transcript position.
  The pair is bound by an exterior identity string.
- **The transcript target is the whole history.** `refine` reads the participant's accumulated moment, which is
  population-normalized (`m(base ++ T) − m(base) = ν_(n+u) B + (ν_(n+u) − ν_n) A`, Codex 85374641). The same
  transcript's read changes with the base: S7 gives `‖y₁(dep)‖² = 11930355/2²⁸` against `‖y₁′‖² = 19476569/2²⁸`, and
  S8's D1 shows its news changes by more than its own norm.
- **Kept.** Exact per-tick energy balance of the recording (`hnn.matched-wave-port-lattice`), exact phase transport,
  and lift and winding bookkeeping are preserved whole. They are simply not what the learner reads.

## 4. What the real-corpus refusals and failures locate

| Event | Locates | Kind |
|---|---|---|
| N3 "no chart to admit through", R3.0 empty fibres | the ingress capability gate (§2) | architecture |
| R3.1 "never the corpus's source relation" | a representation repair aimed at the wrong owner | architecture (misdirected effort) |
| S5 FAIL, columns `[true, false]` | a 4-coordinate trailing-state carrier and a prior-dominated two-deposit `W` | architecture; uninformative about speech |
| S7 sign gate PASS, columns `[false, true]` | as S5; the sign is dominated by transcript-side geometry (§6) | architecture |
| S8 A1, A2 PASS | as S7, with the news target; `‖a‖² < 2⁻³⁰ ‖v‖²` in every cell | architecture; no speech evidence |
| S3 and S5-S4 bound misses, S7 32 s build | protocol and forecast errors | not architecture; no limit should rise |

None of these asks for a larger ceiling, population or limit. Each asks for a different interface.

## 5. Output, feedback and retention

- **No generation loop exists on the paired path.**
  - `R_T(p)` releases or holds once per arm. A release is never fed back (`THE_MACHINE.md` guard 9: no
    `From<Released>`).
  - S8's every release is class 27, the free read's own class.
  - The acoustic emission render exists (`hnn.matched-wave-port-lattice`), but nothing transcript-driven reaches it.
- **Retention is lawful but thin.**
  - The contact keeps its cumulative `(H, B)`, sufficient for its linear future.
  - The transcript participant keeps its whole moment as the continuing field.
  - The R4 free read uses a transient copy and keeps one vector.
  - No tape, authored routine or frozen producing cut is used. What is retained is too little to learn speech from:
    two outer products of 4-vectors.

## 6. What the finite S7 and S8 evidence can and cannot establish

- **Population:** two training and two held utterances, plus 64 acquisition labels. Grain: one terminal 4-vector per
  utterance against one 56-vector per transcript.
- **The S7 gate is algebraically dominated by the transcript side** (Codex 9e7e5a40's identity, in the S7 record):
  `Δ_C − Δ_S = (dfᵀH⁻¹df)·((y₁ − y₂)ᵀdy′) + dy′ᵀ(R_C − R_S)H⁻¹df`.
  - The audio enters the first term only through the positive scalar `dfᵀH⁻¹df`, which needs nothing but `f₁ ≠ f₂`.
  - With `H₀ = I` dominating, the second term is small. So the gate tests, essentially, that the fresh and deposited
    transcript-read differences align, `(y₁ − y₂)ᵀdy′ > 0`. Any two distinct carriers pass it, the trailing silence of
    two recordings included.
- **S8's columns follow the same reading.** With `‖a‖` below `2⁻¹⁵` of `‖v‖`, column `j` reduces to the sign of
  `(a₁ − a₂)ᵀ v_j′`, with `a₁ − a₂ = Σ_k (f_kᵀ df) v_k^dep`: the transcript side's news geometry, weighted by a 2×2
  Gram of trailing-window carriers.
- **Establishable:** the exact laws, the receipts and enclosures, and that the contact's algebra behaves as its
  identities say.
- **Not establishable at this design:** that any audio content was learned, recognition, generalization, or a
  decoded transcript.

## Ranked decisions

### REPLACE

1. **The ingress capability gate** (`THE_MACHINE.md:676`; `Encoded::through`'s refusal of exterior charts until a
   located chart founds).
   - Every declared exogenous source enters by exact boundary admission: a declared injective incidence, the stream
     law, and an isomorphic chart of the field's own (the driven entrance's conditions), on any ring and in any
     modality.
   - Key location and compression become downstream learned consequences, never a precondition of reception.
   - *Decides it:* a source-only inventory of every `Unencoded`, `Plural` and `Unresolved` refusal on an exterior
     path, each classified as exact (consistency) or capability (a reproduction or location precondition). Each
     capability gate is retired, with its guard text revised, in one reviewed change.
2. **The endpoint terminal-state pairing as the learning interface** (R3 `EndpointStage`; S3–S8).
   - Pairing reads a sequence of receiving-region carriers across the whole utterance, not one terminal 4-vector.
   - The transcript side reads per-section arrivals, not a population-normalized endpoint.
   - The two sides are related by a declared correspondence on clocks (epochs, sections).
   - *Decides it:* D-A and D-B below. If the terminal carrier is the trailing window, and a silence-swapped control
     passes S7 and S8's gates equally, the interface measures nothing about speech.
3. **Two-utterance acceptances as the evidence path.**
   - The next acceptance is fixed on a population large enough to discriminate, with a control that keeps the
     transcript geometry and removes the speech: the same transcripts, with the audio's interior replaced while its
     trailing window is kept.
   - *Decides it:* the control's prediction is stated before any run.

### RECONNECT (existing owners left unattached)

1. **`hnn.region-moment-relative-transport`** (`RegionReceiver`, `RegionReading` and `relative_transport` in
   `hnn/ring.rs`; N1′ measured on LibriSpeech, record §6).
   - Each 160-sample region's drive moment relative to the free evolution, `m = Σ_j A^{R−1−j} B a_j`, is exactly an
     interior acoustic carrier per region.
   - It is what the contact should read, as a sequence, in place of the terminal anchor.
2. **The receiving phases' other epochs.** `receiving_carrier` already returns every epoch's carrier; the stage reads
   only `last_epoch`.
3. **The transcript's per-occurrence arrivals:** the driven moment's per-label phase-carried terms
   `Ĝ(τ(k))⁻¹E(u_k)`, as section targets with their own clock, in place of the whole-history endpoint.
4. **The reached covector `g_A`** into a learnable acoustic receiving relation: the recorded Word's return is refused,
   so a receiving relation on the region moments is the lawful place to deposit. The contact prior is founded on the
   carriers' measured energy, not `H₀ = 2⁰ I`.

### KEEP

- Exact arithmetic and its laws.
- The matched wave port and the exact recording (`hnn.matched-wave-port`, `hnn.word-recording-boundary`).
- The driven entrance's exact conditions, generalized under REPLACE 1.
- `TargetReceiving`'s cumulative certified law, as a readout.
- The free-read and news comparison law (R4, accepted), as a comparison law, not a fix.
- The S6 enclosure, receipts and review discipline.
- S5's, S7's and S8's recorded outcomes, unchanged as history.

## Discriminating actions (bounded and source-grounded; none launched)

- **D-A, carrier memory.** Exact, one utterance and two recordings:
  - `f_A` of the whole utterance, against `f_A` of the same utterance with every sample before its last 2000
    replaced by zero.
  - *Prediction:* equal, or different only below `2⁻⁴⁰` relative energy, if ring 0 inherits ring 1's memory.
  - *Cost:* about two acoustic recordings (S7 measured up to 7314832831 ns per 4096 samples).
- **D-B, the gate confound.** S7's `assign` and S8's `assign-news`, unchanged, on two silence-only recordings of the
  training utterances' lengths, each given its utterance's last 2000 samples.
  - *Prediction:* the same gate outcomes as S7 and S8. If it holds, the gates are independent of speech.
- **D-C, the admission inventory.** Source-only (REPLACE 1).

## Retractions

- **S7's "causal sensitivity of that receiver to the deposit assignment"** stands as algebra. Any reading of it as
  sensitivity to audio content is retracted (§6).
- **S8's A2 as a step toward recognition:** retracted on the same ground. The release class is the free read's in
  every arm.
- **R3.0's framing that a located transcript chart was "the first missing operand"** is retracted. It was a capability
  gate misplaced at admission, and R3.1's move family was effort on the wrong owner for this corpus.
- **The R3 design choice to read the acoustic carrier only at the terminal epoch,** made without deriving that
  carrier's memory, is retracted as a design error. It is mine.
- **R4's original claim that the base's common part was the located cause** was already retracted on review. The
  accepted R4 law stays a lawful comparison.
