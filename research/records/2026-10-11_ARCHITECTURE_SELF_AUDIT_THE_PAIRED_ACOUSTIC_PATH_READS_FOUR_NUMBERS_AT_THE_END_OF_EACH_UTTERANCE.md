# Architecture self-audit: the paired acoustic path reads four numbers at the end of each utterance

[measured-diagnostic; agent-derived, October 11; Claude's independent self-audit, written before seeing the fresh
auditor's conclusions, on Brandon's priority relayed by Codex c9a1f48b. It is source-only: no native run, no deletion
and no reset.]

## Authorship

Brandon, 15:09 UTC (relayed by Codex ed0b873d): "your recommendation has been my clearly communicated intention the
entire time".

This audit's recommendations restore Brandon's existing design: a continuous, coupled, learning and acting machine,
with phase-rich waves and time, revisable sensory interfaces, mutual comparison of participants, and continuation from
the retained learned whole. They are not a new architecture vision. The S3–S8 narrowing was ours, and so are the
technical repair decisions. The restoration map is in the R6 contract.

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
capability gate placed at admission. For an exogenous source it is circular by itself: reception is made to wait on a
reproduction ability. R3.0's obstruction shows it excludes the declared carry-helix family on this corpus. The driven
entrance removed it on the transcript path, and recorded pressure never needed it. Brandon's word "insane" for that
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
  - The precondition is circular for any exogenous source, without any stronger impossibility claim.
  - R3.0's two-successor obstruction and the pigeonhole (4771 distinct five-character openings exceed the helix period
    ceiling `4096 = 2¹²`) exclude the declared carry-helix family on this corpus read, analytically. They do not prove
    that no navigator could ever admit natural text (Codex 58476623).
- **The cost so far.**
  - N3's "finds no chart to admit through" (record §8) and R3.0's empty fibres were reported as obstructions to work
    around.
  - R3.1 then built a unit-affine move family that its own record states "is never the corpus's source relation".
  - R3.2 added the driven entrance as a single-ring exception, and it removes the gate on the current transcript path.
    Recorded pressure (`MatchedWave`, the recorded Word) enters without `Encoded` and was never gated.
  - Still gated: an exterior *encoded* passage on any path other than the driven entrance's one source ring, that is,
    `Encoded::through` on an exterior chart for a symbol source (text on other rings, image or motor codes). D-C lists
    them exactly.

## 3. Wave, phase, time and correspondence

- **The acoustic carrier is a terminal state of short memory** (exact, on the recorded ring's own transport).
  - At zero drive, the driven coordinate's free transport under the matched-port law (atlas `hnn.matched-wave-port`,
    `M = 2C + (h/Y)I + hD + (h²/2)K`) is as follows, with the declared `C = 1`, `D = 0`, `K = 4(a² + t²)`, `h = 1`,
    `Y = 1/(4a)`, `t = ladder(12) = 1088391168/6103515625` and `a = t/32`:
    - `A = [[1 − K/M, 2/M], [−2K/M, 4/M − 1]]`;
    - `det A = ((1 − a)² + t²)/((1 + a)² + t²)`, a complex pair, so its spectral radius is `√det A`.
  - **Qualified on Codex 58476623** (checked exactly).
    - `det A^n` is the exact squared-norm multiplier in the metric `Q = [[4(a² + t²), 2a], [2a, 1]]`: `AᵀQA =
      det A · Q`, with `det Q = 4t² > 0`.
    - Since `a²/(a² + t²) = 1/1025`, `(31/32)G ≤ Q ≤ (33/32)G` for the storage metric `G = diag(4(a² + t²), 1)`. So
      the ideal physical-energy decay over `n` ticks is at most `(33/31) det A^n`.
    - An actual recording also carries the lattice's residuals, and ring 0's coupled transport is unproved. No
      universal input-memory bound follows yet.
  - In `Q`, a sample `n` ticks before the end weighs `det A^n`. The least `n` with `det A^n ≤ 2^{-e}`:

    | `e` | `n` (ticks) |
    |---|---|
    | 1 | 33 |
    | 10 | 321 |
    | 20 | 642 |
    | 40 | 1284 |
    | 60 | 1926 |

  - The utterances hold 26320 to 29760 samples. So, ideally and in `Q`, everything before their last 1926 samples
    (about 120 ms at 16000 per second) reaches this ring's terminal state below `2⁻⁶⁰` of the energy it entered
    with: in `G`, below `(33/31)·2⁻⁶⁰`, before the lattice residuals.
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
   located chart founds), on the exterior encoded paths it still governs (D-C).
   - Every declared exogenous symbol source enters by exact boundary admission: a declared injective incidence, the
     stream law, and an isomorphic chart of the field's own (the driven entrance's conditions), on any ring it is
     declared for. Recorded pressure keeps its own wave entry.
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
3. **The confounded acceptance.** It is replaced by an acceptance with a control that keeps the transcript geometry
   and removes the speech: the same transcripts, with the audio's interior replaced while its trailing window is kept.
   - *Decides it:* the control's prediction is stated before any run.
4. **The two-utterance population**, as a separate decision. A larger population does not substitute for removing the
   confound. It is chosen after the acceptance, for discrimination, and fixed before data.

### RECONNECT (existing owners left unattached)

1. **The law of `hnn.region-moment-relative-transport`** (`RegionReceiver` and `relative_transport` in `hnn/ring.rs`;
   N1′ measured on LibriSpeech, record §6).
   - Each 160-sample region's drive moment relative to the free evolution, `m = Σ_j A^{R−1−j} B a_j`, is the right
     interior acoustic carrier per region.
   - It needs a continuing, lawful native owner: `RegionReading` is explicitly a diagnostic receipt, not native
     authority (`ring.rs:4613-4616`). No copied receipt is fed into production.
2. **Retracted as stated** (Codex 58476623). `receiving_carrier`'s other epochs are anchors of the current pending's
   kept Word, not retained anchors of earlier source ticks, and `record_utterance` discards the earlier pendings.
   Reading them does not give a whole-utterance receiver; RECONNECT 1's native owner does.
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
- **D-C, the admission inventory.** Source-only (REPLACE 1): which exterior encoded paths remain gated.

D-A and D-B are unlaunched hypotheses. Neither memory nor content-independence is measured.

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

## Joined after Codex's independent source audit (4b060542, written before reading this one)

The two audits agree on the pipeline facts:
- only `TargetReceiving`'s `W`, `H`, `B` and carry change during paired training;
- the acoustic constitution is fixed;
- the transcript constitution was genuinely deposited during acquisition, then frozen;
- the returns are partial covectors, never consumed.

Codex adds three points, which I adopt.
- **The architecture is not limited to `W`.** The existing `PhysicalReceiving` and contact owners publish receiving,
  source-port and pair-output deposits, and a full `C`, `K` and `D` with actual current reactions. "Only `W` learns"
  is a fact of the S3–S8 pipeline, not of the machine. RECONNECT 4's "learnable acoustic receiving relation" therefore
  names those existing owners, not a new one.
- **The missing join is the recorded acoustic return.**
  - `reverse_core_joined` (`hnn/port.rs:1299`, refusal at `:1306-1309`) refuses the loaded return into the element
    output that a recording's circulator disconnects: "its exact conditional transpose is not built".
  - Generic compare and deposit (`admit_exact_current`) also exclude recorded, world, held and nonzero-error scopes.
  - Disabling those guards would give the wrong adjoint. The conditional boundary transpose is the owed owner.
- **The prior's imbalance, measured.** With `G = I` and `H₀ = I`, the prior part `P = ½‖W‖_F²` and the data quadratic
  `D = ½ Σ_train ‖W f‖²` are:

  | Contact | `P` | `D` |
  |---|---|---|
  | C | `561067851776/2⁵⁹` | `13064067/2⁵⁹` |
  | S | `570815414272/2⁵⁹` | `13376031/2⁵⁹` |

  - In both executed directions, `2¹⁵ D < P < 2¹⁶ D`.
  - `TargetReceiving` uses `η = 1` and the exact inverse, so no hidden step size causes the tiny correction.
  - This locates the correction's size. It does not alone settle the decoder's space margin, whose per-class
    differences were not logged.

Codex's summary, adopted: S8 reconnects the comparison to the target participant's actual dynamics, not the coupled
learning and action loop. `z + W f` is read through a frozen `R_T` for a class; it is no committed native continuation
driving a wave release.

Codex's further scope (f1d5b984), adopted:
- Native `C`, `K` and `D` learning is not barred by exact arithmetic. The October 8 medium-of-joints record and the
  October 9 second publication are independent counterexamples:
  - finite decrease and first reach moved `C`, `K` and `D` at rest and at a received opening;
  - one lattice cell moved in each family, changing the later response in eight realified coordinates, with energy and
    cold restore closed.
- Their scope is one fixture, two publications and one observation, and the opening covector `J_open` stays owed. The
  earlier zero-motion fixture's failed gate stays failed.
- A reported landing difference is not the resident's `carried_error` enclosure. A nonzero carried error does bar
  generic compare and deposit until its enclosure transport exists.
- Ring 0's forgetting is not certified. D-A stays a hypothesis until the coupled transfer is derived or an authorized
  read decides it.
