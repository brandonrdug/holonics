# R5 contract, proposed: paired reception reads region moments across the whole utterance

**R5 is optional** (Codex b19a3e64, ed0b873d). This frozen regional association is neither a prerequisite for nor a
substitute for restoring Brandon's design (the R6 contract).

**Scope, revised on the independent audit (Codex 2416e9c5).** R5 is a *regional association measurement* contract. It
is not the architecture's replacement. It improves temporal coverage and measures whether acoustic content is
retained, but it keeps:
- only `W` learning, with `g_f` reported only;
- a frozen acoustic boundary;
- predeclared aligned-phone targets;
- no participating output or action.

Those are its stated limitations, not repairs. The architectural replacement is the direct regional forward relation
with the conditional return (M2), material publication (`PhysicalReceiver`) and decoder and action participation (M3),
in one relation. Deferring M2 and material learning to a later contract while presenting R5 as the replacement would
repeat the disconnected loop the audit found. The replacement contract is written after the audit synthesis, and R5's
M1 is its first foundation.

[proposal; agent-inferred, October 11; Claude, from the self-audit
([record](2026-10-11_ARCHITECTURE_SELF_AUDIT_THE_PAIRED_ACOUSTIC_PATH_READS_FOUR_NUMBERS_AT_THE_END_OF_EACH_UTTERANCE.md))
and Codex's independent source evidence (4b060542, f0ee3139, 4c8ebec2) on Codex's steering 71f4b2fa. It is
source-only: nothing is built or run before the independent audit's synthesis.]

## The qualifications carried in

- **The memory table holds in `Q`, not in the storage metric.** `AᵀQA = det A · Q`, and the physical metric `G` needs
  the factor `33/31` and the lattice residuals. Ring 0's memory is unproved.
- **The autonomy obstruction is family-scoped.** The driven entrance already removed autonomous reproduction from
  the transcript's ingress (Codex f0ee3139).
- **`RegionReading` is a diagnostic receipt, not a native source.** A current Word's epochs are not whole-utterance
  reception.
- **"Only `W` learns" describes the S3–S8 pipeline, not the machine.** `PhysicalReceiver` (`hnn/physical.rs:38-41`:
  `Receiving`, `SourcePorts`, `PairOutputs`) publishes field material. `wave::PhysicalReceiving` (`W_phys`) is an
  external certified readout that moves no material.

## 1. Where regional, phase-rich information enters, and what survives each restriction

| Stage | Owner | What survives | Kind |
|---|---|---|---|
| pressure `a_t` at the matched port, every sample | `MatchedWave`, `Word` recording (`hnn.word-recording-boundary`) | the exact incident wave, with its energy balance per tick | native, physical boundary |
| one ring's state `x_t = (u_t, w_t)` per tick | the recorded ring, or the scalar lattice kernel (`hnn.scalar-lattice-kernel`) | that ring's band, with its phase | native |
| **today:** ring 0's anchor at `last_epoch` of the last pending (`bank_kernel.rs:2542`) | `receiving_carrier` on one `joined_field(12)` | four real coordinates. Ring 0's terminal memory is unproved. The recorded source ring's ideal `Q`-metric decay is separate evidence, not this carrier's bound | **retire as the learning interface** |
| **proposed:** region moment `m_{g,r} = x_{g,end(r)} − A_g^{R} x_{g,start(r)} − e_{g,r}`, with `R = 160` | the law of `hnn.region-moment-relative-transport`, under a native continuing owner (missing interface M1) | each region's whole drive moment in band `g`, relative to its free evolution, with its phase | native once M1 exists; today a diagnostic receipt |
| carrier per region `f_r = (m_{1,r}, …, m_{24,r}) ∈ ℚ⁴⁸` | the 24 declared rings `ladder(b)`, as in N1′ | the utterance's whole interior, region by region and band by band | native (M1) |

What survives: every region of the utterance, in 24 bands, each as an exact moment with its phase. What is restricted:
- frequency, to the 24 declared bands;
- time, to the 10 ms region grain (each moment summarizes its region exactly, with no interior order beyond the
  moment);
- correspondence, to the declared comparison targets in §3.

## 2. Which operators receive the comparison covector and deposit

- **Learns, in R5's decisive read:** one `TargetReceiving` readout `W : ℚ⁴⁸ → ℚ^{|K|}`.
  - It uses the exact cumulative certified law, `H′ = H + f fᵀ`, `B′ = B + q fᵀ`, `η = 1`, with the exact inverse.
  - It deposits on training regions only.
  - Its prior is founded on the carriers' measured energy, by a declared rule (missing interface M5), never `H₀ = 2⁰ I`
    against carriers far below it. The measured `2¹⁵ D < P < 2¹⁶ D` of S7 and S8 is the failure this repairs.
  - Validity condition, reported: the data quadratic exceeds the prior part, `D > P`.
- **Physical boundary conditions, which do not learn:**
  - the recording boundary (matched port and circulator), because its return's conditional transpose is not built
    (`port.rs:1306-1309`) and disabling the guard would give the wrong adjoint (missing interface M2);
  - the driven entrance's labels, which are primitive boundary coordinates.
- **The reached return, stated whole:**
  - `g_W = G r fᵀ` is deposited through the law.
  - `g_f = WᵀG r` reaches the region carriers and is reported only. No upstream owner consumes it in R5, and none is
    assumed.
  - Field-material learning (`PhysicalReceiver`'s `SourcePorts` and `PairOutputs`) is the next contract. Its
    recorded-resident admission is barred today (`reference/interaction.rs:35-65`) and needs M2.

## 3. Coherent frames under evolving constitution, clock and phase

- **Each region moment is in its own ring's frame, relative to that ring's free transport over the region.**
  Consecutive regions relate by the existing relative transport (`m_{r+1}` against `A^R m_r`), read in integers.
- **The carrier's clock is the region index.** It is an epoch at the receiver's section, 160 ticks each, counted
  natively from the recording's continuing point (`Resident::recording`), not from an exterior timestamp.
- **The acoustic producer is fixed under R5,** so no rebase is needed. A future learned receiver material (the next
  contract) must bind each carrier to the commit it was read at, as `receiving_carrier` does, and refuse otherwise.
- **The comparison target `q_r` is declared at the receiver's face.** It is the indicator of the phone class `c(r)`
  that the forced alignment places over region `r`. That is exterior estimated annotation, admitted only as a declared
  comparison target and as lineage (ingestion contract §2.6), on training regions, with the artifact's rights pinned
  before use (§3; missing interface M4).
- **The transcript participant is not in R5's decisive read.** That removes the transcript-geometry confound by
  construction; its rejoining is the next contract.
- **No frozen producer cut and no replay.** Each region's moment is read once as the recording passes. The readout
  keeps only `(H, B, W)`.

## 4. Failures and what they retain

- **Resource or protocol stop** (the S6 deadline or the memory cap): INCOMPLETE. The regions already received keep
  their deposits in `(H, B)`, the partial receipt is reported, and no limit is raised.
- **Mathematical defect** (a refused region identity, a wrong width, a nonconsecutive region, a failed consumer
  equation): refused whole. The readout is unchanged, the receipt names the defect, and a forward refusal keeps the
  resident whole (`physical.rs:260-275`, `prediction.rs:3600-3605`).
- **Learning failure:** corrected on Codex 2416e9c5.
  - `TargetReceiving`'s carried-step refusal (`CarriedStepRaises`) refuses the arrival whole and does not absorb `H`
    and `B`. Only a statistics-only arrival (`a = 0`) is absorbed.
  - `PhysicalReceiver`'s preservation of an already executed blind carry on a comparison refusal is a different owner
    and scope.
  - A refused learning step keeps the readout unchanged and is not absorbed. The direct return of
    `TargetReceiving::receive` (`target.rs:347-464`) is `CarriedStepRaises` with the cumulative objective's before,
    ideal and carried values only. The vector residual and the `TargetStep` are not returned on that error. A residual
    receipt must come from its own owner, the caller's comparison computed before the deposit (as `EndpointReceipt`
    does), and is named as such.
  - Shape and identity refusals preserve the readout, not automatically the whole recording resident.
    `PhysicalReceiver`'s source-checked semantics are a different admitted scope.
- No tape is kept. Richer retention of a refused arrival's partial residual would need its own future-sufficient law,
  and none is claimed.

## 5. Release, action and feedback

- **In R5's decisive read, each held region's class release is read and compared, and nothing is fed back.** The read
  answers whether speech content is retained at all, before any loop is built on it.
- **The existing action owner:** `refine_released` (`reference.rs:1930-2007`, consumed at `bank_kernel.rs:1837`)
  commits a projected pressure as the next recorded tick. Its R2 benefit failed, and that failure stays recorded.
- **The next contract's loop,** for which R5 is a precondition:
  - A released class enters its participant as a declared action with its clock (missing interface M3, a released
    arrival through the driven entrance with release provenance).
  - That replaces guard 9's blanket exclusion of release feedback with a declared action relation, not a type cast.
  - The reached comparison at the next section returns into the readout.

## The forward-and-return path and its consumer equations

```
per ring g (24), per tick t:  x_{g,t+1} = A_g x_{g,t} + B_g a_t (+ the lattice split, carried)
per region r (R = 160):       m_{g,r} = x_{g,end} − A_g^R x_{g,start} − e_{g,r}     [the existing identity, checked]
carrier:                      f_r = (m_{1,r}, …, m_{24,r}) ∈ ℚ⁴⁸
prediction:                   p_r = W f_r;  r_r = p_r − q_r;  Φ_r = ½ r_rᵀ G r_r
deposit (training regions):   H′ = H + f_r f_rᵀ;  B′ = B + q_r f_rᵀ;  W′ by the exact certified step
release (held regions):       receiver::release over the leaders of p_r at the grain → ĉ(r) or Hold
return:                       g_W = G r_r f_rᵀ (deposited);  g_f = WᵀG r_r (reported)
```

## The decisive real-data comparison (fixed before execution)

- **Hypotheses:**
  - H_content: the region moments carry phone content that a learned readout recovers on unseen speakers.
  - H_artefact: any above-baseline read comes from position, duration or utterance-level artefacts.
  - H_prior: the read is prior-dominated.
- **Population.** Fixed from metadata before reading, and only once the alignment's rights are pinned:
  - training: utterances of train-clean-100 speakers not seen before, ascending by (sample count, id), with
    alignments;
  - held: dev-clean utterances of distinct speakers.
  - Its size is fixed by the cost projection below, never chosen after reading.
- **Arms**, all on the same held regions:
  - **A, real:** each held region's own carrier.
  - **C1, shuffled target assignment:** `W` is trained on training regions whose phone labels are reassigned among the
    regions of each utterance. That keeps the label frequencies and breaks the acoustic correspondence. It is distinct
    from a consistent global relabelling, which is a gauge.
  - **G, consistent global relabelling (an invariance check, not a control):** every phone class is renamed by one
    permutation throughout. It is predicted to preserve conduct exactly, up to the renaming.
  - **C2, carrier-shuffled held:** each held region is read with the carrier of another region of the same held
    utterance, drawn by a declared seed. That keeps the utterance and its duration, and breaks the region's content.
  - **B, majority:** the training majority class.
- **Fixed acceptance**, on declared independent units (revised: neighbouring regions and phones are dependent, and a
  control rate estimated on the same held population is no known Bernoulli probability).
  - The units are whole held utterances, each from a distinct speaker.
  - In every held utterance, A's exact count of correct releases exceeds each of C1's, C2's and B's, and G reproduces
    A up to the renaming.
  - The readings are exact counts and orderings per utterance. No tail probability is claimed. An exact conditional
    comparison would be stated only with its exchangeability law justified, and none is claimed here.
- **Validity, reported and not a gate:** `D > P` for `W`; every series in the log.
- **Contrasting predictions:**
  - H_content: A well above C1, C2 and B.
  - H_artefact: A near C2 (C2 keeps the utterance-level artefacts).
  - H_prior: A near B, with `D < P`.
- **Before any read:** D-A, the carrier-memory check of the self-audit, on one utterance, decides ring 0's memory and
  so retires the terminal-state interface on evidence.
- **Cost.** N1′ measured 168568516890 and 225717424850 ns for 24-ring region reads of single utterances on 12 threads.
  The projection is fixed from those per-utterance units before launch, and the population size follows from it.

## RETIRE and REUSE

- **RETIRE**, as learning interfaces once R5 lands:
  - R3 and R4's endpoint terminal-state pairing (`EndpointStage` on `last_epoch`), and the S3–S8 example modes built
    on it (`pairs`, `swap`, `assign`, `assign-news`);
  - the guard-9 capability gate on any remaining exterior encoded path (D-C).

  The code goes by explicit deletion in the change that replaces it. R3.1's unit-affine family stays as a terrain
  representation and is never cited for the corpus.
- **REUSE:**
  - the matched wave port and recording;
  - the scalar lattice kernel and the region-moment law;
  - `TargetReceiving`'s exact law;
  - `receiver::release`;
  - the driven entrance;
  - R4's news law, as a comparison for the next contract;
  - `PhysicalReceiver`'s failure semantics;
  - `refine_released`, with its failed benefit kept;
  - the S6 enclosure.

## Missing interfaces

| | Interface | Why it is missing |
|---|---|---|
| **M1** | A native continuing region-moment source | region moments bound to one consumed kernel passage, read from the kernel's own continuing state and remainders, with no editable receipt as input |

M1, in detail (Codex f1d5b984). It is a resident-coupled receiver and return on the same source and clock, with the full
residual. It carries `RelativeTransport`'s whole decoder contract:
- the material and the coordinate;
- each region's extent and absolute anchors;
- rest, start and stop;
- the branches and the grain;
- the all-rings joint PCM fibre.

A whole winding is not read. Classified ratios or copied `RegionReading` receipts would lose that contract, and would
not repair the terminal pairing.
| **M2** | The recorded boundary's conditional transpose | owed at `port.rs:1306-1309`; needed only for learning upstream of the carriers |
| **M3** | A released arrival as a declared action through the driven entrance, with its clock and release provenance | the next contract's loop |
| **M4** | Alignment ingestion as declared comparison targets at the boundary codec | rights pinned, lineage kept, training regions only |
| **M5** | The readout prior founded on the measured carrier energy by a declared rule | replaces `prior = 0` |

Every one is checked against text, image, acoustic and motor: M1's law is a ring's region moment of any drive, and M4
is a boundary codec. Nothing modality-specific enters the objects.
