# M2 brief: the recorded conditional return, its admission and its publication join

[brief; agent-inferred technical decisions, October 11; Claude, integrating the mathematical reviewer's equations
(Codex 7736f347) with three read-only source traces. This is a source-only brief for the R6 contract
([record](2026-10-11_R6_CONTRACT_THE_RECORDING_IS_A_PARTICIPATING_WORLD_AND_ITS_LOOP_CLOSES_THROUGH_MATERIAL_AND_ACTION.md)),
dependency 1. No code, build or run before the coordinator's go. It restores Brandon's continuous coupled design (R6,
"Authorship").]

Paths are under `crates/holonics/src/hnn/`, at HEAD `4b76ce2c0`, whose source is unchanged since `52296acf9`.

## What exists, exactly

- **The recorded forward tick** (`word.rs:2641-3032`; `word/recording.rs:1-25`, `:287-374`, `:572-603`).
  - The scatter takes `(a, b, e)` to `(e, a, b)`. The drive `a·e_coordinate` is exact and unsplit, and its remainder
    is frozen at the opening (`word.rs:2701-2703`).
  - The resonator steps on the port's own state lattice (`:2697-2715`; `ring.rs:1598-1750`), with
    `b = drive − (2/Y)ω` (`ring.rs:1690`).
  - Only `b → storage` is split, on the field's transient lattice (`word.rs:2724-2725`).
  - `e` goes only into the circulated pair and the books (`:2737-2742`). Contacts read the junction's outgoing waves,
    not `e` (`:2851-2951`).
- **The reverse sweep** (`port.rs:1299-1834`).
  - It is refused first, at `:1308` (`admit_unrecorded`, `recording.rs:398-403`). Every pull-back route reaches that
    refusal, and so does `return_observed_receiving` (`word/action_return.rs:43`).
  - For an unrecorded loaded ring, the resonator reverse runs at `:1482-1558`, and the edge into the element output is
    `element_output_bar[r] = drive` (`:1559-1562`).
  - Every split in the reverse uses the field's lattice (`:1327`).
  - The opening dual is dropped: the return stops at the opening (`word.rs:72`; `word/continuation.rs:46-48`, `J_open`
    owed under #73).
- **The publication chain** (`physical/contact.rs:124-313`).
  - `communicate_contact` admits through `admit_no_participating_world` (`:130`), which refuses a recording, and
    `admit_exact_current_point` (`:131`).
  - It opens `Word::open_source_exact_received` on `Operands::exact_at_cut` (`word.rs:1842`).
  - Then `compare_contacts_landing` (`:267`), then `ContactCut`, then `publish_reception` (`:292-297`).
  - The comparison covector is `R⁻¹dR` at the face (`ratio.rs:467-485`). `return_contact` (`continuation.rs:454-476`)
    and `compose_contact` (`reference.rs:4408-4412`) form `C̄`, `K̄` and `D̄`.
  - Certification: `FiniteDecrease` (`continuation.rs:1117-1521`), `first_reach` (`constitution.rs:6672-6685`) and
    `CommittedReach` (`:7097-7146`).
  - `contact_cut` requires a native source (`continuation.rs:388-448`).
- **The cold state** (`reference/passage.rs:25-190`; `constitution.rs:9450-9480`).
  - What is saved: the whole passage, which is the constitution (with every `NormalLaw`: Gram, chart, carries, located
    prior and phase statistics), the charts, the address register, the aeon, the ledger, one moment, the lift and the
    carried change.
  - `continuing_state` refuses:
    - a held recording (`interaction.rs:62-66`). `RecordingCarry` has no serializer (`recording.rs:103-111`).
    - a receiving chart (`passage.rs:27-29`). Publication sets one (`interaction.rs:393`), so every published
      `PhysicalReceiver` resident is refused.
  - The second publication's own cold path (`physical_communication.rs:1391-1440`) carries only constitution and
    carry. Its 8-coordinate later change is printed, and only `compared_changed > 0` is asserted (`:3133-3143`).
- **No test combines a recorded resident with a constitution compare, deposit or publication.** The refusal test
  `recording.rs:341-360` covers `refine` and `continuing_state`.

## The law (the reviewer's equations, at their consumers)

**Precision** (Codex c90efeee). The column from the absorbed `e` into the recorded state and its reflection is zero.
The reflected `b` row is zero only after the recorded point, material and pressure variations are restricted to zero; in
a full boundary transpose it depends on the recorded state and on `a`. A blanket zero adjoint for the source ring is
invalid, because the recorded source's junction outgoing waves still reach endogenous contacts.

**Provenance.** At reception, the recorded pressure is exterior data: `δa = 0`. The recorded resonator's material and
its actual recorded opening and remainders are fixed, and the recorded ring's storage is excluded from deposition
(`Π_int′`). Hence `δb = 0` for every admitted material variation.

**Transpose of the scatter.** `Sᵀ(λ_e, λ_a, λ_b) = (λ_a, λ_b, λ_e)`.
- The field carrier's costate `λ_b` routes to the resonator's output.
- The loaded drive's costate routes to the exterior `a`, never to `e`.
- `e`'s costate is zero exactly when the declared objective reads only the receiver's face, and not the absorbed
  output or the boundary work. If boundary work were differentiated, `δW_boundary = −(hY/2)⟨e, δe⟩ ≠ 0`.

**The conditional transpose at a recorded ring `r`** (the change to `reverse_core_joined`):
- `element_output_bar[r] = 0`, the only zero-return edge. It is lawful because `e` is a forward dead end, and with a
  remainder inside its cell, `carry(0, r) = (0, r)` (`chart.rs:837-847`).
- The resonator reverse block (`port.rs:1482-1558`) is not run for `r`. Its only consumer is the exogenous pressure.
  So the port-lattice versus field-lattice carrier mismatch, and the absent recorded drive split, are never reached by
  a material covector. `b̄_r = storage_bar[r]` is the reflected output's costate. The pressure-side `λ_a = λ_b + hν` needs the recording's
own carrier, and under the fixed scope neither is a deposited material return. Running that reverse would
  need its own port-lattice carrier.
- The source ring's junction, outgoing and contact paths keep their ordinary reverse, because their arrivals from the
  field are endogenous. Zeroing the whole source ring would be wrong.

**The certificate is finite and exact, never a derivative of rounding.**
- *Split:* `y = A x + r_old − r_new` gives `Δy = A Δx + ΔA x′ + Δr_old − Δr_new`. With
  `λ₋ = Aᵀλ₊ + k_old − k_new`, the pairing gains `λ₊·(Δr_old − Δr_new) − (k_old − k_new)·Δx`.
- *Solve:* for `M q = r + ε` (with `ε` the executed solve and split defect), a candidate `M′ q′ = r′ + ε′`, and the
  executed return `ν` with `d = Mᵀν − λ`:
  `λ·Δq = ν·(Δr − ΔM q′ + Δε) − d·Δq`.
- *Opening:* the continuing received opening contributes `ψ₀·Δx₀`.
  - The held crossing: `Cw = π` and `C′w* = π` give `C(w* − w) = −ΔC w*`.
  - The opening split: `ŵ* + ρ_new = w* + ρ_old`. The current opener starts the ordinary split remainder at zero.
  - The pairing includes both the held-crossing term and the opening split's difference. The missing `J_open` stays a
    declared limitation of the proposal, certified by the finite re-read of the actual held-opening objective, and is
    never called its true gradient.
- *The whole finite trajectory,* for a held exterior `a`:
  - `Δx_{t+1} = A_t Δx_t + z_t`, with `z_t = ΔA_t x′_t + ΔB_t a_t + Δe_t`.
  - The executed adjoint is `λ_t = A_tᵀ λ_{t+1} + g_t + d_t`, with `g_t` the actual receiving seed and `d_t` the
    chart and adjoint split defect.
  - Then `Σ_t g_t·Δx_t = λ₀·Δx₀ + Σ_t λ_{t+1}·z_t − Σ_t d_t·Δx_t`.
  - `Δe` includes the chart and every primal split. The local solve identity avoids reconstructing an ideal global
    `A`.
  - No cancellation between independent per-tick certificates is permitted.
  - These are derived identities, not yet Lean-checked recorded joins.
- *The material terms:*
  - An applied factor move `H`, after the factor carry, gives `ΔC = F Hᵀ + H Fᵀ + H Hᵀ`. `K` carries the fixed
    signature `Σ` in all three terms, and `D` is analogous. The actual published `H` is used, never `η d`.
  - `compose_contact` reads `C̄ = Σ 2ν(w − ω)ᵀ`, `K̄ = −h Σ ν(u + hω/2)ᵀ` and `D̄ = −h Σ νωᵀ`. The conditional
    transpose supplies `ν` on those actual producing ticks.
- *The carried recording tick, explicit* (Codex 1dd9a460; linear passive frozen recorded material, `h` and `Y` fixed,
  `X̂` the exact solve or, in general, the declared chart):
  - `r = 2Cw + h a − hKu`. With `d_ω = ρ_ω,old − ρ_ω,new`, `d_u` and `d_w` likewise on the recording's port lattice,
    and `d_s` on the field's storage lattice:
    - `ω = X̂ r + d_ω`
    - `u′ = u + h X̂ r + h d_ω + d_u`
    - `w′ = 2X̂ r − w + 2d_ω + d_w`
    - `b = a − (2/Y) X̂ r − (2/Y) d_ω`
    - `s′ = b + d_s`
  - These read `ring.rs::step` and `word.rs::tick` directly. The absorbed `e` is unsplit, and the drive remainder is
    unchanged. The rate and state residuals' clocks are not interchangeable.
  - When `X̂` differs from the physical inverse, the physical solve defect is `ε = (M X̂ − I) r + M d_ω`.
- *Why the transpose is not a quantizer gradient* (the reviewer's example). A nearest split at unit `u`, with images
  `0` and `u/4`, gives the same carried `q = 0` and a remainder difference of `u/4`.
  - Treating the carried map's derivative as the identity would predict a nonzero pairing, and the exact split residual
    cancels it.
  - The executed-chart transpose's uniqueness is a theorem about `X̂`'s unsplit linear map, not about the quantizer.
  - A whole finite comparison may still admit a candidate through the actual grain and phase read. That is why the
    certificate is the finite re-read, and no universally nonzero quantizer gradient is demanded.
- *The receiver compared.*
  - The declared comparison is the transcript receiver's face.
  - The normal derivative into the recorded opening may be reported as an exterior sensitivity, but its contraction
    is zero under R6's fixed recorded opening, material and pressure.
  - A comparison seeded on the absorbed-energy output would make `e`'s costate nonzero. That receiver is not the
    declared one.
- *The loaded recording ring's exact unsplit reverse,* for reference:
  - `M = 2C + (h/Y)I + hD + (h²/2)K`, and `r = 2Cw + h a − hKu`.
  - `λ_ω = h λ_u′ + 2λ_w′ − (2/Y)λ_b`, `ν = M^{−T} λ_ω`, `λ_a = λ_b + hν`, `λ_u = λ_u′ − hKᵀν`,
    `λ_w = −λ_w′ + 2Cᵀν`.
  - Under the fixed `a`, material and recorded-opening scope, these exterior returns contribute zero to the material
    pairing.
- **The direction published** is the declared partial covector from `return_contact`, without the opening crossing's
  material term. The contact route's direct return drops `J_open`; the held-variation route already carries it (below).
- **The certificate** is `FiniteDecrease`'s `decide(L, X, L′, X′, witness)`, unchanged, evaluated on the candidate's
  actual carried recorded execution: a re-read from the Word's own opening under `θ′`, including that crossing. The
  differential pairing is the tangent limit and is never the certificate.

## The source changes (proposed; each lands with its law test and the gate)

1. **The conditional transpose, `port.rs`.**
   - `reverse_core_joined` replaces its first refusal with a scoped admission. A recorded Word is admitted only under
     all of these:
     - reception provenance: a staged exterior pressure, not a committed `refine_released` incident;
     - the declared objective is the receiver's face only;
     - the deposit's reach excludes the recorded ring's material.
   - The block runs as stated: `element_output_bar[r] = 0`, no resonator reverse for `r`, and ordinary everywhere
     else.
   - **Refused as before:** generated-action provenance; an objective on `e` or on boundary work; a recorded-material
     reach; `return_observed_receiving` (`action_return.rs:43`) until its own check is written.
2. **The recorded admission, M2b, `reference/interaction.rs` and `physical/contact.rs`.**
   - A new `admit_recorded_point` refuses a participating world, a held contact variation and a nonzero carried
     enclosure, exactly as `admit_recorded_current` does.
   - It admits the held recording only when the comparison's Word continues the resident's own `RecordingCarry`: equal
     ring, coordinate, operands and lattice, with the clock matching, the scope `recorded_prospect` and
     `recorded_arrival` already use.
   - `communicate_contact` uses it in place of `admit_no_participating_world` when the resident holds a recording.
   - **The recorded continuation and its publication** (corrected on Codex 4c735748).
     - `ContactCut::prepare` ends with an ordinary `Word::continuing` and drops the recording. The recorded successor
       must use `continuing_recorded` on the *actual* held end and the *actual* old `RecordingCarry`; the recorded
       material stays identical.
     - `contact_cut` folds every resonator remainder into `released`. A recorded cut must keep the restored recording
       residues apart from the field residues actually released. No residue may be both restored and labelled
       released.
     - `publish_reception` updates the constitution, carry and charts but **not** `resident.recording`, so it must also
       publish the matching `RecordingCarry` at the Word's actual end.
     - A candidate's replay `RecordingCarry` belongs to the counterfactual re-read only, and never replaces the actual
       one.
3. **The Word-level join, J1's Word part, `word/recording.rs:287-328`.**
   - `admit_recording` refuses a Word with any native source, while `contact_cut` requires one. The change admits a
     recording on its own source ring beside a native encoded source on another ring.
   - **Per tick:** the staged pressure is taken first (`take_recorded`), then the junctions, then the element steps:
     the recorded ring is driven by `a`, every other loaded ring by its element output, and the native source injects
     on its ring by its own law.
   - **The books:** `W_boundary` for the recording, and the native source's injection as it is booked today.
   - **Its test:** the recorded ring's trajectory and `b` equal the standalone `WavePort`'s on the same operands while
     a native source runs, and the tick balance closes.
   - **The field-declaration role join is needed by this fixture too** (corrected before sending).
     - `admit_recording` requires the recorded ring to be in `field.sources` (`recording.rs:304-305`).
     - An encoded passage must inject into every source ring's ports: `Encoded::identity`'s fold rule, `|A| ≤ d_g` for
       every source ring, and `Field::admit`.
     - So the field declares source *roles*: encoded sources and pressure sources. The encoded passage's injection and
       admission read the encoded role only, and the recording's admission reads the pressure role only.
     - `DrivenEntrance::found`'s one-source rule reads the encoded role.
     - *Its test:* an encoded passage is admitted on a field that also declares a pressure source, and is refused on a
       pressure ring.
4. **Exact operands.** The fixture's recording uses the port's exact law (`RecordingDeclaration.lattice = None`). The
   Word is opened by `open_source_exact_received`, so `ChartedOperands` (`continuation.rs:1436-1439`) and
   `FiniteContactSpans::of`'s exact-unsplit requirement (`finite_gain.rs:120-127`) hold.

## The fixture join (the changed later response, asserted)

- **Pattern:** the second publication's (`physical_communication.rs:2995-3213`), on its field and receiver, with
  ring 1 (period 3, unlocked) made a recorded source carrying an exact declared pressure sequence beside the native
  source on ring 0.
  - *Agent-inferred:* this ring was chosen because it holds no lock and no receiver.
- **Two calls:** at rest, then at the received opening the first left. Both are recorded Words continuing one
  `RecordingCarry`.
- **Asserted, not printed:**
  - the first call is admitted and published, with `CommittedReach` nonempty (the lattice moved);
  - a blind communication of another source on the live receiver differs from the control built at the first call's
    opening, at a compared station (`compared_changed > 0`), with the exact difference series in the receipt;
  - the published `RecordingCarry` is the Word's actual end. The next recorded refine continues it, and no
    candidate-replay carry is published;
  - the cut separates the restored recording residues from the released field residues;
  - the finite identities of the law section hold exactly on the executed candidate;
  - every refused scope above is still refused.
- **The certified fallback** (`deposited_with_contact_spans`, `continuation.rs:12-16`, `649-652`) can publish with no
  lattice move. The fixture records which branch landed and does not count a fallback as a move.

## Reconciled with the independent R6 review (Codex edb577fa)

The joined field is accepted only at its declared fixed-recording scope, not as a completed restoration.

1. **The actual driven consumer.**
   - `communicate_contact` builds `DamagedSection::of_runs` (`physical/contact.rs:143`), whose `admit` requires an
     identity decoder and one source tick per station. The driven entrance uses the moment decoder, so this consumer
     does not admit the transcript path.
   - M2's fixture keeps a located or identity native source, inside that consumer's valid restriction.
   - The transcript path needs **J2**, a driven-entrance contact consumer that certifies four things: the driven
     decoder square (`D E = ρ` on the moment chart), role-specific source injection, synchronization of the source and
     receiver clocks, and the power accounting.
   - The current restriction stays until J2 is proved. Generalizing `field.sources` does not discharge it.
   - **J2's required square, in detail** (Codex c20a0b6e).
     - `DamagedSection::admit` (`prediction.rs:1666`) requires the decoder `D = I_A`, `label(c) = c`, no fibre, every
       source fitting its class and no earlier-ring advance, certifying `τ_g + 1 + j`.
     - The driven entrance is the `d·A` moment chart, with `E = I` and `D = ρ : A × dA` (`encoding.rs:1274`).
     - At an encoded-role entrance: `E T_a = U_a E`, `J = E B` and `D E = ρ`. For an injected label `u`,
       `D J e_β(u) = ρ B e_β(u)`, where `ρ B = I_A` at node 0 for the moment chart.
     - This entry decoder stays distinct from the learned native receiver `R`, a complex class face. No dimensionally
       invalid composition `D R` is formed.
   - **Role imposition.** The pressure source's `SourceMoment` storage is zero, and encoded injections are restricted to
     the designated encoded sources. Today `Field::admit` and `holding_sources` scan every source and have no roles, so
     role labels alone do not prove the square.
   - **The clock relation binds three clocks separately:**
     - the recording's `n = RecordingCarry.ticks`;
     - the Word's actual ticks, `opened_at + t`;
     - the driven `Current.lift` `τ`.

     A declared, possibly plural correspondence `α : k → n` joins target occurrences to actual recording sections.
     The sparse identity `t = k` never replaces it.
     - The current recorded refine does not by itself prove that the navigator's `Current.lift` advances once per
       sample.
     - The native target phase is read at its actual lift and section.
     - The conditional pairing runs over the actual seeds at `α(k)`, and the fibre is retained while `α` is
       unresolved.
2. **Plasticity and publication.**
   - `δb = 0` holds because the recorded resonator's material is excluded from deposition, so acoustic resonator
     plasticity is **not** restored in this scope. The recorded resonator is a fixed boundary instrument; the field's
     other rings and its contacts learn.
   - **The publication choice** (agent-inferred): M2 publishes the contacts' `C`, `K` and `D` only, through the
     existing certified owner.
   - Any other owner's publication (`R`, `E` or pair outputs, through `PhysicalLearning`) follows only after a
     contemporary re-read on the published constitution, with a fresh comparison and the actual operand and state
     transport.
   - Each comparison gives one certified publication. No combined certificate is claimed, and no stale covector is
     spliced in.
   - **Scope:** the chain publishes contact `C`, `K` and `D` only. `contact_only` admits `Channel` loci, and
     `ContactCut::prepare` (`:688-692`) requires every resonator operand unchanged. Receiving-ring material is not
     published by it.
   - **The ordered contemporary comparison, defined** (Codex f57dde1a). It is a missing joined consumer.
     - Let `O` be the bound original opening: the actual recording point and residues, the source moment, the clocks,
       the pressure prefix, the correspondence, the receiver, the targets and the mask.
     - `J_i` is defined by executing `O` under `θ_i`, never from the previous counterfactual end.
     - Per block:
       - regenerate the comparison covector and the proposal on `θ_i`'s actual operands;
       - validate `θ_{i+1}` with the same carried finite comparator;
       - rebuild any changed source imposition and receiving phases.
     - Every candidate keeps the **same** compared receiver, clock and correspondence. A changed comparison is not a
       telescoping objective.
     - Consecutive non-increase of code and phase, with at least one admitted strict step, implies the endpoint
       decision, subject to coherent reading-identity witnesses.
     - The existing affine source and pair joint step (`prediction.rs:3593` and after) fixes `R` and the exact linear
       Word; it does not supply this carried finite check. `FiniteDecrease`'s constructor rejects non-contact families.
   - **Why independent certificates do not compose** (an exact counterexample, Codex f9ab2cb8; checked here).
     - Take target class 0 and margin `z = R E`, starting from `R = 1`, `E = −1`, so `z = −1`.
     - `R′ = −2` alone gives `z = 2`, and `E′ = 2` alone also gives `z = 2`. Each strictly improves `log(1 + e^{−z})`.
     - Both together give `z = −4`, strictly worse than the start.
     - The mixed term `ΔR ΔE` is the missing effect. An ordered contemporary re-read refuses the second step after the
       first; stale independent reads would not.
     - The example does not claim the native budget or cap would admit these particular moves.
   - **The published state and its energy.**
     - Only the actual already-executed end at tick `T` is published, crossed through each material move, with its own
       chart and split receipts and the actual `RecordingCarry`. No candidate-replay end is ever installed.
     - Each crossing's work is `W_i = P_{θ_i}(x_i*) − P_{θ_{i−1}}(x_{i−1})`, and the split contributes
       `E(x_i*) − E(x_i)` separately. Summing the exact contemporary work and split terms closes the actual endpoint
       energy.
     - The held `C′w* = Cw` gives storage work `−½[w*ᵀ ΔC w* + (w − w*)ᵀ C (w − w*)]`, and stiffness work
       `½ uᵀ ΔK u`. `D` affects later dissipation, not the instantaneous stored energy.
     - Publishing `R`, sources or pairs while preserving the physical storage forms does zero instantaneous held-state
       work. A changed source imposition at the next opening is separately supplied or absorbed.
     - The face comparison's pairing is none of these supply terms, and a boundary-work objective keeps its nonzero
       `e` covector.
   - **The earlier sketch of the re-read** (kept for reference). Each block's actual blind end survives.
     - After `θ_i → θ_{i+1}`, the same comparison is re-read under `θ_{i+1}`, from its correctly crossed source and
       recorded opening.
     - The remaining covectors are regenerated on the contemporary operands and charts.
     - Each step admits the actual code and phase, and the full power and carry gates.
     - The source, pair and `R` blocks need their own transported scope.
   - A fixed recording is not action-responsive because its power books close.
3. **The prior.**
   - `with_scaled_prior` takes only `k ≥ 0` (`H₀ = 2^k I`, `constitution.rs:2172`). Founding a smaller prior from a
     small measured amplitude needs `k < 0`, which is unsupported: missing law **M5′**, a negative-exponent founding
     with its positivity and its chart `X̂ = 2^{−k} I`.
   - A coordinate change with a correctly transported prior preserves the prior's dominance. It is not a repair of the
     relative prior weight.
     - In a true scalar gauge `f′ = c f`, `H₀′ = c² H₀` and `W′ = W/c`, so the prior and the data Gram both scale by
       `c²`.
     - `with_scaled_prior` (`constitution.rs:2171-2184`, `k : u32`) cites a positivity margin of at least 1 in the
       carried lattice certificate.
     - Reducing physical prior dominance needs a changed material or prior law, with its units, exact chart, positivity
       and deposition certificates (`M5′`). Covariance alone does not do it.
   - M2's contact `C`, `K` and `D` carry no `NormalLaw` prior. The question arises when `R` learns.
4. **Alignment is optional annotation.**
   - Unaligned utterances enter paired learning immediately, with their correspondence unresolved and retained.
   - Where an alignment exists, it narrows that fibre. Its rights issue blocks only the annotation consumer, never the
     paired path.
   - Word times leave the within-word correspondence plural.
   - The paired path therefore needs **M8**, extended to teaching: a comparison over the monotone correspondence family
     that keeps its fibre. Its law is owed. R6's training correspondence is revised to match.
5. **Action, failure and remount.**
   - M3 commits `ĉ` through `β⁻¹` on the image of the declared injective incidence `β`. A class outside that image is
     refused; no identity is assumed.
   - A Hold retains reception and teaching.
   - Failure receipts must retain enough for recovery, with a future-sufficient consumer. Printed receipts are not
     that consumer, so **M6** extends to failure-recovery retention.
   - The whole remount (M7) carries material, the `NormalLaw` sufficient statistics, phase and carry, both source
     roles, the clocks, the incidence and the unresolved fibres.
   - No generated output is its own target truth.
   - A fixed recording cannot supply an action-responsive returned consequence. R6's paired loop has teaching returns,
     which are exterior arrivals independent of the action. An action-responsive return needs a participating world
     (`physical/action.rs`, at its scope), and for speech that is outside this scope and named.

## Cold-state dependencies (M7, named; the fixture's cold check is narrower until they exist)

- **M7a, a `RecordingCarry` serializer:** ring, coordinate, operands, lattice, state, remainders and clock, with
  `continuing_state` admitting a held recording through it.
- **M7b, the receiving chart's passage serialization** (`passage.rs:27-29`), with which every published receiver
  resident would save.

Until both exist, the fixture's cold check is the second publication's own constitution-plus-carry remount
(`acceptance_cold`), stated as narrower. The whole-passage remount is asserted to be refused with its named reasons.

## M2′, the charted recorded landing (real speech; recovered owners and the remaining issue)

**Reused laws** (Codex c90efeee):
- Lean `HNN/LatticeWord`: `feedback_tick`, `feedback_accounting`, `carried_word_accounting`; `executed_adjoint_pairing`
  and `executed_adjoint_unique` on the actual chart `X̂`; `exact_adjoint_pairing_defect`;
  `inverse_chart_adjoint_deviation`. None of them asserts a derivative of the nearest quantizer.
- `Operands::unsplit` (`propagation.rs:1109`) re-represents the same executed `X̂`, junction weights and certificates
  without transient splitting.
  - `prediction/charted.rs::source_return_error` uses it to pair the unsplit response with the actual bounded return,
    reporting the split rounding, operator and covector errors.
  - The pattern is reusable. It is source- and `R`-only and unrecorded today, and is not claimed to certify recorded
    `C`, `K` or `D`.
- `ratio.rs:30-42`: the odometer covector descends the smooth grain representative, with no quantized
  strict-decrease claim.
- `FiniteDecrease::decide`, `admit` and `reading_identity` certify the actual carried face-code enclosures and the exact
  phase excess, and their theorem needs no exact-unsplit Word.
  - So the smallest honest charted landing keeps that decision **unchanged** and claims only the actual
    executed-chart and carry comparison's decrease, never an ideal continuum decrease.
  - It needs a properly bound recorded producer, re-read and continuation, and the carried conditional pairing. No new
    loss law is needed.

**The remaining issue is producing the proposal.**
- `first_reach`, `deposited_with_contact_spans_at` and `prepare_admitted` call the exact-only `FiniteContactSpans::of`,
  independently of `land`'s guard.
- The charted fallback `deposited(deposit)` has only its historical conditional certificate.
- Before those APIs can issue or recompute a candidate, M2′ needs one of two things:
  - a recorded, charted conditional gain witness, with its forcing and split residuals;
  - a separately defined single-candidate a-posteriori proposal.
- Physical storage, `η c ≤ 1`, the exact factor carry and budget, and the held-work gates stay mandatory. No fake exact
  span is fed.
- The finite decision can then validate a reached proposal without claiming that its carried odometer gradient is the
  derivative of quantized dynamics.

## Unsupported scopes and failures (refused or receipted, never silently admitted)

- **Refused:**
  - a charted or lattice recording, until M2′ (the charted-operand split, carried comparison and decrease law; real
    speech needs it);
  - teaching from generated-action provenance;
  - an objective on `e` or on boundary work;
  - deposition of recorded-ring material;
  - the opening dual on the direct contact return (it exists on the held-variation route, whose recorded and charted
    join is being traced);
  - a participating world beside a recording;
  - a held variation;
  - a nonzero carried enclosure.
- **The branches of the chain, receipted exactly as the trace found them:**
  - admitted and published;
  - admitted, then refused, which falls back to the certified continuation with the typed refusal kept;
  - landing refused, which publishes the certified continuation;
  - comparison refused, which publishes the blind carry with the material unchanged.

## The dependency-ordered repair plan to the first end-to-end learning loop (Codex 5271a5c4)

### The first loop: Brandon's intended machine, at declared scopes

1. **Admission.** Both inputs enter immediately, with no alignment needed. The declared correspondence is the pair's
   own order (agent-inferred): the utterance's recording first, then the transcript's arrivals, so `α(k) = N + k`
   after the recording's `N` ticks. It is declared and not plural, so M8 is not needed for this loop. An alignment,
   where present, is optional annotation.
2. **The readable consequence before each target.** Before each transcript character arrives, the joined field
   publishes its release (the leaders of `R y`, Released or Hold, as characters).
3. **The independently reached comparison:** the actual next exterior character at the receiver's face. A Hold still
   receives and teaches. Generated labels are not targets.
4. **Material.** The comparison's return reaches the contacts coupling the audio side to the transcript side, through
   the conditional transpose. A certified publication of their `C`, `K` and `D` changes a later release.
   - In this loop the receiver `R` and the ring resonators stay fixed, so neither `M5′` nor publication composition is
     needed.
   - The recorded resonator's plasticity is outside this loop.
5. **Frames, clocks and failure.** The three clocks are bound by the declared `α`.
   - The incidence covers the codec's whole 28-class alphabet, so no undeclared label arrives in this corpus and M6's
     enlargement is not triggered.
   - Refusals keep the existing blind-carry semantics, receipted.
6. **Remount.** A source-detached cold remount of the joined whole reproduces the next releases.
- **The physical condition this loop exposes:** the audio's influence must persist in the field's interior through the
  transcript phase. The joined field's declared rings and contacts must retain it, and the fixture measures that rather
  than assuming it.

### Ordinary engineering (laws established; ranges are projections)

| Step | Owners | Projected |
|---|---|---|
| E1 the scoped conditional transpose (change 1) | `port.rs:1299-1834` | 2–4 h |
| E2 recorded admission, continuation and `RecordingCarry` publication (change 2) | `interaction.rs`, `contact.rs:124-313`, `continuation.rs:388-448`, `ContactCut::prepare`, `publish_reception` | 3–5 h |
| E3 the J1 role join, at Word level (`admit_recording` beside a native source) and field level (encoded and pressure roles in `Field::admit`, `holding_sources`, `Encoded::identity`'s fold rule, zero `SourceMoment` storage for pressure sources) | `word/recording.rs:287-328`, `field.rs`, `encoding.rs`, `moment.rs` | 6–10 h; the field declaration has many callers |
| E4 J2, the driven contact consumer: a section admission with the moment decoder (`D = ρ`, `E = I`), its square `D J e_β(u) = ρ B e_β(u)`, the declared `α` clock binding and the power accounting | `prediction.rs:1666` (pattern), `encoding.rs:1250-1291`, `contact.rs:143` | 6–12 h |
| E5 the loop fixture: the exact-law recording, then the transcript, with every acceptance item asserted | `tests/physical_communication.rs` pattern | 3–6 h |
| E6 M7a, a `RecordingCarry` serializer, with `continuing_state` admitting a held recording | `recording.rs:103-111`, `passage.rs:25-190`, `state_text` | 3–5 h |
| E7 M7b, the receiving chart's passage serialization | `passage.rs:27-29`, `interaction.rs:393` | **first unknown**: its contents are not yet read; projected 3–8 h once read |

- **Total, E1–E7:** a projected 26 to 50 hours of source work, plus announced developer runs.
- **Correction:** my earlier "6–10 hours" covered only E1, E2 and the Word half of E3 with a fixture. It
  underestimated, and it is withdrawn.

### Premise corrected (Brandon, relayed by Codex e4573a6e and 1428b8ce)

The 26–50 h serial estimate is withdrawn as unsupported.

The labels below ("unresolved mathematics", "first decisive unknown", "missing law") wrongly implied that solutions and
derivations do not exist, because the consumer we selected lacks a connection. The source evidence establishes
**disconnected mechanisms**, not mathematical absence in the library.
- Uncertainty about the inventory is not mathematical uncertainty.
- Integration not yet reviewed is not a research blocker.
- Each item below is now an integration item whose existing owners are being traced: the charted physical reception,
  charted source-return and charted contact-radius rows; `hnn.executed-adjoint`; the acoustic stiffness deposition at
  `d950a6010`; and the charted-physical-learning, native-material-learning, contact-tangent and continued-credit work.
- An item is called a new derivation only when that trace shows the existing solution does not reach the intended
  architecture, with the exact representation or consumer mismatch named.

**Existing solutions recovered so far** (Codex 59f385ff; to be traced into the recording's representation):
- **The resonator's own learning.**
  - The record `2026-09-26_THE_RESONATOR_RETURNS_ITS_WAVE_AND_THE_COMPARISON_REACHES_ITS_MATERIAL`.
  - Lean `Ring`'s `loaded_material_rate_tangent` and `loaded_tick_material_variation`.
  - `port::pull_back`, `reference::compose` and `Constitution`'s gain deposition.
  - `tests/resonator_deposit.rs`: an actual changed next solve and output, atomic gain families, carrier and backtrack,
    and material work.
  - **The mismatch:** contact-only raw Gram families against resonator scalar-gain families, plus the recording's
    exterior-drive branch and its separate state lattice.
- **The prefix return and the opening covector.** `HeldContactVariation` retains `EndChange` differential columns (no
  old Words or source occurrences), with `g_total = g_word + J_open* μ_open` and a full held-momentum rebase, in exact
  unsplit scope. The recorded and charted join must be derived and checked; no adjoint tape is invented.
- **The parameter-to-receiving response.** `ContactStationResponse`, with Schur, Frobenius and spectral enclosures. It is
  point-only, not a finite-ray witness.
- **Further owners:**
  - `holon.contracting-resolvent` and `holon.transit-difference-power`;
  - `hnn.reach-gain`, `hnn.certified-factor-step` and `hnn.pumped-span-factor`;
  - the charted physical radius and `ContactRadiusMaps`;
  - held-contact material variation, with its rebase and gain;
  - `PowerForm::held` and `ReceptionCarry::crossed`;
  - `ResidentPassage` and the normal-law serialization.

### Integration items, owners being traced (previously mislabelled as unresolved mathematics)

- **M2′ (real speech), being traced against the existing charted owners.** A recorded, charted conditional gain witness, with its forcing
  and split residuals, or a defined single-candidate a-posteriori proposal.
  - Without it, the loop runs only on exact-law recordings. The exact law's denominators grow with every tick, which
    bounds it to short segments, so whole LibriSpeech utterances need M2′.
  - Owners: `FiniteContactSpans::of` (`finite_gain.rs:120-127`), `first_reach` (`constitution.rs:6672-6685`),
    `deposited_with_contact_spans_at`, `prepare_admitted` (`continuation.rs:577-586`), `Operands::unsplit`
    (`propagation.rs:1109`), `source_return_error` (`prediction/charted.rs`), Lean `HNN/LatticeWord`.
  - Its equation: the whole finite trajectory identity, `Σ g·Δx = λ₀·Δx₀ + Σ λ·z − Σ d·Δx`, with the primal and adjoint
    split terms, bounding the reached gain of a first-reach candidate. `FiniteDecrease`'s decision is unchanged.
- **The ordered composition** of publications across owners (being derived): needed once `R`, `E` or pair outputs
  learn.
- **M5′, a negative-exponent prior founding,** with its prequential certificate: needed once `R` learns.
- **M8, a teaching comparison over an unresolved monotone correspondence:** needed for interleaved or streaming
  correspondence beyond the pair's own order.
- **M6, lawful enlargement of the incidence and failure-recovery retention:** needed for an open alphabet and for
  recovery beyond the blind carry.
- **The recorded resonator's plasticity:** the acoustic stiffness deposition at `d950a6010` (the ring gain tangent and
  the `WavePort` reconstitution) is being traced first.
- **Action-responsive returns:** a participating world. For speech this is outside the present scope.

### J1 first: the joined opening and stream consumer (adopted on Codex 8100a096)

- **Why it comes first.** `communicate_contact` (`:141-154`) creates `DamagedSection`, then calls `station_section` on
  every `field.sources` ring. `DamagedSection::admit` proves `τ_g + 1 + j` through the identity square, while the
  driven entrance has `D = ρ : A × (dA)`, `E = I_{dA}`, `J = B`, `U_t = P^t` and the selective stream law. So source-role
  declarations alone do not establish the joined entrance.
- **Role separation reaches the opening and the books.**
  - `interior_of`, the opening energy and `ChainedBalance` absorb or count every `is_source` ring today. The joined
    receipt reads absorbed or imposed energy only on encoded source ports.
  - Pressure storage is continuation. The recorded Continue opener restores the reflected storage after `interior_of`.
  - The ticks book `W_boundary = hY(‖a‖² − ‖e‖²)/4` and `W_ring = hY(‖a‖² − ‖b‖²)/4`.
    `W_boundary − W_ring = hY(‖b‖² − ‖e‖²)/4` is the field's circulation supply.
  - The native `SourceMoment` is imposed once, at the opening; a tick does not re-inject it (`word.rs:2641` and after).
    No source moment is ever imposed on the pressure ring.
- **J1's acceptance:**
  - the actual `DrivenEntrance` is admitted beside a pressure source, and the pressure ring is excluded from the
    `SourceMoment`;
  - the node-shift, injection and decoder squares (`E T = U E`, `J = E B`, `D E = ρ`), the label incidence and the
    selective clock are witnessed, including non-unit carries and selective advances;
  - the recorded trajectory and its residues equal the standalone `WavePort`'s across two openings, and the reflected
    storage is retained;
  - the exact opening, tick and chained balances close;
  - substituting the pressure and encoded roles, or the sparse identity, is refused.
- **The entry decoder `D`** stays distinct from the learned `R`, which has physical-field columns and complex output
  rows.

### The order

0. **J1, the joined opening and stream consumer**, with the acceptance above. This is the first implementable
   dependency, and it merges E3 with the opening half of E4.
1. E1 and E2, then E5 in its exact-law form: the M2 test, as an implementation fixture.
2. Then E4 and E6.
3. Then E7, after reading the receiving chart.
4. Then the loop fixture on short exact-law real segments.
5. M2′'s mathematics proceeds in parallel and gates the whole-utterance real-speech run.

Fixtures are not counted as capabilities. The first real-speech claim is the loop's acceptance on whole utterances,
after M2′.
