# Width-one resident cohort prototype

Status: restricted host prototype. This is a new learning schedule for B > 1, not an acceleration claim or a full HNN cohort implementation. Refs #73 and #62.

## Executed scope

`hnn::cohort::CohortSchedule` declares strictly ordered learning indices, checked passage extents and W = 1. Each round advances one real target cell per active passage; completed lanes contribute no padding. The canonical reduction order is learning index then cell index **within that round**. The one-round primitive does not own a consumption cursor: the caller must invoke rounds in sequence and bind each target/moment to its declared tag. Replaying a successful tag is a new observation, not an idempotent retry. W > 1 is refused.

`OnlineRound::advance` executes the existing refine/compare/deposit verbs for B = 1 directly on the native resident. Success preserves their complete returns. A refusal retains the pending/staged handle and retries the same native verb, including finite-comparison continuation. Budget-stop semantics remain native. Ingestion, diagnostics, observation admission and section-end precision remain exterior. The same resident is retained across sections. A completed cursor cannot publish twice.

`reference::cohort::dispatch_receiving_map_round` executes a restricted B > 1 update: only the shared receiving map, its normal statistics/prior, landmark tree and receiving population publish. All source, contrast, standing, contact, pair and resonator material directions are held. The result names the omitted loci. This entry point must not be substituted for full online training.

Every passage owns its moment, address, lift, carry, charts, pending comparison and ledger. The dispatcher validates equal actual predecessor material, field and retention, not only equal commit counters. All members score against the same frozen tree/population. Each comparison contributes likelihood factors; one population applies them in canonical order with its existing outward rounding. One tree applies every observed cell once. The prototype requires one common receiver, Single receiving layout and compatible observation partition.

All work occurs on private trial residents. The shared successor, every member reread and every member ledger must accept before any resident is published. Inactive ragged lanes receive the shared successor without changing their local passage state. Their kept reads are invalidated. A refusal leaves all callers' residents unchanged. The restricted primitive does not synthesize native per-member deposit PortReceipts or group deposit/reread wall timings; these measurements are unavailable.

## Exact receiving certificate

The joined normal window concatenates the tagged samples at one fixed predecessor map, without a 1/B average. Its owner applies one summed Gram update, refines one predecessor chart and chooses the receiving prior once. The prototype retains the exact shared unit direction D, all raw member sample covectors/masses, all complete member reaches, and member direction metrics. Direction preparation is currently repeated on private material for the diagnostic reading; only one preparation is published. This is deliberate verification overhead, not a performance optimization.

The actual v26 receiving certificate is its Fisher/odometer certificate, not the generic Euclidean feature-energy formula. For each sample set Δ = Df. The receiving normal owner returns:

- b = 2 Σ |w| [(119/80) Var_p̃(Re Δ) + (1/4) ||Im Δ||²]
- c = max(1, max_samples oscillation(Re Δ))
- a = the original raw-covector directional alignment, less the existing odometer alignment defect

The scale s = 1/2 is the certifier's score-curvature convention; gain κ² = 1 for a receiving-map direction. Thus C = s b is a bound on the second directional derivative of the summed score in bits along the permitted ray. It is not a per-cell average. The oscillation constraint ηc ≤ 1 and the native dyadic outward ceilings remain unchanged. The joint certificate s(ηM)² ≤ ηa uses M as the outward square-root bound of b. Individual member alignments need not be positive; only the summed admitted direction is certified.

Member b values add exactly because the objective is a direct sum of independent frozen comparisons. The maximum member oscillation is the joint cap. The code checks both equalities against the native joined preparation. No output coordinates from different passages are summed before squaring.

Each member's original propagation admission is checked independently, preserving the existing active-contact and ring/Floquet refusals. The R-only certificate then uses an empty-trajectory endpoint reach because no propagation family moves; receiving gain is one. Complete tagged member reaches, native geometry pullbacks and admission readings remain in the result. The aggregate StepReading amplitude is the neutral endpoint value one and its pumped metadata is absent; member admission readings, not this endpoint metadata, describe the original trajectories. This endpoint descriptor is not a flattened passage reach. A receiving map changes no storage form, so the storage growth is zero. New formal statements for the cohort direct-sum join and transactional publication remain owed under #62; this prototype reuses the existing per-window receiving certificate.

## Verification and next extension

Tests compare the actual B1 dispatcher with direct native calls, including exact continuing state across two exterior sections. B2 tests cover one shared commit, the scalar Fisher form computed independently from D and raw samples, the canonical tree/population update, tagged local reaches, unchanged predecessor and atomic refusal after an earlier member has already compared privately.

The next extension is full shared-family deposition. Keep each member's actual covectors, feature metrics and Reach as a tagged block. Form one material direction per family; then evaluate every member's move bound on that same ray. Sum block curvatures before the shared-family joint certificate. Do not concatenate independent Reach entries/stations: entry_gain squares the entries within one trajectory and would create false inter-passage paths. For general families, per-member move subtotals and receiver/span/Floquet bounds must survive preparation; current scalar FactorStep metadata is insufficient for an exact physical covector join. No general-factor publication is enabled by this prototype.
