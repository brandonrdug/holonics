//! Restricted receiving-map cohort publication. All other material families are held fixed.
//! The ordinary single-resident port remains unchanged.

use super::*;
use crate::hnn::cohort::{CohortSchedule, RoundCell};
use crate::hnn::constitution::{LinearLocus, LinearStep, Sample};

/// One caller-owned passage operand. Its cell address is checked against the round geometry.
#[derive(Clone, Debug)]
pub struct RoundInput {
    pub cell: RoundCell,
    pub moment: MomentId,
    pub phases: ReceivingPhases,
    pub target: Encoded,
}

/// A member's exact receiving differential, before the shared-material join.
/// Raw sample covectors, masses and the complete local reach are retained, not max-norm summaries.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TaggedReceivingDifferential {
    pub cell: RoundCell,
    pub reach: Reach,
    pub samples: Vec<Sample>,
    pub covector: RatioCovector,
    pub pullback: Pullback,
    pub omitted_loci: Vec<Locus>,
    pub reach_admission: Option<crate::hnn::constitution::PumpedReading>,
    /// (Fisher move bound b, oscillation cap, raw directional alignment) at the joined D.
    pub direction_metric: Option<(Rat, Rat, Rat)>,
}

/// Restricted-family round result: one material publication and one reread per member.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReceivingRoundReturn {
    pub members: Vec<TaggedReceivingDifferential>,
    pub joined: Deposit,
    pub reading: DepositReading,
    pub rereads: Vec<ExactInterval>,
    /// Exact joined unit D, admitted alignment, move bound b and scale cap.
    pub direction: Option<(ExactRatMatrix, Rat, Rat, Rat)>,
}

fn refuse(reason: &'static str) -> HnnError {
    HnnError::Unadmitted { reason }
}

/// Execute B co-present one-cell reads and one *receiving-map-only* deposit.
///
/// This is a one-round primitive. The caller owns progression and target/moment provenance;
/// learning indices and cell indices are checked ordering tags, not a persisted consumption log.
/// Replaying a tag is another declared observation, not a protected retry. Only refusals are safe
/// to retry as-is because they leave every resident unchanged. No per-member PortReceipt or group
/// deposit/reread wall timing is synthesized; those measurements are unavailable from this API.
///
/// This declares a restricted learning schedule: source, contrast, standing, contact and resonator
/// directions are held. It is not the full HNN cohort update. Every member reads exactly the same
/// predecessor material/tree/population, while its own carry, charts, address and moments advance
/// privately. The joined receiving window updates its Gram and prior once; landmark and likelihood
/// steps are committed once in canonical member order. All rereads/ledgers must accept before any
/// resident is published. Any refusal leaves every input resident unchanged.
///
/// The certificate uses the existing receiving normal-law path: its output gain is exactly one,
/// and its moves are the joined sample sum. No propagation direction is moved, so trajectory gains
/// do not enter this restricted certificate. The tagged reaches remain in the result; the joined
/// deposit's empty trajectory reach denotes only the fixed receiving endpoint, never a flattened
/// collection of independent words. ArrivalContext and mixed observation partitions refuse.
pub fn dispatch_receiving_map_round(
    schedule: &CohortSchedule,
    round: usize,
    port: &Reference,
    residents: &mut [Resident],
    inputs: &[RoundInput],
) -> Result<ReceivingRoundReturn, HnnError> {
    let cells: Vec<_> = schedule.cells(round).collect();
    if cells.is_empty()
        || cells.len() != inputs.len()
        || residents.len() != schedule.passages().len()
    {
        return Err(refuse(
            "one resident per passage and one operand per active round cell",
        ));
    }
    if cells
        .iter()
        .zip(inputs)
        .any(|(cell, input)| cell != &input.cell)
    {
        return Err(refuse(
            "cohort inputs follow canonical learning-index/cell order",
        ));
    }
    let first = &residents[cells[0].lane];
    let field = first.field.clone();
    let predecessor = first.constitution.clone();
    let retention = first.retention();
    let receiver = inputs[0].phases.ring();
    if !matches!(
        predecessor.receiving_layout(receiver),
        Some(crate::hnn::constitution::ReceivingLayout::Single)
    ) {
        return Err(refuse(
            "receiving cohorts currently require the Single receiving layout",
        ));
    }
    // Even completed lanes belong to this shared material owner. Refuse foreign or busy lanes
    // before cloning; publishing the successor must not overwrite an unrelated resident.
    for resident in residents.iter() {
        if resident.field != field
            || resident.constitution != predecessor
            || resident.retention() != retention
        {
            return Err(refuse(
                "cohort passages share the actual producing field/material/retention",
            ));
        }
        if !resident.pending.is_empty() || !resident.staged.is_empty() || resident.stop.is_some() {
            return Err(refuse(
                "cohort collection starts with no pending or staged word and no stop",
            ));
        }
    }
    for input in inputs {
        if input.phases.ring() != receiver
            || input.phases.aperture() != 1
            || input.target.len() != 1
        {
            return Err(refuse(
                "one target cell at the same receiving endpoint per passage",
            ));
        }
    }
    let mut trials = residents.to_vec();
    let mut members = Vec::with_capacity(inputs.len());
    let mut samples = Vec::new();
    let mut landmarks = Vec::new();
    let mut receiving = Vec::new();
    let mut observed = Vec::new();
    let mut partition = None;
    let mut observed_mode = None;
    let mut staged = Vec::with_capacity(inputs.len());
    for input in inputs {
        let resident = &mut trials[input.cell.lane];
        let (pending, _) = port.refine(resident, &input.moment, &input.phases)?;
        let (id, compared) = port.compare(resident, pending, &input.target)?;
        let deposit = compared
            .deposit
            .present()
            .ok_or_else(|| refuse("a cohort comparison stages its native differential"))?;
        if deposit.commit() != predecessor.commit() {
            return Err(refuse(
                "every cohort differential belongs to the frozen predecessor",
            ));
        }
        let read = deposit
            .linear()
            .iter()
            .find(|s| s.locus == LinearLocus::Receiving(receiver))
            .ok_or_else(|| refuse("the receiving map is reached by every cohort comparison"))?;
        let reach = deposit.reach().ok_or(HnnError::MissingReach)?.clone();
        if reach.receiver != receiver {
            return Err(refuse("the member reach names its receiving endpoint"));
        }
        let mode = deposit.landmark_partition();
        if let Some(previous) = observed_mode {
            if previous != mode {
                return Err(refuse(
                    "one observation partition across the receiving cohort",
                ));
            }
        } else {
            observed_mode = Some(mode);
            partition = mode;
        }
        if let Some(paths) = deposit.landmark_observations() {
            observed.extend_from_slice(paths);
        }
        samples.extend_from_slice(&read.samples);
        landmarks.extend_from_slice(deposit.landmarks());
        receiving.extend_from_slice(deposit.receiving());
        members.push(TaggedReceivingDifferential {
            cell: input.cell,
            reach_admission: predecessor.admit_receiving_cohort_reach(&reach)?,
            direction_metric: None,
            reach,
            samples: read.samples.clone(),
            covector: compared
                .forward
                .present()
                .ok_or_else(|| refuse("a comparison owns its ratio"))?
                .covector()?,
            pullback: compared
                .pullback
                .present()
                .ok_or_else(|| refuse("a comparison owns its complete pullback"))?
                .clone(),
            omitted_loci: deposit
                .loci()
                .into_iter()
                .filter(|l| *l != Locus::ReceivingMap(receiver))
                .collect(),
        });
        staged.push(id);
    }
    let joined = Deposit::new(
        predecessor.commit(),
        vec![LinearStep {
            locus: LinearLocus::Receiving(receiver),
            samples,
        }],
        Vec::new(),
        vec![Locus::ReceivingMap(receiver)],
    )
    .with_reach(Reach {
        receiver,
        stations: Vec::new(),
        entries: Vec::new(),
        phases: 0,
        loci: BTreeSet::new(),
    })
    .with_landmarks(landmarks)
    .with_landmark_observations(partition.map(|p| (p, observed)))?
    .with_receiving(receiving);
    let direction = predecessor.receiving_cohort_direction(&joined.linear()[0])?;
    if let Some((unit, _, moves, cap)) = &direction {
        let rows = unit.to_rows();
        for member in &mut members {
            member.direction_metric =
                crate::hnn::constitution::receiving_fisher_face(&member.samples, &rows);
        }
        // This restricted prototype requires the native face metric, and preserves its exact
        // additive move bound and max oscillation cap over the tagged direct sum.
        if members
            .iter()
            .any(|member| member.direction_metric.is_none())
        {
            return Err(refuse(
                "every cohort member carries a native receiving Fisher face",
            ));
        }
        let joined_face =
            crate::hnn::constitution::receiving_fisher_face(&joined.linear()[0].samples, &rows)
                .ok_or_else(|| {
                    refuse("the joined receiving window carries its native Fisher face")
                })?;
        let raw_alignment: Rat = members
            .iter()
            .map(|m| m.direction_metric.as_ref().unwrap().2.clone())
            .sum();
        if raw_alignment != joined_face.2 {
            return Err(refuse(
                "tagged member covectors reconstruct the shared directional alignment",
            ));
        }
        let summed: Rat = members
            .iter()
            .map(|m| m.direction_metric.as_ref().unwrap().0.clone())
            .sum();
        let widest = members
            .iter()
            .map(|m| m.direction_metric.as_ref().unwrap().1.clone())
            .max()
            .unwrap_or_else(Rat::zero)
            .max(Rat::one());
        if &summed != moves || &widest != cap {
            return Err(refuse(
                "tagged receiving metrics exactly reconstruct the joint native direction",
            ));
        }
    }
    let (next, reading) = predecessor.deposited_within(&joined, &retention)?;
    let mut rereads = Vec::with_capacity(inputs.len());
    for (input, id) in inputs.iter().zip(staged) {
        let resident = &mut trials[input.cell.lane];
        let arrived = resident
            .arrived
            .as_ref()
            .ok_or_else(|| refuse("each cohort member keeps its own arrived comparison"))?;
        let mut charts = resident.charts.clone();
        let (reread, readings) = arrived.code_length(&field, &next, &mut charts)?;
        let mut ledger = resident.ledger.clone();
        ledger.deposit(reread.clone())?;
        resident.constitution = next.clone();
        resident.charts = charts;
        resident.tally.read(&readings);
        resident.ledger = ledger;
        resident.staged.remove(&id);
        resident.forget_kept_reads();
        rereads.push(reread);
    }
    // Inactive ragged lanes also see the new shared material at the next round, but their passage
    // carry/address/moments/charts are untouched. Kept reads cannot outlive a changed material.
    for trial in &mut trials {
        trial.constitution = next.clone();
        trial.forget_kept_reads();
    }
    residents.clone_from_slice(&trials);
    Ok(ReceivingRoundReturn {
        members,
        joined,
        reading,
        rereads,
        direction,
    })
}
