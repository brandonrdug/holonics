//! Independent generated safe-boundary cold continuation and occurrence controls.
//! Uses the existing native bit field and public passage. No authored predictor,
//! teacher replay, material-only checkpoint or serialization of a live stage.

use holonics::compression::landmark::context::{BaseMeasure, StopPrior};
use holonics::geometry::{RatVec3, screw::ScrewGenerator};
use holonics::hnn::constitution::coarsening::{
    ReceivingPrecisionActionFamily, ReceivingPrecisionCell, ReceivingPrecisionFamily,
    ReceivingPrecisionScanBudget,
};
use holonics::hnn::constitution::{ContinuingState, Lattice, Locus, gamma_length};
use holonics::hnn::encoding::{BoundaryIncidence, DrivenEntrance};
use holonics::hnn::field::{
    ConstitutionRead, ContactDeclaration, CribDeclaration, ReceiverDeclaration,
};
use holonics::hnn::port::{ExecutionPort, Handle, MomentId, PendingId, StagedId};
use holonics::hnn::receiving::ReceivingPhases;
use holonics::hnn::reference::{JointEmissionAcknowledgement, Reference, Resident};
use holonics::hnn::{
    Constitution, Current, Encoded, Field, FieldDeclaration, HnnError, RingDeclaration,
};
use holonics::ratio::{Rat, integer, rat};
use num_traits::{Signed, Zero};

// Geometry and boundary helpers are the same already executed ordinary source
// chart as athena_precision_stream; the discriminating observation here is cold
// generated continuation and authority, not another four-publication control.
fn field() -> Field {
    let ring = |lock| RingDeclaration {
        period: 2,
        screw: ScrewGenerator::new(RatVec3::from_i64(0, 0, 1), RatVec3::zero()),
        placements: (0..2)
            .map(|node| FieldDeclaration::quarter_turn(node, 2))
            .collect(),
        lock,
        reflector: vec![0, 1],
        admittance: integer(2),
        initial: 0,
    };
    Field::declare(
        FieldDeclaration {
            rings: vec![ring(vec![0, 1]), ring(vec![])],
            contacts: vec![ContactDeclaration {
                from: 0,
                to: 1,
                channel: vec![(0, 0), (1, 1)],
                admittance: integer(2),
                exponent: integer(0),
            }],
            loops: vec![],
            sources: vec![0],
            offsets: vec![1],
            alphabet: 2,
            step: integer(1),
            exponent_grain: 1,
            receivers: vec![ReceiverDeclaration {
                ring: 1,
                aperture: 4,
                tolerance: rat(1, 16),
                depth: 2,
                prior: StopPrior::half(),
                mass: 1,
                base: BaseMeasure::Even,
                receiving_prior: 0,
            }],
            crib: CribDeclaration {
                window: 16,
                offset: 1,
            },
            population: 1 << 16,
            lattice: Default::default(),
        }
        .by_lattice_rule(),
    )
    .expect("the measured native bit boundary")
}

fn bits(bytes: &[u8]) -> Vec<usize> {
    bytes
        .iter()
        .flat_map(|byte| {
            (0..u8::BITS)
                .rev()
                .map(move |bit| usize::from((byte >> bit) & 1))
        })
        .collect()
}

fn packet(field: &Field, entrance: &DrivenEntrance, values: &[usize]) -> Encoded {
    entrance
        .admit(field, &[values.to_vec()])
        .expect("a bit in its actual chart")
        .remove(0)
}

fn close(reference: &Reference, resident: &mut Resident) -> Result<(), HnnError> {
    let family = resident.admitted().to_vec();
    reference.close_aeon(resident, &family)?;
    Ok(())
}

fn enter_with(
    reference: &Reference,
    resident: &mut Resident,
    mut moment: Option<MomentId>,
    input: &Encoded,
) -> Result<MomentId, HnnError> {
    let mut at = 0;
    while at < input.len() {
        let (id, receipt) =
            reference.ingest(resident, moment.as_ref(), &input.part(at..input.len())?)?;
        at += receipt.forward.cells;
        moment = Some(id);
        if receipt.forward.carry_out {
            close(reference, resident)?;
        }
    }
    moment.ok_or(HnnError::Unadmitted {
        reason: "a byte stream has a nonempty actual source",
    })
}

fn finish_emission(
    reference: &Reference,
    resident: &mut Resident,
    entrance: &DrivenEntrance,
    pending: PendingId,
    mut receipt: JointEmissionAcknowledgement,
) -> Result<(), HnnError> {
    loop {
        if let Some(error) = receipt.refusal.take() {
            return Err(error);
        }
        if receipt
            .arrival
            .as_ref()
            .is_some_and(|r| r.forward.carry_out)
        {
            close(reference, resident)?;
        }
        if receipt.complete() {
            return Ok(());
        }
        receipt = reference.resume_joint_emission(resident, pending, entrance)?;
    }
}

fn actual_return(
    reference: &Reference,
    resident: &mut Resident,
    pending: PendingId,
    actual: &Encoded,
) -> Result<(), HnnError> {
    loop {
        let mut receipt = reference.return_section(resident, pending, actual)?;
        if let Some(error) = receipt.refusal.take() {
            return Err(error);
        }
        if receipt
            .arrival
            .as_ref()
            .is_some_and(|r| r.forward.carry_out)
        {
            close(reference, resident)?;
        }
        if receipt.complete() {
            return Ok(());
        }
    }
}

fn precision_family(
    reference: &Reference,
    resident: &Resident,
    field: &Field,
    pending: PendingId,
    phases: &ReceivingPhases,
) -> (ReceivingPrecisionActionFamily, ReceivingPrecisionFamily) {
    let theta = resident.constitution();
    let locus = Locus::ReceivingMap(phases.ring());
    let carrier = reference.receiving_carrier(resident, &pending).unwrap();
    let (m, n, s) = (
        2 * field.alphabet(),
        field.ring(phases.ring()).width(),
        phases.aperture(),
    );
    assert_eq!(carrier.carriers.len(), s);
    assert!(carrier.carriers.iter().all(|f| f.len() == n));
    let box_rows = (0..n)
        .map(|i| {
            carrier
                .carriers
                .iter()
                .map(|f| f[i].abs())
                .max()
                .unwrap_or_else(Rat::zero)
        })
        .collect::<Vec<_>>();
    let fine = theta
        .lattice(locus)
        .unwrap()
        .finer(gamma_length(theta.clock(locus) + 1))
        .unwrap();
    let cells = vec![
        ReceivingPrecisionCell::Native,
        ReceivingPrecisionCell::Fixed(Lattice::new(0)),
        ReceivingPrecisionCell::Fixed(fine),
    ];
    // Four station-sized repreview units per moved/held fixed family member.
    // This is a finite work partition, not an all-target admission theorem.
    let previews = 2 * cells.len() * s;
    let depth = theta.chart_rule(locus).unwrap().target_exponent() as usize;
    let carrier_bits = carrier
        .carriers
        .iter()
        .flatten()
        .map(|x| x.numer().bits() + x.denom().bits() + 1)
        .sum::<u64>();
    let input_bits = theta.exact_bits() + carrier_bits + u64::from(fine.exponent()) + 1;
    // Existing rule r=a+ceil_log2(D+ceil_log2(n)+2)+4. Allocate a
    // description-sized finite norm-work partition before truth or g exists;
    // an actual larger prior/chart workload must refuse, never raise this bound.
    let norm_work = usize::try_from(input_bits).unwrap() + depth + n + s;
    let products = (previews + 1) * 6 * n * n * n * (norm_work + 1)
        + previews * m * n * (n + 12 * s + 4)
        + s * n * (n + m);
    let workspace = input_bits * u64::try_from((m * n + n * n + s * m + 3) * previews * 8).unwrap();
    let budget = ReceivingPrecisionScanBudget {
        cells: cells.len(),
        row_products: products,
        bits: workspace,
    };
    // A fixed additional description allocation for these complete native stats;
    // never chosen from an actual alignment, price, eta or target.
    let margin = Rat::from_integer(num_bigint::BigInt::from(workspace));
    let family = ReceivingPrecisionFamily::declare(
        phases.ring(),
        phases.grain(),
        cells.clone(),
        box_rows.clone(),
        margin.clone(),
        Rat::zero(),
        budget,
    )
    .unwrap();
    let native = ReceivingPrecisionFamily::declare(
        phases.ring(),
        phases.grain(),
        vec![ReceivingPrecisionCell::Native],
        box_rows.clone(),
        margin,
        Rat::zero(),
        ReceivingPrecisionScanBudget { cells: 1, ..budget },
    )
    .unwrap();
    eprintln!(
        "combined_declaration cells={:?} box={:?} preview_units={} product_budget={} workspace_bits={} phase_margin=0",
        cells, box_rows, previews, products, workspace
    );
    (
        ReceivingPrecisionActionFamily::declare(family, previews).unwrap(),
        native,
    )
}

fn publish_actual(
    reference: &Reference,
    resident: &mut Resident,
    moment: MomentId,
    phases: &ReceivingPhases,
    entrance: &DrivenEntrance,
    actual: &Encoded,
) -> (PendingId, StagedId, bool) {
    let pending = reference.refine(resident, &moment, phases).unwrap().0;
    let prepared = reference
        .prepare_joint_stream_section(resident, pending, entrance)
        .unwrap();
    let (family, _) = precision_family(reference, resident, resident.field(), pending, phases);
    let committed = reference
        .commit_joint_section(resident, prepared, entrance)
        .unwrap();
    let emitted = committed.emission.is_some();
    if let Some(emission) = committed.emission {
        finish_emission(reference, resident, entrance, pending, emission).unwrap();
    }
    actual_return(reference, resident, pending, actual).unwrap();
    let (staged, comparison) = reference.compare(resident, pending, actual).unwrap();
    assert!(!comparison.deposit.landmarks().is_empty());
    // A contemporary staged comparison saves its current request/actual target;
    // cold mount rederives it under a fresh issuer, never the old authority.
    assert!(resident.continuing_state(0).is_ok());
    let tree = resident
        .constitution()
        .landmarks(phases.ring())
        .unwrap()
        .passed();
    let population = resident
        .constitution()
        .population(phases.ring())
        .unwrap()
        .cells();
    let source = resident.moment(&moment).unwrap().clone();
    let current = resident.current().clone();
    let carry = resident.carried().cloned();
    let publication = reference
        .deposit_with_receiving_precision(resident, staged, &comparison, &family)
        .unwrap();
    assert!(
        publication.publication.is_some(),
        "fixed public comparison must actually publish before checkpoint"
    );
    assert_eq!(resident.moment(&moment), Some(&source));
    assert_eq!(resident.current(), &current);
    assert_eq!(resident.carried(), carry.as_ref());
    assert_eq!(
        resident
            .constitution()
            .landmarks(phases.ring())
            .unwrap()
            .passed(),
        tree + u64::try_from(comparison.deposit.landmarks().len()).unwrap()
    );
    assert_eq!(
        resident
            .constitution()
            .population(phases.ring())
            .unwrap()
            .cells(),
        population + u64::try_from(comparison.deposit.receiving().len()).unwrap()
    );
    (pending, staged, emitted)
}

#[test]
fn a_generated_full_learning_checkpoint_keeps_the_next_native_future_and_its_own_authority() {
    let field = field();
    let reference = Reference::new(8, u64::MAX);
    let founding = Constitution::initial(&field, 1 << 40).unwrap();
    let entrance =
        DrivenEntrance::found(&field, 0, BoundaryIncidence::declared(vec![0, 1]).unwrap()).unwrap();
    let phases = ReceivingPhases::declare(
        &field,
        &founding,
        &Current::at_rest(&field),
        &field.receivers()[0],
    )
    .unwrap();
    let public = include_bytes!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../docs/THE_MACHINE.md"
    ));
    let truth = bits(&public[32..34]);
    let actual = truth
        .chunks(phases.aperture())
        .map(|values| packet(&field, &entrance, values))
        .collect::<Vec<_>>();
    let mut live = reference
        .mount_with(&field, &Current::at_rest(&field), founding)
        .unwrap();
    let live_moment = enter_with(
        &reference,
        &mut live,
        None,
        &packet(&field, &entrance, &bits(&public[..32])),
    )
    .unwrap();
    let (_, _, first_emitted) = publish_actual(
        &reference,
        &mut live,
        live_moment,
        &phases,
        &entrance,
        &actual[0],
    );
    assert!(
        !first_emitted,
        "the first actual native family is a Hold, not an entered emission"
    );
    let (old_pending, old_staged, second_emitted) = publish_actual(
        &reference,
        &mut live,
        live_moment,
        &phases,
        &entrance,
        &actual[1],
    );
    assert!(
        second_emitted,
        "this checkpoint must follow a genuinely entered joint emission and independent correction"
    );
    assert!(
        live.constitution()
            .receiving_precision_mesh(phases.ring())
            .is_some()
    );
    assert_eq!(
        live.constitution()
            .landmarks(phases.ring())
            .unwrap()
            .passed(),
        8
    );
    let text = live
        .continuing_state(0)
        .expect("complete generated safe boundary is now supported")
        .to_text();
    let state = ContinuingState::from_text(&text).unwrap();
    // The cold mount receives ONLY a fresh founding law plus the exact complete
    // state text, never this live material/current/moment/chart or an old handle.
    let mut cold = reference
        .mount_continued(
            &field,
            &Current::at_rest(&field),
            Constitution::initial(&field, 1 << 40).unwrap(),
            &state,
        )
        .unwrap();
    assert_ne!(cold.occurrence(), live.occurrence());
    assert_eq!(cold.continuing_state(0).unwrap(), state);
    assert_eq!(cold.constitution(), live.constitution());
    assert_eq!(cold.current(), live.current());
    assert_eq!(cold.carried(), live.carried());
    assert_eq!(cold.address(), live.address());
    assert_eq!(cold.admitted(), live.admitted());
    assert_eq!(cold.ledger().balance(), live.ledger().balance());
    let cold_moment = cold.moments().next().expect("reissued saved source moment");
    assert_ne!(cold_moment, live_moment);
    assert_eq!(cold_moment.number(), live_moment.number());
    assert_eq!(cold.moment(&cold_moment), live.moment(&live_moment));
    let before = reference.read(&cold).unwrap();
    assert!(matches!(
        reference.refine(&mut cold, &live_moment, &phases),
        Err(HnnError::ForeignHandle { .. })
    ));
    assert!(matches!(
        reference.discard(&mut cold, Handle::Pending(old_pending)),
        Err(HnnError::ForeignHandle { .. })
    ));
    assert!(matches!(
        reference.discard(&mut cold, Handle::Staged(old_staged)),
        Err(HnnError::ForeignHandle { .. })
    ));
    assert_eq!(reference.read(&cold).unwrap(), before);
    // Versioned guard omission cannot be interpreted as a non-generating passage.
    let passage = state.passage().unwrap();
    let missing = passage
        .lines()
        .filter(|line| !line.starts_with("generated-arrivals "))
        .collect::<Vec<_>>()
        .join("\n")
        + "\n";
    let legacy = passage.replacen("resident-passage 6", "resident-passage 5", 1);
    for defective in [missing, legacy] {
        let defective = state.clone().with_passage(Some(defective));
        assert!(
            reference
                .mount_continued(
                    &field,
                    &Current::at_rest(&field),
                    Constitution::initial(&field, 1 << 40).unwrap(),
                    &defective
                )
                .is_err()
        );
    }
    // Refinement must use the restored declaring family. Both prospective reads
    // precede the next actual returned comparison; truth never enters preparation.
    let saved_phases = cold.admitted()[0].clone();
    let warm_pending = reference
        .refine(&mut live, &live_moment, &saved_phases)
        .unwrap()
        .0;
    let cold_pending = reference
        .refine(&mut cold, &cold_moment, &saved_phases)
        .unwrap()
        .0;
    let warm_future = reference
        .prepare_joint_stream_section(&live, warm_pending, &entrance)
        .unwrap();
    let cold_future = reference
        .prepare_joint_stream_section(&cold, cold_pending, &entrance)
        .unwrap();
    assert_eq!(cold_future.family(), warm_future.family());
    assert!(
        cold.continuing_state(0).is_ok(),
        "a complete pending request is capturable under fresh cold authority"
    );
    // A restored generated guard must still refuse a caller label offered before
    // return_section has independently admitted the real later consequence.
    let before = reference.read(&cold).unwrap();
    assert!(matches!(
        reference.compare(&mut cold, cold_pending, &actual[2]),
        Err(HnnError::Unadmitted { .. })
    ));
    assert_eq!(reference.read(&cold).unwrap(), before);
    reference
        .discard(&mut live, Handle::Pending(warm_pending))
        .unwrap();
    reference
        .discard(&mut cold, Handle::Pending(cold_pending))
        .unwrap();
    let (_, _, emitted_live) = publish_actual(
        &reference,
        &mut live,
        live_moment,
        &saved_phases,
        &entrance,
        &actual[2],
    );
    let (_, _, emitted_cold) = publish_actual(
        &reference,
        &mut cold,
        cold_moment,
        &saved_phases,
        &entrance,
        &actual[2],
    );
    assert_eq!(emitted_cold, emitted_live);
    assert_eq!(cold.constitution(), live.constitution());
    assert_eq!(cold.current(), live.current());
    assert_eq!(cold.moment(&cold_moment), live.moment(&live_moment));
    assert_eq!(
        cold.constitution()
            .landmarks(saved_phases.ring())
            .unwrap()
            .passed(),
        12
    );
    let warm_pending = reference
        .refine(&mut live, &live_moment, &saved_phases)
        .unwrap()
        .0;
    let cold_pending = reference
        .refine(&mut cold, &cold_moment, &saved_phases)
        .unwrap()
        .0;
    assert_eq!(
        reference
            .prepare_joint_stream_section(&cold, cold_pending, &entrance)
            .unwrap()
            .family(),
        reference
            .prepare_joint_stream_section(&live, warm_pending, &entrance)
            .unwrap()
            .family()
    );
    println!(
        "generated_checkpoint actual_public_seed_bytes=32 independent_returned_sections=3 entered_emissions_before_save=1 full_publications=3 next_whole_future_cold_parities=2 old_moment_refused=true old_pending_refused=true old_staged_refused=true missing_or_legacy_generated_guard_refused=true direct_label_after_generated_restore_refused=true pending_and_staged_current_capturable=true"
    );
}
