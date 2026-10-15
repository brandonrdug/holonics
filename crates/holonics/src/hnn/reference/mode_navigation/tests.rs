use super::*;
use crate::hnn::constitution::response::realization::HostLocalResponseArithmetic;
use crate::hnn::encoding::{BoundaryIncidence, DrivenEntrance};

// The existing consumer Field/material declaration, copied operation-for-operation
// from examples/athena_precision_stream/field.rs; only crate imports are local.
mod consumer {
    use crate::compression::landmark::context::{BaseMeasure, StopPrior};
    use crate::geometry::{RatVec3, screw::ScrewGenerator};
    use crate::hnn::field::{ContactDeclaration, CribDeclaration, ReceiverDeclaration};
    use crate::hnn::{Field, FieldDeclaration, RingDeclaration};
    use crate::ratio::{integer, rat};

    pub fn field(population: u64) -> Field {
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
                population,
                lattice: Default::default(),
            }
            .by_lattice_rule(),
        )
        .expect("the measured native bit boundary")
    }

    /// One explicitly known passive candidate at an existing physical port. This
    /// boundary declaration is fixed before any prospective target: the port's
    /// metric supplies C=Y I, while K and D are the ring's existing parametron law.
    /// It is neither unknown-mode inference nor a task answer/predictor.
    pub fn passive_candidate(
        field: &Field,
        ring: usize,
    ) -> Result<crate::hnn::ring::ResonatorMaterial, crate::hnn::HnnError> {
        use crate::hnn::ring::ResonatorMaterial;
        use crate::ratio::{Rat, linear::ExactRatMatrix};
        use num_traits::Zero;
        let port = field
            .rings()
            .get(ring)
            .ok_or(crate::hnn::HnnError::Unadmitted {
                reason: "an explicit mode candidate names an existing Field port",
            })?;
        let native = ResonatorMaterial::of_parametron(port.parametron(), &Rat::zero(), None)?;
        ResonatorMaterial::new(
            ExactRatMatrix::identity(port.width())?.scaled(port.admittance()),
            native.forms().1.clone(),
            native.forms().2.clone(),
            None,
        )
    }
}

const BUDGET: u64 = 1 << 40;

fn bits() -> Vec<usize> {
    include_bytes!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../docs/THE_MACHINE.md"
    ))[..8]
        .iter()
        .flat_map(|b| (0..8).rev().map(move |k| usize::from((b >> k) & 1)))
        .collect()
}
fn packet(field: &Field, entrance: &DrivenEntrance, values: &[usize]) -> Encoded {
    entrance.admit(field, &[values.to_vec()]).unwrap().remove(0)
}
fn enter(reference: &Reference, resident: &mut Resident, cells: &Encoded) -> MomentId {
    let mut at = 0;
    let mut moment = None;
    while at < cells.len() {
        let (id, r) = reference
            .ingest(
                resident,
                moment.as_ref(),
                &cells.part(at..cells.len()).unwrap(),
            )
            .unwrap();
        at += r.forward.cells;
        moment = Some(id);
        if r.forward.carry_out {
            reference
                .close_aeon_observed(resident, &resident.admitted().to_vec())
                .unwrap();
        }
    }
    moment.unwrap()
}
fn arrived(
    reference: &Reference,
    resident: &mut Resident,
    pending: PendingId,
    actual: &Encoded,
) -> StagedId {
    loop {
        let r = reference.return_section(resident, pending, actual).unwrap();
        assert!(r.refusal.is_none());
        if r.arrival.as_ref().is_some_and(|r| r.forward.carry_out) {
            reference
                .close_aeon_observed(resident, &resident.admitted().to_vec())
                .unwrap();
        }
        if r.complete() {
            break;
        }
    }
    reference.compare(resident, pending, actual).unwrap().0
}
fn setup() -> (
    Reference,
    Resident,
    Constitution,
    DrivenEntrance,
    ReceivingPhases,
    MomentId,
) {
    let field = consumer::field(1 << 16);
    let reference = Reference::new(8, BUDGET);
    let opening = Constitution::initial(&field, BUDGET).unwrap();
    let phases = ReceivingPhases::declare(
        &field,
        &opening,
        &Current::at_rest(&field),
        &field.receivers()[0],
    )
    .unwrap();
    let entrance =
        DrivenEntrance::found(&field, 0, BoundaryIncidence::declared(vec![0, 1]).unwrap()).unwrap();
    let mut resident = reference
        .mount_with(&field, &Current::at_rest(&field), opening.clone())
        .unwrap();
    let moment = enter(
        &reference,
        &mut resident,
        &packet(&field, &entrance, &bits()[..8]),
    );
    // One actual ordinary update first: a zero initial R is not fabricated as
    // evidence that candidate mechanical differences reach a later output.
    let pending = reference.refine(&mut resident, &moment, &phases).unwrap().0;
    let staged = arrived(
        &reference,
        &mut resident,
        pending,
        &packet(&field, &entrance, &bits()[8..12]),
    );
    reference.deposit(&mut resident, staged).unwrap();
    (reference, resident, opening, entrance, phases, moment)
}
fn state(reference: &Reference, resident: &Resident) -> (ModeNavigation, ModeNavigationReserve) {
    let mut reserve = ModeNavigationReserve::allocate(1 << 24).unwrap();
    let declared = consumer::passive_candidate(&resident.field, 0).unwrap();
    let family = CayleyModeFamily::inherited(
        0,
        &declared,
        resident.field.ring(0).admittance().clone(),
        resident.field.step().clone(),
    )
    .unwrap();
    let root = family.root().unwrap();
    let children = family.children(root.address()).unwrap();
    let addresses = vec![
        root.address().clone(),
        children[0].address().clone(),
        children[1].address().clone(),
    ];
    (
        reference
            .declare_mode_navigation(resident, family, &addresses, &[2, 2, 2], &mut reserve)
            .unwrap(),
        reserve,
    )
}

#[test]
fn a_native_nomination_is_pretarget_and_bound_to_its_own_actual_pending() {
    let (reference, mut resident, _, entrance, phases, moment) = setup();
    let (state, mut reserve) = state(&reference, &resident);
    let p = reference.refine(&mut resident, &moment, &phases).unwrap().0;
    let q = reference.refine(&mut resident, &moment, &phases).unwrap().0;
    let before_read = format!("{resident:?}");
    assert!(
        reference
            .prepare_mode_read(
                &resident,
                p,
                &state,
                &mut ModeNavigationReserve::allocate(0).unwrap()
            )
            .is_err()
    );
    assert_eq!(format!("{resident:?}"), before_read);
    let prepared = reference
        .prepare_mode_read(&resident, p, &state, &mut reserve)
        .unwrap();
    let before = resident.constitution.clone();
    let actual = packet(&resident.field, &entrance, &bits()[12..16]);
    let staged = arrived(&reference, &mut resident, q, &actual);
    assert!(
        reference
            .nominate_reached_mode(&resident, staged, prepared, &state, &mut reserve)
            .is_err()
    );
    assert!(
        reference
            .prepare_mode_read(&resident, q, &state, &mut reserve)
            .is_err()
    );
    assert_eq!(resident.constitution, before);
    assert_eq!(state.population().cells(), 0);
    // Rejected alternative authority never prevents the actual comparison's
    // ordinary admitted learning from contributing.
    reference.deposit(&mut resident, staged).unwrap();
    assert_eq!(resident.constitution.commit(), state.commit() + 1);
}

#[test]
fn actual_prefix_likelihoods_capture_and_cold_continue_with_the_whole_native_current() {
    let total_start = std::time::Instant::now();
    let (reference, mut resident, opening, entrance, phases, moment) = setup();
    let mut ordinary = resident.fork().unwrap();
    let ordinary_moment = ordinary.moments().next().unwrap();
    let start = std::time::Instant::now();
    let (state, mut reserve) = state(&reference, &resident);
    let declaration_ns = start.elapsed().as_nanos();
    let p = reference.refine(&mut resident, &moment, &phases).unwrap().0;
    let ordinary_pending = reference
        .refine(&mut ordinary, &ordinary_moment, &phases)
        .unwrap()
        .0;
    assert_eq!(
        resident.pending[&p].ratio,
        ordinary.pending[&ordinary_pending].ratio
    );
    assert_eq!(
        resident.pending[&p].opening,
        ordinary.pending[&ordinary_pending].opening
    );
    let before = format!("{resident:?}");
    let start = std::time::Instant::now();
    let prepared = reference
        .prepare_mode_read(&resident, p, &state, &mut reserve)
        .unwrap();
    let prospective_ns = start.elapsed().as_nanos();
    assert_eq!(format!("{resident:?}"), before);
    assert_eq!(prepared.raw.len(), 3);
    let expected = prepared.raw.clone();
    let saved_ratio = prepared.ratio.clone();
    let original = resident.constitution.clone();
    let actual = bits()[12..16].to_vec();
    let returned = packet(&resident.field, &entrance, &actual);
    let staged = arrived(&reference, &mut resident, p, &returned);
    let ordinary_staged = arrived(&reference, &mut ordinary, ordinary_pending, &returned);
    assert_eq!(resident.constitution, ordinary.constitution);
    assert_eq!(resident.current, ordinary.current);
    let start = std::time::Instant::now();
    let nomination = reference
        .nominate_reached_mode(&resident, staged, prepared, &state, &mut reserve)
        .unwrap();
    let nomination_ns = start.elapsed().as_nanos();
    assert_eq!(nomination.after.population.cells(), 4);
    // Independent join control: each mass uses only the preceding ACTUAL
    // targets through the pre-existing conditional receiving owner.
    let mut oracle = state.population.clone();
    for j in 0..actual.len() {
        let row = state
            .members
            .iter()
            .zip(&expected)
            .map(|(member, raw)| {
                let theta = original
                    .clone()
                    .with_ring_resonator(&resident.field, 0, member.material().clone())
                    .unwrap();
                saved_ratio
                    .phases()
                    .conditional_read(&theta, saved_ratio.address(), raw, &actual[..j])
                    .unwrap()
                    .classes[actual[j]]
                    .model
                    .clone()
            })
            .collect::<Vec<_>>();
        assert_eq!(nomination.likelihoods[j], row);
        oracle.receive(&row).unwrap();
    }
    assert_eq!(nomination.after.population, oracle);
    println!(
        "native-mode actual likelihoods={:?} posterior={:?} selected={:?}",
        nomination.likelihoods(),
        nomination.weights(),
        nomination.selected()
    );
    let expected_population = nomination.after.population.clone();
    let law = LocalResponseLaw::new(Rat::one(), Rat::one()).unwrap();
    let start = std::time::Instant::now();
    reference
        .respond_locally_realized(
            &mut ordinary,
            ordinary_staged,
            &law,
            LocalResponseAuditRequest::NotRequested,
            &mut HostLocalResponseArithmetic,
        )
        .unwrap();
    let ordinary_publication_ns = start.elapsed().as_nanos();
    let start = std::time::Instant::now();
    let awaiting = reference
        .respond_locally_navigated_capturable_realized(
            resident,
            nomination,
            0,
            CaptureContext::declare("mode-control-1".into(), vec![]).unwrap(),
            &law,
            LocalResponseAuditRequest::NotRequested,
            false,
            &mut DeclarationReserve::allocate(1 << 20).unwrap(),
            &mut HostLocalResponseArithmetic,
            &mut reserve,
        )
        .unwrap();
    let navigated_publication_ns = start.elapsed().as_nanos();
    let start = std::time::Instant::now();
    let image = awaiting.image().unwrap();
    assert_eq!(image.navigation.population, expected_population);
    assert_eq!(image.native.commit(), state.commit() + 1);
    let failed = awaiting.try_capture(|_| Err("disk refusal")).unwrap_err();
    assert!(matches!(
        failed.error(),
        CaptureError::Persistence("disk refusal")
    ));
    let retry = failed.retry();
    assert_eq!(retry.image().unwrap(), image);
    let captured = retry
        .try_capture(|candidate| {
            assert_eq!(candidate, &image);
            Ok::<_, ()>(())
        })
        .unwrap();
    let failed = captured.acknowledge(|_| Err("device refusal")).unwrap_err();
    assert_eq!(failed.error(), &"device refusal");
    let (mut resident, state, response, ack) =
        failed.retry().acknowledge(|_| Ok::<_, ()>(())).unwrap();
    println!(
        "native-mode publication birth={:?} held={:?}",
        response.birth, response.held
    );
    assert_eq!(ack.commit(), state.commit());
    if !matches!(&response.birth, Some(ModeBirthOutcome::Admitted(_))) {
        assert_eq!(resident.constitution, ordinary.constitution);
        assert_eq!(resident.carried, ordinary.carried);
    }
    let text = image.to_string();
    let parsed: ModeNavigationImage = text.parse().unwrap();
    assert_eq!(parsed, image);
    let mut conflict = image.clone();
    conflict.navigation.founded = if image.navigation.founded.is_some() {
        None
    } else {
        Some(0)
    };
    assert!(
        conflict
            .restore(
                &reference,
                &resident.field,
                &Current::at_rest(&resident.field),
                opening.clone(),
                &mut reserve
            )
            .is_err()
    );
    assert!(
        format!("{text}trailing")
            .parse::<ModeNavigationImage>()
            .is_err()
    );
    assert!(
        text.replacen("commit 2", "commit 3", 1)
            .parse::<ModeNavigationImage>()
            .is_err()
    );
    let (mut cold, cold_state) = parsed
        .restore(
            &reference,
            &resident.field,
            &Current::at_rest(&resident.field),
            opening,
            &mut reserve,
        )
        .unwrap();
    assert_eq!(cold_state, state);
    assert_eq!(cold.current, resident.current);
    assert_eq!(cold.constitution, resident.constitution);
    assert_eq!(cold.carried, resident.carried);
    assert_eq!(cold.address, resident.address);
    assert!(
        reference
            .prepare_mode_read(&cold, p, &cold_state, &mut reserve)
            .is_err()
    );
    let capture_cold_ns = start.elapsed().as_nanos();
    let start = std::time::Instant::now();
    // A genuinely later, not-yet-returned held section. Complete native source
    // continuation and whole release are compared, not only a material remount.
    let next = packet(&resident.field, &entrance, &bits()[16..24]);
    let warm_moment = enter(&reference, &mut resident, &next);
    let cold_moment = enter(&reference, &mut cold, &next);
    let ordinary_moment = enter(&reference, &mut ordinary, &next);
    let warm = reference
        .refine(&mut resident, &warm_moment, &phases)
        .unwrap()
        .0;
    let restored = reference
        .refine(&mut cold, &cold_moment, &phases)
        .unwrap()
        .0;
    let warm = reference
        .prepare_joint_stream_section(&resident, warm, &entrance)
        .unwrap();
    let restored = reference
        .prepare_joint_stream_section(&cold, restored, &entrance)
        .unwrap();
    let ordinary_pending = reference
        .refine(&mut ordinary, &ordinary_moment, &phases)
        .unwrap()
        .0;
    let ordinary_release = reference
        .prepare_joint_stream_section(&ordinary, ordinary_pending, &entrance)
        .unwrap();
    assert_eq!(warm.family(), restored.family());
    println!(
        "native-mode later whole release support={:?} emitted={:?}",
        warm.family().support(),
        warm.family().emitted()
    );
    println!(
        "native-mode ordinary-only later whole release support={:?} emitted={:?}; changed_whole_family={}",
        ordinary_release.family().support(),
        ordinary_release.family().emitted(),
        warm.family() != ordinary_release.family()
    );
    println!(
        "native-mode work_ns declaration={} prospective3={} nomination_actual4={} ordinary_publication={} navigated_publication={} capture_cold={} later3wholefamilies={} complete_control={}; exterior_reserved_bytes={} final_attained_bytes={}",
        declaration_ns,
        prospective_ns,
        nomination_ns,
        ordinary_publication_ns,
        navigated_publication_ns,
        capture_cold_ns,
        start.elapsed().as_nanos(),
        total_start.elapsed().as_nanos(),
        reserve.capacity_bytes(),
        reserve.used_bytes()
    );
}

// Exterior observations only. No mechanism, grain, prior, tolerance or family
// changes. Each exact difference is reported as its base-two leading exponent;
// None is EXACT equality, not a small-value cutoff or a kernel assertion.
fn delta_exponent(value: &Rat) -> Option<i64> {
    if value.is_zero() {
        return None;
    }
    let n = value.numer().magnitude();
    let d = value.denom().magnitude();
    let mut e = i64::try_from(n.bits()).unwrap() - i64::try_from(d.bits()).unwrap();
    let below = if e >= 0 {
        n < &(d << usize::try_from(e).unwrap())
    } else {
        &(n << usize::try_from(-e).unwrap()) < d
    };
    if below {
        e -= 1;
    }
    Some(e)
}
fn delta_series(left: &[Rat], right: &[Rat]) -> Vec<Option<i64>> {
    assert_eq!(left.len(), right.len());
    left.iter()
        .zip(right)
        .map(|(a, b)| delta_exponent(&(a - b)))
        .collect()
}
struct ModePhysicalTrace {
    raw: Faces,
    anchors: Vec<Vec<Rat>>,
    ring_anchors: Vec<Vec<Vec<Rat>>>,
    drives: Vec<Vec<Rat>>,
    returns: Vec<Vec<Rat>>,
    zero_onset: bool,
    rates: Vec<Vec<Rat>>,
    energies: Vec<Rat>,
    remainders: Vec<Vec<Rat>>,
    opened_at: usize,
    ticks: usize,
}
fn mode_physical_trace(
    resident: &Resident,
    slot: &PendingSlot,
    theta: &Constitution,
    ring: usize,
) -> ModePhysicalTrace {
    let (word, raw) = slot
        .ratio
        .read_on(
            &resident.field,
            theta,
            &mut resident.charts.clone(),
            &slot.opening,
        )
        .unwrap();
    let anchors = slot
        .ratio
        .phases()
        .epochs()
        .map(|e| word.anchor(e, slot.ratio.phases().ring()).unwrap().to_vec())
        .collect();
    let ring_anchors = (0..word.ticks())
        .map(|t| {
            (0..resident.field.rings().len())
                .map(|r| word.anchor(t, r).unwrap().to_vec())
                .collect()
        })
        .collect();
    let mut drives = Vec::new();
    let mut returns = Vec::new();
    let mut zero_onset = true;
    let mut rates = Vec::new();
    let mut energies = Vec::new();
    let mut remainders = Vec::new();
    if let Some(mode) = &word.resonances()[ring] {
        if let Some(first) = mode.steps.whole().unwrap().first() {
            zero_onset = first.input.iter().flatten().all(Zero::is_zero);
        }
        for tick in mode.steps.whole().unwrap() {
            assert!(tick.closes());
            drives.push(tick.drive.clone());
            returns.push(tick.output.clone());
            rates.push(tick.rate.clone());
            energies.push(tick.after.clone());
            remainders.push(tick.remainders.all().cloned().collect());
        }
    }
    assert!(word.field_balances().unwrap().iter().all(|b| b.closes()));
    ModePhysicalTrace {
        raw,
        anchors,
        ring_anchors,
        drives,
        returns,
        zero_onset,
        rates,
        energies,
        remainders,
        opened_at: word.opened_at(),
        ticks: word.ticks(),
    }
}

#[test]
fn mode_diagnostic_varied_held_public_arrivals_keep_the_mechanism_fixed() {
    let all_start = std::time::Instant::now();
    let (reference, mut resident, opening, entrance, phases, moment) = setup();
    let mut ordinary = resident.fork().unwrap();
    let ordinary_moment = ordinary.moments().next().unwrap();
    let (mut state, mut reserve) = state(&reference, &resident);
    let passage = bits();
    let aperture = phases.aperture();
    let law = LocalResponseLaw::new(Rat::one(), Rat::one()).unwrap();
    let mut previous: Option<ModeNavigationImage> = None;
    let mut completed = 0;
    let mut physical_birth = false;
    // ALL remaining complete sections of the SAME publicly fixed eight bytes.
    // Nothing is selected because it produces a positive nomination result.
    for (unit, actual) in passage[12..].chunks_exact(aperture).enumerate() {
        let start = std::time::Instant::now();
        let pending = reference.refine(&mut resident, &moment, &phases).unwrap().0;
        let ordinary_pending = reference
            .refine(&mut ordinary, &ordinary_moment, &phases)
            .unwrap()
            .0;
        let prepared = reference
            .prepare_mode_read(&resident, pending, &state, &mut reserve)
            .unwrap();
        let slot = &resident.pending[&pending];
        let source = slot.ratio.moment();
        let source_counts = (0..resident.field.ring(0).period())
            .map(|p| source.phase_counts(0, p as usize).unwrap().to_vec())
            .collect::<Vec<_>>();
        let source_storage = source
            .open_storage(
                &resident.field,
                &resident.constitution,
                &slot.ratio.current(&resident.field).unwrap(),
            )
            .unwrap();
        println!(
            "mode_diagnostic source unit={} commit={} actual_prefix_cells={} phase_counts={:?} source_storage_exponents={:?}",
            unit,
            resident.constitution.commit(),
            source.cells(),
            source_counts,
            source_storage
                .iter()
                .map(|v| v.iter().map(delta_exponent).collect::<Vec<_>>())
                .collect::<Vec<_>>()
        );
        // Additional pretarget observational reads are explicitly charged; they
        // rerun only the same prospective computation, never a past teacher.
        let baseline = mode_physical_trace(&resident, slot, &resident.constitution, 0);
        assert_eq!(baseline.raw, slot.kept.as_ref().unwrap().faces);
        let map = resident.constitution.receiving_map(phases.ring()).unwrap();
        let frame = slot.ratio.current(&resident.field).unwrap();
        let receiver_ring = resident.field.ring(phases.ring());
        println!(
            "mode_diagnostic receiving_population unit={} combined_weight_exponents={:?}",
            unit,
            resident
                .constitution
                .population(phases.ring())
                .unwrap()
                .weight(1)
                .map(|w| (delta_exponent(&w.lower), delta_exponent(&w.upper)))
        );
        let traces=state.members.iter().enumerate().map(|(m,member)| {
            let theta=resident.constitution.clone().with_ring_resonator(
                &resident.field,0,member.material().clone()).unwrap();
            let trace=mode_physical_trace(&resident,slot,&theta,0);
            assert_eq!(trace.raw,prepared.raw[m]);
            println!("mode_diagnostic physical unit={} member={} opened_at={} ticks={} zero_onset={} drive_exponents={:?} backreaction_exponents={:?} rate_exponents={:?} energy_exponents={:?} remainder_exponents={:?}",
                unit,m,trace.opened_at,trace.ticks,trace.zero_onset,
                trace.drives.iter().map(|v|v.iter().map(delta_exponent).collect::<Vec<_>>()).collect::<Vec<_>>(),
                trace.returns.iter().zip(&trace.drives).map(|(a,b)|delta_series(a,b)).collect::<Vec<_>>(),
                trace.rates.iter().map(|v|v.iter().map(delta_exponent).collect::<Vec<_>>()).collect::<Vec<_>>(),
                trace.energies.iter().map(delta_exponent).collect::<Vec<_>>(),
                trace.remainders.iter().map(|v|v.iter().map(delta_exponent).collect::<Vec<_>>()).collect::<Vec<_>>());
            trace
        }).collect::<Vec<_>>();
        for (m, trace) in traces.iter().enumerate() {
            for (b, other) in [(&baseline, "absent"), (&traces[0], "root")] {
                println!(
                    "mode_diagnostic propagation unit={} member={} versus={} per_tick_ring_anchor_delta_exp={:?}",
                    unit,
                    m,
                    other,
                    trace
                        .ring_anchors
                        .iter()
                        .zip(&b.ring_anchors)
                        .map(|(a, b)| a
                            .iter()
                            .zip(b)
                            .map(|(a, b)| delta_series(a, b))
                            .collect::<Vec<_>>())
                        .collect::<Vec<_>>()
                );
                for j in 0..aperture {
                    let native_delta = trace.anchors[j]
                        .iter()
                        .zip(&b.anchors[j])
                        .map(|(a, b)| a - b)
                        .collect::<Vec<_>>();
                    let projected = apply_rows(
                        map,
                        &receiver_ring.rotate(&native_delta, &frame.lift()[phases.ring()]),
                    )
                    .unwrap();
                    assert_eq!(
                        projected,
                        trace.raw.logits[j]
                            .iter()
                            .zip(&b.raw.logits[j])
                            .map(|(a, b)| a - b)
                            .collect::<Vec<_>>()
                    );
                    let left = &trace.raw.faces[j];
                    let right = &b.raw.faces[j];
                    let lhs = left.observation();
                    let rhs = right.observation();
                    let gap = |logits: &[Rat]| {
                        logits
                            .chunks_exact(2)
                            .skip(1)
                            .map(|c| &c[0] - &logits[0])
                            .collect::<Vec<_>>()
                    };
                    println!(
                        "mode_diagnostic layer unit={} member={} versus={} station={} anchors_equal={} logits_equal={} relative_real_equal={} relative_cells_equal={} phases_equal={} anchor_delta_exp={:?} logit_delta_exp={:?} relative_real_delta_exp={:?} grain={}",
                        unit,
                        m,
                        other,
                        j,
                        trace.anchors[j] == b.anchors[j],
                        trace.raw.logits[j] == b.raw.logits[j],
                        gap(&trace.raw.logits[j]) == gap(&b.raw.logits[j]),
                        lhs.relative_cells == rhs.relative_cells,
                        left.phases() == right.phases(),
                        delta_series(&trace.anchors[j], &b.anchors[j]),
                        delta_series(&trace.raw.logits[j], &b.raw.logits[j]),
                        delta_series(&gap(&trace.raw.logits[j]), &gap(&b.raw.logits[j])),
                        left.grain()
                    );
                }
            }
        }
        let wave = reference
            .prepare_joint_stream_section(&resident, pending, &entrance)
            .unwrap();
        let ordinary_wave = reference
            .prepare_joint_stream_section(&ordinary, ordinary_pending, &entrance)
            .unwrap();
        if let Some(image) = &previous {
            let (mut cold, cold_state) = image
                .restore(
                    &reference,
                    &resident.field,
                    &Current::at_rest(&resident.field),
                    opening.clone(),
                    &mut reserve,
                )
                .unwrap();
            assert_eq!(cold_state, state);
            let cold_moment = cold.moments().next().unwrap();
            let cold_pending = reference
                .refine(&mut cold, &cold_moment, &phases)
                .unwrap()
                .0;
            let cold_wave = reference
                .prepare_joint_stream_section(&cold, cold_pending, &entrance)
                .unwrap();
            assert_eq!(wave.family(), cold_wave.family());
        }
        // Commit the existing exterior whole prediction. This enters no
        // generated source/teacher and preserves the actual intake lineage.
        let released = reference
            .commit_joint_prediction(&mut resident, wave, &entrance)
            .unwrap();
        let ordinary_released = reference
            .commit_joint_prediction(&mut ordinary, ordinary_wave, &entrance)
            .unwrap();
        println!(
            "mode_diagnostic whole unit={} native_support={:?} native_emitted={:?} ordinary_support={:?} ordinary_emitted={:?} whole_family_changed={}",
            unit,
            released.support(),
            released.emitted(),
            ordinary_released.support(),
            ordinary_released.emitted(),
            released != ordinary_released
        );
        let actual_packet = packet(&resident.field, &entrance, actual);
        let staged = arrived(&reference, &mut resident, pending, &actual_packet);
        let ordinary_staged = arrived(&reference, &mut ordinary, ordinary_pending, &actual_packet);
        // Actual target enters ONLY now. Conditional reads receive only its
        // preceding prefix and continue to use the unchanged producer Theta.
        let admitted = mutual::admit_staged_deposit(&resident, staged).unwrap();
        for (m, trace) in traces.iter().enumerate() {
            let theta = resident
                .constitution
                .clone()
                .with_ring_resonator(&resident.field, 0, state.members[m].material().clone())
                .unwrap();
            for j in 0..aperture {
                let r = admitted.arrived.comparison.ratio();
                let read = r
                    .phases()
                    .conditional_read(&theta, r.address(), &trace.raw, &actual[..j])
                    .unwrap();
                let base = r
                    .phases()
                    .conditional_read(
                        &resident.constitution,
                        r.address(),
                        &baseline.raw,
                        &actual[..j],
                    )
                    .unwrap();
                let root_theta = resident
                    .constitution
                    .clone()
                    .with_ring_resonator(&resident.field, 0, state.members[0].material().clone())
                    .unwrap();
                let root = r
                    .phases()
                    .conditional_read(&root_theta, r.address(), &traces[0].raw, &actual[..j])
                    .unwrap();
                let mass = &read.classes[actual[j]].model;
                println!(
                    "mode_diagnostic conditional unit={} member={} station={} actual={} combined_cells_equal_absent={} combined_cells_equal_root={} actual_mass_equal_absent={} actual_mass_equal_root={} mass_lower_delta_exp={:?} mass_upper_delta_exp={:?}",
                    unit,
                    m,
                    j,
                    actual[j],
                    read.combined_face.observation().relative_cells
                        == base.combined_face.observation().relative_cells,
                    read.combined_face.observation().relative_cells
                        == root.combined_face.observation().relative_cells,
                    mass == &base.classes[actual[j]].model,
                    mass == &root.classes[actual[j]].model,
                    delta_exponent(&(&mass.lower - &root.classes[actual[j]].model.lower)),
                    delta_exponent(&(&mass.upper - &root.classes[actual[j]].model.upper))
                );
            }
        }
        let nomination = reference
            .nominate_reached_mode(&resident, staged, prepared, &state, &mut reserve)
            .unwrap();
        println!(
            "mode_diagnostic nomination unit={} selected={:?} weights={:?}",
            unit,
            nomination.selected(),
            nomination.weights()
        );
        reference
            .respond_locally_realized(
                &mut ordinary,
                ordinary_staged,
                &law,
                LocalResponseAuditRequest::NotRequested,
                &mut HostLocalResponseArithmetic,
            )
            .unwrap();
        let awaiting = reference
            .respond_locally_navigated_capturable_realized(
                resident,
                nomination,
                0,
                CaptureContext::declare(
                    "mode-diagnostic-public-1".into(),
                    (12 + (unit + 1) * aperture).to_string().into_bytes(),
                )
                .unwrap(),
                &law,
                LocalResponseAuditRequest::NotRequested,
                false,
                &mut DeclarationReserve::allocate(1 << 20).unwrap(),
                &mut HostLocalResponseArithmetic,
                &mut reserve,
            )
            .unwrap();
        let text = awaiting.image().unwrap().to_string();
        let image: ModeNavigationImage = text.parse().unwrap();
        let (next, next_state, response, _) = awaiting
            .try_capture(|_| Ok::<_, ()>(()))
            .unwrap()
            .acknowledge(|_| Ok::<_, ()>(()))
            .unwrap();
        physical_birth = matches!(&response.birth, Some(ModeBirthOutcome::Admitted(_)));
        println!(
            "mode_diagnostic publication unit={} actual={:?} commit={} birth={:?} held={:?} elapsed_ns={}",
            unit,
            actual,
            next.constitution.commit(),
            response.birth,
            response.held,
            start.elapsed().as_nanos()
        );
        resident = next;
        state = next_state;
        previous = Some(image);
        completed += 1;
        if physical_birth {
            break;
        }
    }
    // One genuinely LATER whole prediction from the final published current,
    // in separate observation forks; generated outputs never become teachers.
    let mut observed = resident.fork().unwrap();
    let observed_moment = observed.moments().next().unwrap();
    let observed_pending = reference
        .refine(&mut observed, &observed_moment, &phases)
        .unwrap()
        .0;
    let prepared = reference
        .prepare_joint_stream_section(&observed, observed_pending, &entrance)
        .unwrap();
    let final_native = reference
        .commit_joint_prediction(&mut observed, prepared, &entrance)
        .unwrap();
    let mut observed_ordinary = ordinary.fork().unwrap();
    let om = observed_ordinary.moments().next().unwrap();
    let op = reference
        .refine(&mut observed_ordinary, &om, &phases)
        .unwrap()
        .0;
    let prepared = reference
        .prepare_joint_stream_section(&observed_ordinary, op, &entrance)
        .unwrap();
    let final_ordinary = reference
        .commit_joint_prediction(&mut observed_ordinary, prepared, &entrance)
        .unwrap();
    if let Some(image) = &previous {
        let (mut cold, _) = image
            .restore(
                &reference,
                &resident.field,
                &Current::at_rest(&resident.field),
                opening,
                &mut reserve,
            )
            .unwrap();
        let cm = cold.moments().next().unwrap();
        let cp = reference.refine(&mut cold, &cm, &phases).unwrap().0;
        let prepared = reference
            .prepare_joint_stream_section(&cold, cp, &entrance)
            .unwrap();
        let final_cold = reference
            .commit_joint_prediction(&mut cold, prepared, &entrance)
            .unwrap();
        assert_eq!(final_native, final_cold);
    }
    println!(
        "mode_diagnostic later committed_prediction=true native_support={:?} native_emitted={:?} ordinary_support={:?} ordinary_emitted={:?} whole_family_changed={}",
        final_native.support(),
        final_native.emitted(),
        final_ordinary.support(),
        final_ordinary.emitted(),
        final_native != final_ordinary
    );
    println!(
        "mode_diagnostic terminal completed={} declared={} physical_birth={} total_ns={} source_public_bytes=8 new_native_mechanism=false",
        completed,
        passage[12..].len() / aperture,
        physical_birth,
        all_start.elapsed().as_nanos()
    );
}

// Exterior test transport, using the existing history-V2 stdin/stdout boundary.
// HNN owns no filesystem calls (guard 7). The source-bound exterior harness
// synchronizes the file, rename and directory, then returns EXACT saved bytes.
// The native learning ACK occurs only after that response is admitted here.
fn exchange_mode_current(label: &str, unit: usize, text: &str) -> String {
    let residue = crate::hnn::constitution::text_residue(text);
    println!(
        "mode_state_begin unit={unit} label={label} bytes={} residue={residue}",
        text.len()
    );
    print!("{text}");
    println!("mode_state_end unit={unit} label={label}");
    std::io::Write::flush(&mut std::io::stdout().lock()).unwrap();
    let mut input = std::io::stdin().lock();
    let mut header = String::new();
    std::io::BufRead::read_line(&mut input, &mut header).unwrap();
    assert_eq!(
        header,
        format!(
            "mode_saved unit={unit} label={label} bytes={} residue={residue}\n",
            text.len()
        )
    );
    let mut bytes = vec![0; text.len()];
    std::io::Read::read_exact(&mut input, &mut bytes).unwrap();
    let saved = String::from_utf8(bytes).unwrap();
    assert_eq!(saved, text);
    assert_eq!(crate::hnn::constitution::text_residue(&saved), residue);
    saved
}

fn observe_mode_whole(
    reference: &Reference,
    resident: &Resident,
    phases: &ReceivingPhases,
    entrance: &DrivenEntrance,
) -> JointWordFamily {
    let mut probe = resident.fork().unwrap();
    let moment = probe.moments().next().unwrap();
    let pending = reference.refine(&mut probe, &moment, phases).unwrap().0;
    let prepared = reference
        .prepare_joint_stream_section(&probe, pending, entrance)
        .unwrap();
    reference
        .commit_joint_prediction(&mut probe, prepared, entrance)
        .unwrap()
}

fn print_mode_persistence(resident: &Resident, unit: usize, arm: &str) {
    let gains = resident.constitution.resonator_gains();
    let energy = resident
        .constitution
        .ring_resonator(0)
        .and_then(|material| {
            let carry = resident.carried.as_ref()?;
            let [u, w] = carry.change.resonators[0].as_ref()?;
            let phase = carry.change.resonator_phases[0]?;
            Some(material.energy(phase, u, w).unwrap())
        });
    // This denominator is explicitly the source ring's field-storage wave
    // plus its loaded mode, not the energy of attached contacts or whole Field.
    let ring_storage = resident.carried.as_ref().map(|carry| {
        resident.field.ring(0).admittance()
            * dot(&carry.change.storage[0], &carry.change.storage[0])
            / integer(4)
    });
    let share = energy
        .as_ref()
        .zip(ring_storage.as_ref())
        .and_then(|(mode, storage)| {
            let sum = mode + storage;
            (!sum.is_zero()).then(|| mode / sum)
        });
    let receiving = resident.constitution.receiving_law(1).unwrap();
    println!(
        "mode_continuation persistence unit={} arm={} commit={} ring0_gains={:?} mode_energy={:?} source_ring_field_storage={:?} mode_share_of_declared_two_terms={:?} carry_ticks={:?} carried_resonator={:?} R={:?} receiving_Gram={:?} receiving_prior={}",
        unit,
        arm,
        resident.constitution.commit(),
        gains,
        energy,
        ring_storage,
        share,
        resident.carried.as_ref().map(|c| c.ticks),
        resident.carried.as_ref().map(|c| &c.change.resonators[0]),
        receiving.map(),
        receiving.gram(),
        receiving.prior_scale()
    );
}

#[test]
#[ignore = "requires the exterior durable state-frame/ACK transport"]
fn founded_mode_durably_resumes_remaining_genuine_sections_with_full_local_response() {
    let all_start = std::time::Instant::now();
    let (reference, mut resident, opening, entrance, phases, mut moment) = setup();
    let mut ordinary = resident.fork().unwrap();
    let mut ordinary_moment = ordinary.moments().next().unwrap();
    let (mut state, mut reserve) = state(&reference, &resident);
    let foreign = resident.fork().unwrap();
    assert_eq!(foreign.constitution.commit(), state.commit());
    assert!(state.admits(&foreign).is_err());
    println!("mode_continuation protocol=exterior_state_frame_ack active=true");
    let passage = bits();
    let aperture = phases.aperture();
    let law = LocalResponseLaw::new(Rat::one(), Rat::one()).unwrap();
    let mut birth_unit = None;
    let mut continued = 0;
    let mut previous_image: Option<ModeNavigationImage> = None;
    for (unit, actual) in passage[12..].chunks_exact(aperture).enumerate() {
        let start = std::time::Instant::now();
        let was_founded = state.founded.is_some();
        let population_before = state.population.reading();
        if !was_founded {
            assert_eq!(resident.constitution, ordinary.constitution);
            assert_eq!(resident.current, ordinary.current);
            assert_eq!(resident.carried, ordinary.carried);
            // A current overwritten before each decision; never an update tape.
            let prebirth = reference.continuing_construction(&resident, 0).unwrap();
            exchange_mode_current("prebirth", unit, &prebirth.to_text());
        }
        let pending = reference.refine(&mut resident, &moment, &phases).unwrap().0;
        let op = reference
            .refine(&mut ordinary, &ordinary_moment, &phases)
            .unwrap()
            .0;
        let prepared = (!was_founded).then(|| {
            reference
                .prepare_mode_read(&resident, pending, &state, &mut reserve)
                .unwrap()
        });
        if was_founded {
            assert!(
                reference
                    .prepare_mode_read(&resident, pending, &state, &mut reserve)
                    .is_err()
            );
        }
        let slot = &resident.pending[&pending];
        let ratio = slot.ratio.clone();
        let raw = slot.kept.as_ref().unwrap().faces.clone();
        let producer = resident.constitution.clone();
        let oslot = &ordinary.pending[&op];
        let oratio = oslot.ratio.clone();
        let oraw = oslot.kept.as_ref().unwrap().faces.clone();
        let oproducer = ordinary.constitution.clone();
        if was_founded {
            let trace = mode_physical_trace(&resident, slot, &producer, 0);
            assert_eq!(trace.raw, raw);
            println!(
                "mode_continuation executed unit={} opened_at={} ticks={} zero_onset={} drive_exponents={:?} rate_exponents={:?} energy_exponents={:?} carried_remainder_exponents={:?}",
                unit,
                trace.opened_at,
                trace.ticks,
                trace.zero_onset,
                trace
                    .drives
                    .iter()
                    .map(|v| v.iter().map(delta_exponent).collect::<Vec<_>>())
                    .collect::<Vec<_>>(),
                trace
                    .rates
                    .iter()
                    .map(|v| v.iter().map(delta_exponent).collect::<Vec<_>>())
                    .collect::<Vec<_>>(),
                trace
                    .energies
                    .iter()
                    .map(delta_exponent)
                    .collect::<Vec<_>>(),
                trace
                    .remainders
                    .iter()
                    .map(|v| v.iter().map(delta_exponent).collect::<Vec<_>>())
                    .collect::<Vec<_>>()
            );
        }
        let wave = reference
            .prepare_joint_stream_section(&resident, pending, &entrance)
            .unwrap();
        let owave = reference
            .prepare_joint_stream_section(&ordinary, op, &entrance)
            .unwrap();
        let released = reference
            .commit_joint_prediction(&mut resident, wave, &entrance)
            .unwrap();
        let oreleased = reference
            .commit_joint_prediction(&mut ordinary, owave, &entrance)
            .unwrap();
        println!(
            "mode_continuation whole unit={} after_birth={} response_series_changed={} full_family_changed={} native_support={:?} native_emitted={:?} ordinary_support={:?} ordinary_emitted={:?} native_width={:?} ordinary_width={:?}",
            unit,
            was_founded,
            released.responses() != oreleased.responses(),
            released != oreleased,
            released.support(),
            released.emitted(),
            oreleased.support(),
            oreleased.emitted(),
            released.width(),
            oreleased.width()
        );
        let actual_packet = packet(&resident.field, &entrance, actual);
        let staged = arrived(&reference, &mut resident, pending, &actual_packet);
        let ostaged = arrived(&reference, &mut ordinary, op, &actual_packet);
        // Both native forwards above precede target entry. Only the genuine
        // preceding actual prefix is supplied to detached conditional scoring.
        for j in 0..aperture {
            let b = ratio
                .phases()
                .conditional_read(&producer, ratio.address(), &raw, &actual[..j])
                .unwrap();
            let o = oratio
                .phases()
                .conditional_read(&oproducer, oratio.address(), &oraw, &actual[..j])
                .unwrap();
            let bc = &b.classes[actual[j]].model_code;
            let oc = &o.classes[actual[j]].model_code;
            println!(
                "mode_continuation novel_code unit={} station={} public_bit_position={} actual={} born={:?} ordinary={:?} born_minus_ordinary={:?}",
                unit,
                j,
                (12 + unit * aperture + j) % 8,
                actual[j],
                bc,
                oc,
                interval_difference(bc, oc)
            );
        }
        let context = CaptureContext::declare(
            "mode-current-public-1".into(),
            (12 + (unit + 1) * aperture).to_string().into_bytes(),
        )
        .unwrap();
        let ordinary_awaiting = reference
            .respond_locally_capturable_realized(
                ordinary,
                ostaged,
                0,
                context.clone(),
                &law,
                LocalResponseAuditRequest::NotRequested,
                false,
                &mut HostLocalResponseArithmetic,
            )
            .unwrap();
        let mut ordinary_saved_text = None;
        let (ordinary_next, ordinary_response, _) = ordinary_awaiting
            .try_capture(|image| {
                ordinary_saved_text =
                    Some(exchange_mode_current("ordinary", unit, &image.to_string()));
                Ok::<_, ()>(())
            })
            .unwrap()
            .acknowledge(|_| Ok::<_, ()>(()))
            .unwrap();
        let awaiting = if was_founded {
            assert!(!state.retired_by_native(&resident).unwrap());
            if continued == 0 {
                let refused = reference
                    .retire_released_mode_current_capturable_realized(
                        resident,
                        staged,
                        state.clone(),
                        0,
                        context.clone(),
                        &law,
                        LocalResponseAuditRequest::NotRequested,
                        false,
                        &mut HostLocalResponseArithmetic,
                    )
                    .unwrap_err();
                resident = refused.resident;
                assert_eq!(refused.navigation, state);
            }
            reference
                .respond_locally_with_mode_current_capturable_realized(
                    resident,
                    staged,
                    state,
                    0,
                    context,
                    &law,
                    LocalResponseAuditRequest::NotRequested,
                    false,
                    &mut HostLocalResponseArithmetic,
                    &mut reserve,
                )
                .unwrap()
        } else {
            let nomination = reference
                .nominate_reached_mode(&resident, staged, prepared.unwrap(), &state, &mut reserve)
                .unwrap();
            println!(
                "mode_continuation nomination unit={} selected={:?} weights={:?}",
                unit,
                nomination.selected(),
                nomination.weights()
            );
            reference
                .respond_locally_navigated_capturable_realized(
                    resident,
                    nomination,
                    0,
                    context,
                    &law,
                    LocalResponseAuditRequest::NotRequested,
                    false,
                    &mut DeclarationReserve::allocate(1 << 20).unwrap(),
                    &mut HostLocalResponseArithmetic,
                    &mut reserve,
                )
                .unwrap()
        };
        let image = awaiting.image().unwrap();
        let text = image.to_string();
        let retry_capture = if was_founded && continued == 0 {
            let failure = awaiting
                .try_capture(|_| Err("injected sink refusal"))
                .unwrap_err();
            let retry = failure.retry();
            assert_eq!(retry.image().unwrap(), image);
            retry
        } else {
            awaiting
        };
        let mut native_saved_text = None;
        let captured = retry_capture
            .try_capture(|image| {
                native_saved_text = Some(exchange_mode_current("born", unit, &image.to_string()));
                Ok::<_, ()>(())
            })
            .unwrap();
        let captured = if was_founded && continued == 0 {
            captured
                .acknowledge(|_| Err("injected ACK refusal"))
                .unwrap_err()
                .retry()
        } else {
            captured
        };
        let (next, next_state, response, _) = captured.acknowledge(|_| Ok::<_, ()>(())).unwrap();
        if was_founded {
            assert_eq!(population_before, next_state.population.reading());
            assert!(response.birth.is_none());
            continued += 1;
        }
        let born_now = matches!(&response.birth, Some(ModeBirthOutcome::Admitted(_)));
        if born_now {
            assert!(birth_unit.replace(unit).is_none());
            let member = &next_state.members[next_state.founded.unwrap()];
            println!(
                "mode_continuation birth unit={} commit={} address={:?} tangent={:?} decay={:?} angular_rate={:?} multiplier={:?}",
                unit,
                next.constitution.commit(),
                member.address(),
                member.tangent(),
                member.decay(),
                member.angular_rate(),
                member.multiplier()
            );
        }
        println!(
            "mode_continuation response unit={} arm=born families={:?} resonator_work={:?} receiving={} landmarks={} birth={:?}",
            unit,
            response.ordinary.response.families,
            response.ordinary.response.resonator_work,
            response.ordinary.response.receiving,
            response.ordinary.response.landmarks,
            response.birth
        );
        println!(
            "mode_continuation response unit={} arm=ordinary families={:?} resonator_work={:?} receiving={} landmarks={}",
            unit,
            ordinary_response.response.families,
            ordinary_response.response.resonator_work,
            ordinary_response.response.receiving,
            ordinary_response.response.landmarks
        );
        print_mode_persistence(&next, unit, "born");
        print_mode_persistence(&ordinary_next, unit, "ordinary");
        // The exterior returned bytes read FROM synchronized files, not an
        // in-memory echo. Both old handles lose authority on fresh issuers.
        let native_saved_text = native_saved_text.unwrap();
        let ordinary_saved_text = ordinary_saved_text.unwrap();
        let saved: ModeNavigationImage = native_saved_text.parse().unwrap();
        assert_eq!(saved, image);
        assert!(saved.navigation.admits(&next).is_err());
        if born_now {
            let begin = text.find("publication-current 1\n").unwrap();
            let end = text.rfind("mode-check ").unwrap();
            let mixed = format!("{}{}{}", &text[..begin], ordinary_saved_text, &text[end..]);
            assert!(mixed.parse::<ModeNavigationImage>().is_err());
        }
        let ordinary_saved: PublicationImage = ordinary_saved_text.parse().unwrap();
        let (cold, cold_state) = saved
            .restore(
                &reference,
                &next.field,
                &Current::at_rest(&next.field),
                opening.clone(),
                &mut reserve,
            )
            .unwrap();
        let ordinary_cold = ordinary_saved
            .restore(
                &reference,
                &ordinary_next.field,
                &Current::at_rest(&ordinary_next.field),
                opening.clone(),
            )
            .unwrap();
        assert_eq!(
            observe_mode_whole(&reference, &next, &phases, &entrance),
            observe_mode_whole(&reference, &cold, &phases, &entrance)
        );
        assert_eq!(
            observe_mode_whole(&reference, &ordinary_next, &phases, &entrance),
            observe_mode_whole(&reference, &ordinary_cold, &phases, &entrance)
        );
        assert_eq!(next.carried, cold.carried);
        assert_eq!(next.constitution, cold.constitution);
        assert_eq!(next_state, cold_state);
        resident = cold;
        state = cold_state;
        ordinary = ordinary_cold;
        let old_moment = moment;
        assert!(
            reference
                .refine(&mut resident, &old_moment, &phases)
                .is_err()
        );
        moment = resident.moments().next().unwrap();
        ordinary_moment = ordinary.moments().next().unwrap();
        previous_image = Some(saved);
        println!(
            "mode_continuation publication unit={} actual={:?} commit={} born_now={} continued={} saved_native_bytes={} saved_ordinary_bytes={} cold_both=true elapsed_ns={}",
            unit,
            actual,
            resident.constitution.commit(),
            born_now,
            continued,
            native_saved_text.len(),
            ordinary_saved_text.len(),
            start.elapsed().as_nanos()
        );
    }
    let b = observe_mode_whole(&reference, &resident, &phases, &entrance);
    let o = observe_mode_whole(&reference, &ordinary, &phases, &entrance);
    println!(
        "mode_continuation terminal sections={} first_birth={:?} subsequent_sections={} final_commit={} later_responses_changed={} later_family_changed={} native_support={:?} native_emitted={:?} ordinary_support={:?} ordinary_emitted={:?} total_ns={} durable_image_present={}",
        passage[12..].len() / aperture,
        birth_unit,
        continued,
        resident.constitution.commit(),
        b.responses() != o.responses(),
        b != o,
        b.support(),
        b.emitted(),
        o.support(),
        o.emitted(),
        all_start.elapsed().as_nanos(),
        previous_image.is_some()
    );
    assert!(
        birth_unit.is_some(),
        "the declared public passage did not attain the founded continuation scope"
    );
    assert!(
        continued > 0,
        "no genuinely later section reached founded continuation"
    );
}
