//! One combined consuming test; no production learner or authority is duplicated.
//! Whole same-Word response families and actual joint source emission (Refs #73, #148).
//! Source placements are a declared finite control future, not a symbolic input-stream or useful prose claim.

use holonics::compression::landmark::context::{BaseMeasure, StopPrior};
use holonics::geometry::{RatVec3, screw::ScrewGenerator};
use holonics::hnn::encoding::{BoundaryIncidence, DrivenEntrance};
use holonics::hnn::field::{ContactDeclaration, CribDeclaration, ReceiverDeclaration};
use holonics::hnn::port::{ExecutionPort, Handle, MomentId, PendingId};
use holonics::hnn::receiving::ReceivingPhases;
use holonics::hnn::reference::{Reference, Resident};
use holonics::hnn::{
    Constitution, ConstitutionRead, Current, Encoded, Field, FieldDeclaration, RingDeclaration,
};
use holonics::ratio::{integer, rat};

use holonics::hnn::constitution::coarsening::{
    ReceivingPrecisionActionFamily, ReceivingPrecisionCell, ReceivingPrecisionFamily,
    ReceivingPrecisionScanBudget,
};
use holonics::hnn::constitution::{Lattice, Locus, gamma_length};
use holonics::ratio::Rat;
use num_traits::{Signed, Zero};
fn fixture() -> (Field, Constitution, DrivenEntrance, ReceivingPhases) {
    fixture_budget(1 << 40)
}

fn fixture_budget(budget: u64) -> (Field, Constitution, DrivenEntrance, ReceivingPhases) {
    fixture_population(budget, 1 << 16)
}

fn fixture_population(
    budget: u64,
    population: u64,
) -> (Field, Constitution, DrivenEntrance, ReceivingPhases) {
    fixture_aperture(budget, population, 4)
}

fn fixture_aperture(
    budget: u64,
    population: u64,
    aperture: usize,
) -> (Field, Constitution, DrivenEntrance, ReceivingPhases) {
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
    let field = Field::declare(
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
            offsets: vec![],
            alphabet: 2,
            step: integer(1),
            exponent_grain: 1,
            receivers: vec![ReceiverDeclaration {
                ring: 1,
                aperture,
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
    .unwrap();
    let theta = Constitution::initial(&field, budget).unwrap();
    let entrance =
        DrivenEntrance::found(&field, 0, BoundaryIncidence::declared(vec![0, 1]).unwrap()).unwrap();
    let phases = ReceivingPhases::declare(
        &field,
        &theta,
        &Current::at_rest(&field),
        &field.receivers()[0],
    )
    .unwrap();
    (field, theta, entrance, phases)
}

fn packet(field: &Field, entrance: &DrivenEntrance, labels: &[usize]) -> Encoded {
    entrance.admit(field, &[labels.to_vec()]).unwrap().remove(0)
}

fn bits(text: &str) -> Vec<usize> {
    text.as_bytes()
        .iter()
        .flat_map(|byte| (0..8).rev().map(move |bit| usize::from((byte >> bit) & 1)))
        .collect()
}

fn enter(
    reference: &Reference,
    resident: &mut Resident,
    mut moment: Option<MomentId>,
    packet: &Encoded,
) -> MomentId {
    let mut at = 0;
    while at < packet.len() {
        let (id, received) = reference
            .ingest(
                resident,
                moment.as_ref(),
                &packet.part(at..packet.len()).unwrap(),
            )
            .unwrap();
        at += received.forward.cells;
        moment = Some(id);
        if received.forward.carry_out {
            let family = resident.admitted().to_vec();
            reference.close_aeon(resident, &family).unwrap();
        }
    }
    moment.unwrap()
}

fn actual_return(
    reference: &Reference,
    resident: &mut Resident,
    pending: PendingId,
    actual: &Encoded,
) {
    loop {
        let receipt = reference.return_section(resident, pending, actual).unwrap();
        if receipt
            .arrival
            .as_ref()
            .is_some_and(|a| a.forward.carry_out)
        {
            let family = resident.admitted().to_vec();
            reference.close_aeon(resident, &family).unwrap();
        }
        assert!(receipt.refusal.is_none());
        if receipt.complete() {
            break;
        }
    }
}

fn finish_emission(
    reference: &Reference,
    resident: &mut Resident,
    entrance: &DrivenEntrance,
    pending: PendingId,
    mut receipt: holonics::hnn::reference::JointEmissionAcknowledgement,
) {
    loop {
        println!(
            "actual generated prefix {:?}, total {}",
            receipt.entered, receipt.total
        );
        assert!(receipt.refusal.is_none());
        if receipt
            .arrival
            .as_ref()
            .is_some_and(|a| a.forward.carry_out)
        {
            let family = resident.admitted().to_vec();
            reference.close_aeon(resident, &family).unwrap();
        }
        if receipt.complete() {
            break;
        }
        receipt = reference
            .resume_joint_emission(resident, pending, entrance)
            .unwrap();
    }
}

fn formed(
    reference: &Reference,
    field: &Field,
    theta: &Constitution,
    entrance: &DrivenEntrance,
    phases: &ReceivingPhases,
) -> (Resident, MomentId) {
    let mut resident = reference
        .mount_with(field, &Current::at_rest(field), theta.clone())
        .unwrap();
    let source = packet(
        field,
        entrance,
        &bits("A continuing field of complex parametrons."),
    );
    let moment = enter(reference, &mut resident, None, &source);
    for classes in bits("Θ")[..8].chunks(phases.aperture()) {
        let pending = reference.refine(&mut resident, &moment, phases).unwrap().0;
        actual_return(
            reference,
            &mut resident,
            pending,
            &packet(field, entrance, classes),
        );
        let (staged, _) = reference
            .compare(&mut resident, pending, &packet(field, entrance, classes))
            .unwrap();
        reference.deposit(&mut resident, staged).unwrap();
    }
    (resident, moment)
}

// Target-independent current-Word declaration. The actual private comparison
// owner independently checks every sample against this finite attained box.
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

#[test]
fn full_precision_refusal_keeps_the_original_staged_full_deposit_usable() {
    let (field, theta, entrance, phases) = fixture();
    let reference = Reference::new(8, u64::MAX);
    let (mut resident, moment) = formed(&reference, &field, &theta, &entrance, &phases);
    let pending = reference.refine(&mut resident, &moment, &phases).unwrap().0;
    let (family, _) = precision_family(&reference, &resident, &field, pending, &phases);
    let actual = packet(&field, &entrance, &bits("Θ.")[8..12]);
    actual_return(&reference, &mut resident, pending, &actual);
    let (staged, comparison) = reference.compare(&mut resident, pending, &actual).unwrap();
    let before = format!("{resident:?}");
    let handles = reference.read(&resident).unwrap();
    let mut malformed = comparison.clone();
    malformed.phases.clear();
    assert!(
        reference
            .deposit_with_receiving_precision(&mut resident, staged, &malformed, &family)
            .is_err()
    );
    assert_eq!(before, format!("{resident:?}"));
    assert_eq!(handles, reference.read(&resident).unwrap());
    let no_workspace = ReceivingPrecisionActionFamily::declare(
        ReceivingPrecisionFamily::declare(
            phases.ring(),
            phases.grain(),
            vec![ReceivingPrecisionCell::Native],
            vec![integer(64); field.ring(phases.ring()).width()],
            integer(0),
            integer(0),
            ReceivingPrecisionScanBudget {
                cells: 1,
                row_products: 0,
                bits: 0,
            },
        )
        .unwrap(),
        2,
    )
    .unwrap();
    assert!(
        reference
            .deposit_with_receiving_precision(&mut resident, staged, &comparison, &no_workspace)
            .is_err()
    );
    assert_eq!(before, format!("{resident:?}"));
    assert_eq!(handles, reference.read(&resident).unwrap());
    let published = reference.deposit(&mut resident, staged).unwrap();
    assert_eq!(
        published.deposit.landmarks,
        comparison.deposit.landmarks().len() as u64
    );
    assert!(published.deposit.loci.len() > 1);
}

#[test]
fn full_precision_progress_reads_the_identical_candidate_and_publication() {
    use std::sync::{Arc, Mutex};
    let (field, theta, entrance, phases) = fixture();
    let reference = Reference::new(8, u64::MAX);
    let (mut plain, a) = formed(&reference, &field, &theta, &entrance, &phases);
    let (mut observed, b) = formed(&reference, &field, &theta, &entrance, &phases);
    let pa = reference.refine(&mut plain, &a, &phases).unwrap().0;
    let pb = reference.refine(&mut observed, &b, &phases).unwrap().0;
    let (family, _) = precision_family(&reference, &plain, &field, pa, &phases);
    let actual = packet(&field, &entrance, &bits("Θ.")[8..12]);
    actual_return(&reference, &mut plain, pa, &actual);
    actual_return(&reference, &mut observed, pb, &actual);
    let (sa, ca) = reference.compare(&mut plain, pa, &actual).unwrap();
    let (sb, cb) = reference.compare(&mut observed, pb, &actual).unwrap();
    let receipts = Arc::new(Mutex::new(Vec::new()));
    let output = Arc::clone(&receipts);
    let ra = reference.deposit_with_receiving_precision(&mut plain, sa, &ca, &family).unwrap();
    let rb = reference.deposit_with_receiving_precision_observed(
        &mut observed, sb, &cb, &family,
        Arc::new(move |receipt| output.lock().unwrap().push(*receipt)),
    ).unwrap();
    // Independent native loci charge these two categories through the same
    // shared owner in Rayon completion order. Keep every serial barrier and
    // every other operation in place, comparing only each maximal native
    // successor/chart charge block in a canonical order. This proves parity
    // for completed admitted candidates, not identical early resource-refusal
    // prefixes near a cap.
    let canonical_parallel = |series: &mut Vec<(&'static str, usize)>| {
        let native = |name: &str| matches!(name,
            "complete native prox/phase/pair and actual prospective prior-chart work upper"
            | "actual native ChartReading including moved/held prior certificate serialized scratch");
        let mut at = 0;
        while at < series.len() {
            if !native(series[at].0) { at += 1; continue; }
            let mut end = at + 1;
            while end < series.len() && native(series[end].0) { end += 1; }
            series[at..end].sort_unstable();
            at = end;
        }
    };
    let mut plain_reading = ra.action.clone();
    let mut observed_reading = rb.action.clone();
    canonical_parallel(&mut plain_reading.work_series);
    canonical_parallel(&mut observed_reading.work_series);
    assert_eq!(plain_reading, observed_reading);
    assert_eq!(ra.publication.is_some(), rb.publication.is_some());
    assert_eq!(plain.constitution(), observed.constitution());
    assert_eq!(plain.current(), observed.current());
    assert_eq!(plain.carried(), observed.carried());
    assert_eq!(plain.moment(&a), observed.moment(&b));
    let receipts = receipts.lock().unwrap();
    assert!(receipts.iter().any(|r| r.stage == "all native loci preparation:start"));
    assert!(receipts.iter().any(|r| r.stage == "native prox/phase/prior successor:start"));
    assert!(receipts.iter().any(|r| r.stage == "receiving endpoint preview:start" && r.step_exponent.is_some()));
    assert!(receipts.iter().all(|r| r.previews <= ra.action.previews && r.row_products <= ra.action.row_products));
}

#[test]
fn generated_actual_return_keeps_full_learning_through_certified_precision() {
    let (field, theta, entrance, phases) = fixture();
    let reference = Reference::new(8, u64::MAX);
    // The complete exterior packet and its four returned sections are fixed
    // before any new emission. Neither Hold nor refusal repeats a target.
    let truth = bits("Θ.");
    assert_eq!(truth.len(), 24);
    let returned_sections = truth[8..]
        .chunks(phases.aperture())
        .map(|classes| packet(&field, &entrance, classes))
        .collect::<Vec<_>>();
    assert_eq!(returned_sections.len(), 4);
    let mut outcomes = Vec::new();
    for publish in [true, false] {
        let (mut resident, moment) = formed(&reference, &field, &theta, &entrance, &phases);
        let mut first_emitted = None;
        let mut histories = Vec::new();
        let mut non_native_at = None;
        let mut codec_publications = 0;
        let mut full_publications = 0;
        let mut held_only_publications = 0;
        let mut other_native_movements = 0;
        for (section, actual) in returned_sections.iter().enumerate() {
            let pending = reference.refine(&mut resident, &moment, &phases).unwrap().0;
            let (family, _) = precision_family(&reference, &resident, &field, pending, &phases);
            let prepared = reference
                .prepare_joint_section(&resident, pending, &entrance)
                .unwrap();
            let whole = prepared.family().clone();
            if section == 0 {
                first_emitted = Some(whole.emitted().expect("formed whole emission").to_vec());
                let committed = reference
                    .commit_joint_section(&mut resident, prepared, &entrance)
                    .unwrap();
                finish_emission(
                    &reference,
                    &mut resident,
                    &entrance,
                    pending,
                    committed.emission.unwrap(),
                );
            }
            // Later emitted alternatives are read but not entered: both arms
            // receive the SAME independently arrived packet and native clocks.
            actual_return(&reference, &mut resident, pending, actual);
            let source = resident.moment(&moment).unwrap().clone();
            let current = resident.current().clone();
            let carry = resident.carried().cloned();
            let material = resident.constitution().clone();
            if publish {
                let had_codec = material.receiving_precision_mesh(phases.ring()).is_some();
                let (staged, comparison) =
                    reference.compare(&mut resident, pending, actual).unwrap();
                let reached_landmarks = comparison.deposit.landmarks().len() as u64;
                assert!(reached_landmarks > 0);
                assert!(!comparison.deposit.receiving().is_empty());
                assert!(
                    comparison.deposit.linear().iter().any(|step| step.locus
                        != holonics::hnn::constitution::LinearLocus::Receiving(phases.ring()))
                        || !comparison.deposit.factors().is_empty()
                );
                let handles = reference.read(&resident).unwrap();
                let before = format!("{:?}", resident);
                if had_codec {
                    assert!(reference.deposit(&mut resident, staged).is_err());
                    assert_eq!(before, format!("{:?}", resident));
                }
                match reference.deposit_with_receiving_precision(
                    &mut resident,
                    staged,
                    &comparison,
                    &family,
                ) {
                    Err(error) => {
                        eprintln!(
                            "combined_full_refusal section={} error={:?}",
                            section, error
                        );
                        assert_eq!(before, format!("{:?}", resident));
                        assert_eq!(reference.read(&resident).unwrap(), handles);
                        reference
                            .discard(&mut resident, Handle::Staged(staged))
                            .unwrap();
                    }
                    Ok(returned) => {
                        for (index, candidate) in returned.action.candidates.iter().enumerate() {
                            eprintln!(
                                "combined_full_candidate section={} index={} cell={:?} prior={} eta={} price={:?} phase={:?} refusal={:?}",
                                section,
                                index,
                                candidate.cell,
                                candidate.prior_moving,
                                candidate.eta,
                                candidate.complete_price,
                                candidate.phase,
                                candidate.refusal
                            );
                        }
                        eprintln!(
                            "combined_full_action section={} selected={:?} hold={:?} work={:?}",
                            section,
                            returned.action.selected,
                            returned.action.hold,
                            returned.action.work_series
                        );
                        if let Some(publication) = returned.publication.as_ref() {
                            full_publications += 1;
                            let selected =
                                &returned.action.candidates[returned.action.selected.unwrap()];
                            let deposited = &publication.deposit;
                            let eligible_moved =
                                returned.action.candidates.iter().any(|candidate| {
                                    candidate.cell == selected.cell
                                        && candidate.prior_moving
                                        && candidate.refusal.is_none()
                                });
                            if !selected.prior_moving && !eligible_moved {
                                held_only_publications += 1;
                            }
                            assert_eq!(deposited.landmarks, reached_landmarks);
                            assert!(deposited.loci.len() > 1);
                            assert!(deposited.loci.contains(&Locus::ReceivingMap(phases.ring())));
                            assert!(deposited.joint.as_ref().unwrap().holds());
                            let tree_steps = comparison
                                .deposit
                                .landmarks()
                                .iter()
                                .filter(|step| step.ring == phases.ring())
                                .count() as u64;
                            let population_steps =
                                u64::try_from(comparison.deposit.receiving().len()).unwrap();
                            let old_tree = material.landmarks(phases.ring()).unwrap();
                            let next_tree =
                                resident.constitution().landmarks(phases.ring()).unwrap();
                            let old_population = material.population(phases.ring()).unwrap();
                            let next_population =
                                resident.constitution().population(phases.ring()).unwrap();
                            assert_eq!(next_tree.passed(), old_tree.passed() + tree_steps);
                            assert_eq!(
                                next_population.cells(),
                                old_population.cells() + population_steps
                            );
                            eprintln!(
                                "combined_full_reached_series section={} tree_passed={}->{} population_cells={}->{} tree_faces={:?}->{:?} population_reading={:?}->{:?}",
                                section,
                                old_tree.passed(),
                                next_tree.passed(),
                                old_population.cells(),
                                next_population.cells(),
                                phases
                                    .tree_faces(&material, resident.address(), &[])
                                    .unwrap(),
                                phases
                                    .tree_faces(resident.constitution(), resident.address(), &[])
                                    .unwrap(),
                                old_population.reading(),
                                next_population.reading()
                            );
                            let other_moved = (0..field.rings().len()).any(|g| {
                                resident.constitution().source_port(g) != material.source_port(g)
                                    || resident.constitution().passive_factor(g)
                                        != material.passive_factor(g)
                            }) || (0..field.contacts().len()).any(|a| {
                                resident.constitution().contact_storage(a)
                                    != material.contact_storage(a)
                                    || resident.constitution().contact_stiffness(a)
                                        != material.contact_stiffness(a)
                                    || resident.constitution().contact_dissipation(a)
                                        != material.contact_dissipation(a)
                            });
                            other_native_movements += usize::from(other_moved);
                            if had_codec {
                                codec_publications += 1;
                            }
                            if matches!(selected.cell, ReceivingPrecisionCell::Fixed(_)) {
                                assert_eq!(
                                    resident
                                        .constitution()
                                        .receiving_precision_mesh(phases.ring()),
                                    Some((selected.map_mesh, phases.grain()))
                                );
                                if !had_codec {
                                    non_native_at = Some(section);
                                }
                            }
                            eprintln!(
                                "combined_full_publication section={} cell={:?} had_codec={} landmarks={} other_native_moved={} loci={:?}",
                                section,
                                selected.cell,
                                had_codec,
                                deposited.landmarks,
                                other_moved,
                                deposited.loci
                            );
                        } else {
                            assert_eq!(before, format!("{:?}", resident));
                            assert_eq!(reference.read(&resident).unwrap(), handles);
                            reference
                                .discard(&mut resident, Handle::Staged(staged))
                                .unwrap();
                        }
                    }
                }
            } else {
                reference
                    .discard(&mut resident, Handle::Pending(pending))
                    .unwrap();
                assert_eq!(resident.constitution(), &material);
            }
            // A material action itself never replays arrival or advances primal
            // carry. Later native passages may differ under changed material.
            assert_eq!(resident.current(), &current);
            assert_eq!(resident.moment(&moment), Some(&source));
            assert_eq!(resident.carried(), carry.as_ref());
            histories.push((current, source, whole));
        }
        eprintln!(
            "combined_full_completed arm={} publications={} codec_publications={} non_native_at={:?} other_native_movements={} held_only_publications={}",
            publish,
            full_publications,
            codec_publications,
            non_native_at,
            other_native_movements,
            held_only_publications
        );
        outcomes.push((
            first_emitted.unwrap(),
            histories,
            non_native_at,
            codec_publications,
            full_publications,
            other_native_movements,
            held_only_publications,
        ));
    }
    assert_eq!(outcomes[0].0, outcomes[1].0);
    for (corrected, withheld) in outcomes[0].1.iter().zip(&outcomes[1].1) {
        assert_eq!(corrected.0, withheld.0);
        assert_eq!(corrected.1, withheld.1);
    }
    let installed = outcomes[0]
        .2
        .expect("fixed external span needs an actual non-Native full publication");
    assert!(
        outcomes[0].3 > 0,
        "installed codec retains later full learning"
    );
    assert!(outcomes[0].4 > 1);
    assert!(
        outcomes[0].6 > 0,
        "a valid held-only candidate is not blocked by a refused moved counterpart"
    );
    assert!(
        outcomes[0].5 > 0,
        "the full original reached native steps remain able to move material"
    );
    assert!(
        outcomes[0]
            .1
            .iter()
            .zip(&outcomes[1].1)
            .enumerate()
            .any(|(section, (a, b))| section > installed && a.2.responses() != b.2.responses())
    );
    eprintln!(
        "combined_full_generation_precision actual_emission=true independent_returns=4 full_tree_population_native=true later_codec_learning=true later_whole_conduct_changed=true"
    );
}
