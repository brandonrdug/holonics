//! Read-only decomposition at the existing matched native pair witness.
use super::*;
use crate::compression::landmark::context::{BaseMeasure, StopPrior};
use crate::geometry::{RatVec3, screw::ScrewGenerator};
use crate::hnn::encoding::{BoundaryIncidence, DrivenEntrance};
use crate::hnn::field::{ContactDeclaration, CribDeclaration, ReceiverDeclaration};
use crate::hnn::port::{ExecutionPort, MomentId, PendingId};
use crate::hnn::receiving::ReceivingPhases;
use crate::hnn::reference::{Reference, Resident};
use crate::hnn::{Constitution, Current, Encoded, Field, FieldDeclaration, RingDeclaration};
use crate::ratio::{integer, rat};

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
            offsets: vec![1],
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

fn bits(bytes: &[u8]) -> Vec<usize> {
    bytes
        .iter()
        .flat_map(|b| (0..8).rev().map(move |j| usize::from((b >> j) & 1)))
        .collect()
}
fn enter_span(
    reference: &Reference,
    resident: &mut Resident,
    field: &Field,
    entrance: &DrivenEntrance,
    moment: Option<MomentId>,
    classes: &[usize],
) -> MomentId {
    let input = packet(field, entrance, classes);
    let mut at = 0;
    let mut strand = moment;
    while at < input.len() {
        let (id, r) = reference
            .ingest(
                resident,
                strand.as_ref(),
                &input.part(at..input.len()).unwrap(),
            )
            .unwrap();
        at += r.forward.cells;
        strand = Some(id);
        if r.forward.carry_out {
            let family = resident.admitted().to_vec();
            reference.close_aeon(resident, &family).unwrap();
        }
    }
    strand.unwrap()
}
fn learned_from_actual_public_bytes(
    reference: &Reference,
    field: &Field,
    theta: &Constitution,
    entrance: &DrivenEntrance,
    phases: &ReceivingPhases,
) -> (Resident, MomentId) {
    let bytes = include_bytes!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../docs/THE_MACHINE.md"
    ));
    let raw = bits(&bytes[..2]);
    let mut resident = reference
        .mount_with(field, &Current::at_rest(field), theta.clone())
        .unwrap();
    let moment = enter_span(reference, &mut resident, field, entrance, None, &raw[..8]);
    for actual_values in raw[8..].chunks(phases.aperture()) {
        let pending = reference.refine(&mut resident, &moment, phases).unwrap().0;
        let actual = packet(field, entrance, actual_values);
        actual_return(reference, &mut resident, pending, &actual);
        let (staged, comparison) = reference.compare(&mut resident, pending, &actual).unwrap();
        let nonzero_pairs = comparison
            .deposit
            .factors()
            .iter()
            .filter(|step| {
                matches!(&step.gradient,
            crate::hnn::constitution::FactorGradient::PairPort {outputs,current,earlier,..}
            if outputs.iter().chain(current).chain(earlier).flatten().any(|x|*x!=integer(0)))
            })
            .count();
        println!(
            "actual public source bytes {:?}, comparison bits {:?}, nonzero_pair_covectors={}",
            bytes[..2].to_vec(),
            actual_values,
            nonzero_pairs
        );
        reference.deposit(&mut resident, staged).unwrap();
    }
    (resident, moment)
}
fn future_counts(
    field: &Field,
    entrance: &DrivenEntrance,
    source: &crate::hnn::SourceMoment,
    current: &Current,
    classes: &[usize],
) -> (crate::hnn::SourceMoment, Current) {
    let mut moment = source.clone();
    let mut at = current.clone();
    let cells = packet(field, entrance, classes);
    let mut n = 0;
    while n < cells.len() {
        let r = moment
            .ingest(field, &mut at, &cells.part(n..cells.len()).unwrap())
            .unwrap();
        n += r.cells;
        crate::hnn::moment::SourceCapacity::checked_of(&moment, field, &at).unwrap();
    }
    (moment, at)
}

#[test]
fn bounded_source_families_consume_each_members_actual_native_feature_enclosure() {
    let (field, theta, entrance, phases) = fixture_aperture(1 << 40, 1 << 16, 2);
    let reference = Reference::new(16, 1 << 40);
    let (mut resident, moment) =
        learned_from_actual_public_bytes(&reference, &field, &theta, &entrance, &phases);
    reference
        .declare_receiving_map_release(&mut resident, phases.ring())
        .unwrap();
    let pending = reference.refine(&mut resident, &moment, &phases).unwrap().0;
    let actual_read = reference
        .conditional_receiving_read(&resident, pending, &[])
        .unwrap();
    let point = (
        resident.constitution.clone(),
        resident.current.clone(),
        resident.carried.clone(),
        resident.address.clone(),
        resident.moments.clone(),
    );
    let words = native_words(field.alphabet(), phases.aperture()).unwrap();
    for ingress in [false, true] {
        let prepared = if ingress {
            reference.prepare_joint_stream_section(&resident, pending, &entrance)
        } else {
            reference.prepare_joint_section(&resident, pending, &entrance)
        }
        .unwrap();
        let family = prepared.family();
        assert_eq!(family.responses().len(), words.len() + 1);
        let slot = resident.pending.get(&pending).unwrap();
        let kept = slot.kept.as_ref().unwrap();
        let mut features = Vec::new();
        for response in family.responses() {
            let source = match &response.placement {
                None => prepared.source.clone(),
                Some(classes) if ingress => {
                    future_counts(
                        &field,
                        &entrance,
                        &prepared.source,
                        &prepared.current,
                        classes,
                    )
                    .0
                }
                Some(classes) => prepared
                    .source
                    .continued(
                        &field,
                        &prepared.current,
                        field.sources()[0],
                        &classes.iter().copied().map(Some).collect::<Vec<_>>(),
                    )
                    .unwrap(),
            };
            let storage = source
                .open_storage(&field, &resident.constitution, &prepared.current)
                .unwrap();
            let mut word = Word::open_received_storage(
                &field,
                storage,
                kept.word.operands().clone(),
                &slot.opening,
            )
            .unwrap();
            let anchors = word.forward(&phases).unwrap();
            let enclosures = response.enclosures.as_ref().unwrap();
            assert_eq!(enclosures.len(), phases.aperture());
            for (j, enclosure) in enclosures.iter().enumerate() {
                assert_eq!(
                    enclosure.feature(),
                    field
                        .ring(phases.ring())
                        .rotate(&anchors[j], &prepared.current.lift()[phases.ring()],)
                );
                assert_eq!(enclosure.executed().logits, response.raw.logits[j]);
                assert_eq!(
                    enclosure.release(),
                    &resident
                        .constitution
                        .receiving_map_release(phases.ring())
                        .unwrap()
                        .unwrap()
                );
            }
            features.push(
                enclosures
                    .iter()
                    .map(|e| e.feature().to_vec())
                    .collect::<Vec<_>>(),
            );
            assert!(!response.conditional.is_empty());
            for branch in &response.conditional {
                assert!(branch.readings.iter().all(|read| read.enclosure.is_some()));
                if response.placement.is_none() {
                    assert_eq!(branch.readings[0], actual_read);
                }
            }
        }
        assert!(
            features.iter().any(|feature| feature != &features[0]),
            "distinct source members do not borrow the deciding Word's anchors"
        );

        // The same actual native family with one omitted bound cannot silently
        // revert to the exact point law, including at a zero-valued bound.
        let mut missing = family.responses.clone();
        missing[1].enclosures = None;
        assert!(matches!(
            whole_family(&resident.constitution, &slot.ratio, missing, &words),
            Err(HnnError::Unadmitted {
                reason: "every conditional source member keeps its own declared native Map reference family"
            })
        ));
    }
    assert_eq!(
        (
            resident.constitution.clone(),
            resident.current.clone(),
            resident.carried.clone(),
            resident.address.clone(),
            resident.moments.clone(),
        ),
        point
    );
}

/// A diagnostic receiving split, with no changed selection or admission law.
/// `combined = R P^lambda anchor + k(address)/grain` at the actual kept Word.
fn split_read(resident: &Resident, pending: PendingId, source: &SourceMoment) -> (Faces, Faces) {
    let slot = &resident.pending[&pending];
    let kept = slot.kept.as_ref().unwrap();
    let current = slot.ratio.current(&resident.field).unwrap();
    let storage = source
        .open_storage(&resident.field, &resident.constitution, &current)
        .unwrap();
    let mut word = Word::open_received_storage(
        &resident.field,
        storage,
        kept.word.operands().clone(),
        &slot.opening,
    )
    .unwrap();
    let anchors = word.forward(slot.ratio.phases()).unwrap();
    let reads = anchors
        .iter()
        .map(|anchor| {
            slot.ratio
                .phases()
                .read(&resident.field, &resident.constitution, &current, anchor)
        })
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    let wave = Faces::of_reads(&reads, slot.ratio.phases().grain()).unwrap();
    let against = slot
        .ratio
        .against(&resident.constitution, &wave, &[])
        .unwrap();
    let trees = slot.ratio.tree_faces(&resident.constitution, &[]).unwrap();
    assert_eq!(against.trees, trees);
    assert_eq!(
        slot.ratio.phases().combine(&wave, &trees).unwrap(),
        against.faces
    );
    for (station, tree) in trees.iter().enumerate() {
        let tree_logits = crate::hnn::receiving::grain_logits(tree);
        for (row, tree_logit) in tree_logits.iter().enumerate() {
            assert_eq!(
                &wave.logits[station][row] + tree_logit,
                against.faces.logits[station][row]
            );
        }
        for (class, cell) in against.faces.faces[station].cells().iter().enumerate() {
            assert_eq!(
                cell.representative(tree.grain) + &cell.fibre,
                against.faces.logits[station][2 * class]
            );
        }
    }
    (wave, against.faces)
}

fn report_split(
    label: &str,
    resident: &Resident,
    pending: PendingId,
    left: &(Faces, Faces),
    right: &(Faces, Faces),
) {
    let slot = &resident.pending[&pending];
    let trees = slot.ratio.tree_faces(&resident.constitution, &[]).unwrap();
    for (station, tree) in trees.iter().enumerate() {
        let tree_logits = crate::hnn::receiving::grain_logits(tree);
        let tree_gap = &tree_logits[0] - &tree_logits[2];
        for (arm, (wave, combined)) in [("left", left), ("right", right)] {
            let raw = &wave.logits[station];
            let total = &combined.logits[station];
            let wave_gap = &raw[0] - &raw[2];
            let combined_gap = &total[0] - &total[2];
            assert_eq!(&wave_gap + &tree_gap, combined_gap);
            println!(
                "split label={label} station={station} arm={arm} tree_exponents={:?} grain={} raw={:?} combined={:?} wave_gap={} tree_gap={} combined_gap={} cells={:?}",
                tree.exponents,
                tree.grain,
                raw,
                total,
                wave_gap,
                tree_gap,
                combined_gap,
                combined.faces[station].cells()
            );
        }
        let delta: Vec<_> = left.0.logits[station]
            .iter()
            .zip(&right.0.logits[station])
            .map(|(a, b)| a - b)
            .collect();
        assert_eq!(
            delta,
            left.1.logits[station]
                .iter()
                .zip(&right.1.logits[station])
                .map(|(a, b)| a - b)
                .collect::<Vec<_>>()
        );
        println!("split label={label} station={station} exact_raw_delta={delta:?}");
    }
}

#[test]
fn matched_native_pair_signal_recombines_exactly_before_the_unchanged_leader_read() {
    let (field, theta, entrance, phases) = fixture();
    let reference = Reference::new(8, u64::MAX);
    let (mut trained, moment) =
        learned_from_actual_public_bytes(&reference, &field, &theta, &entrance, &phases);
    let pending = reference.refine(&mut trained, &moment, &phases).unwrap().0;
    let before = format!("{trained:?}");
    let prepared = reference
        .prepare_joint_stream_section(&trained, pending, &entrance)
        .unwrap();
    let source = trained.moment(&moment).unwrap();
    let configurations = [vec![0, 0, 1, 1], vec![0, 1, 1, 0]];
    let mut splits = Vec::new();
    for classes in &configurations {
        let (future, _) = future_counts(&field, &entrance, source, trained.current(), classes);
        let split = split_read(&trained, pending, &future);
        assert_eq!(
            split.1,
            prepared
                .family()
                .responses()
                .iter()
                .find(|r| r.placement.as_ref() == Some(classes))
                .unwrap()
                .faces
        );
        splits.push(split);
    }
    assert_ne!(splits[0].0.logits, splits[1].0.logits);
    assert_ne!(splits[0].1.logits, splits[1].1.logits);
    assert!(
        (0..phases.aperture()).any(|j| {
            splits[0].0.logits[j][0] != splits[1].0.logits[j][0]
                || splits[0].0.logits[j][2] != splits[1].0.logits[j][2]
        }),
        "the reached pair signal changes real logits, not only phase"
    );
    for (wave, combined) in &splits {
        assert!(
            (0..phases.aperture()).any(|j| {
                wave.logits[j][0] < wave.logits[j][2]
                    && combined.logits[j][0] > combined.logits[j][2]
            }),
            "the unchanged blind tree reverses an actually class-1-favored native wave"
        );
        assert!(
            combined
                .faces
                .iter()
                .all(|face| { crate::hnn::prediction::cell_leaders(face.cells()) == vec![0] })
        );
    }
    report_split(
        "future0011_vs0110",
        &trained,
        pending,
        &splits[0],
        &splits[1],
    );
    assert_eq!(format!("{trained:?}"), before);

    // Current primitive public-span witness: same learned law, same first counts,
    // same full Current/address, different actually reached native pair counts.
    let bytes = include_bytes!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../docs/THE_MACHINE.md"
    ));
    let mut spans = Vec::new();
    let mut contexts = Vec::new();
    for span in [&bytes[12..14], &bytes[16..18]] {
        let mut resident = reference
            .mount_with(
                &field,
                &Current::at_rest(&field),
                trained.constitution().clone(),
            )
            .unwrap();
        let moment = enter_span(
            &reference,
            &mut resident,
            &field,
            &entrance,
            None,
            &bits(span),
        );
        let pending = reference.refine(&mut resident, &moment, &phases).unwrap().0;
        let before = format!("{resident:?}");
        let family = reference
            .prepare_joint_stream_section(&resident, pending, &entrance)
            .unwrap();
        let split = split_read(&resident, pending, resident.moment(&moment).unwrap());
        assert_eq!(split.1, family.family().responses()[0].faces);
        assert_eq!(format!("{resident:?}"), before);
        spans.push(split);
        contexts.push((resident, pending));
    }
    assert_eq!(contexts[0].0.current(), contexts[1].0.current());
    assert_eq!(contexts[0].0.address(), contexts[1].0.address());
    let left_trees = contexts[0].0.pending[&contexts[0].1]
        .ratio
        .tree_faces(contexts[0].0.constitution(), &[])
        .unwrap();
    let right_trees = contexts[1].0.pending[&contexts[1].1]
        .ratio
        .tree_faces(contexts[1].0.constitution(), &[])
        .unwrap();
    assert_eq!(left_trees, right_trees);
    assert_ne!(spans[0].0.logits, spans[1].0.logits);
    let first_real_difference = (0..phases.aperture()).find(|&j| {
        spans[0].0.logits[j][0] != spans[1].0.logits[j][0]
            || spans[0].0.logits[j][2] != spans[1].0.logits[j][2]
    });
    assert_eq!(first_real_difference, Some(1));
    println!("split actual_e_colon_vsNN first_real_divergence_station=1");
    report_split(
        "actual_e_colon_vsNN",
        &contexts[0].0,
        contexts[0].1,
        &spans[0],
        &spans[1],
    );
}
