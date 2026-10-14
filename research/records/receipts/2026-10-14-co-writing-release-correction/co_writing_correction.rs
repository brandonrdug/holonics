//! The actual deciding slot survives release until its later boundary character returns.
//! Fixed public mechanics, not useful language or a privileged next-character predictor.
//! Refs #73, #148. The no-correction arm receives the same actual input and discards no input.

use holonics::compression::landmark::context::{BaseMeasure, StopPrior};
use holonics::geometry::{RatVec3, screw::ScrewGenerator};
use holonics::hnn::constitution::{ContinuingState, Lattice};
use holonics::hnn::encoding::{BoundaryIncidence, DrivenEntrance};
use holonics::hnn::field::{ContactDeclaration, CribDeclaration, ReceiverDeclaration};
use holonics::hnn::port::{ExecutionPort, Handle, MomentId, PendingId};
use holonics::hnn::prediction::ClassRelease;
use holonics::hnn::propagation::Operands;
use holonics::hnn::receiving::ReceivingPhases;
use holonics::hnn::reference::{
    CommittedArrival, Reception, RecordingDeclaration, Reference, Resident,
};
use holonics::hnn::ring::ResonatorMaterial;
use holonics::hnn::wave::MatchedWave;
use holonics::hnn::{
    Absorption, Constitution, Current, Encoded, Field, FieldDeclaration, HnnError, RingDeclaration,
};
use holonics::ratio::linear::ExactRatMatrix;
use holonics::ratio::{Rat, integer, rat};
use num_traits::Zero;

fn fixture() -> (Field, Constitution, usize, usize) {
    fixture_budget(1 << 40)
}

fn fixture_budget(budget: u64) -> (Field, Constitution, usize, usize) {
    let ring = |period, lock| RingDeclaration {
        period,
        screw: ScrewGenerator::new(RatVec3::from_i64(0, 0, 1), RatVec3::zero()),
        placements: (0..period)
            .map(|node| FieldDeclaration::quarter_turn(node, period))
            .collect(),
        lock,
        reflector: (0..period)
            .map(|p| ((period - p) % period) as usize)
            .collect(),
        admittance: integer(2),
        initial: 0,
    };
    let field = Field::declare(
        FieldDeclaration {
            rings: vec![
                ring(2, vec![0]),
                ring(2, vec![0]),
                ring(5, vec![1, 2, 3, 4]),
            ],
            contacts: vec![1, 2]
                .into_iter()
                .map(|to| ContactDeclaration {
                    from: 0,
                    to,
                    channel: vec![(0, 0), (1, 1)],
                    admittance: integer(2),
                    exponent: integer(if to == 1 { 2 } else { 0 }),
                })
                .collect(),
            loops: vec![],
            sources: vec![1, 2],
            offsets: vec![],
            alphabet: 5,
            step: integer(1),
            exponent_grain: 1,
            receivers: vec![ReceiverDeclaration {
                ring: 0,
                aperture: 1,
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
            population: 1 << 24,
            lattice: Default::default(),
        }
        .by_lattice_rule(),
    )
    .unwrap();
    // The same loaded public ring law used by the existing native returned-consequence tests.
    let identity = ExactRatMatrix::identity(field.ring(1).width()).unwrap();
    let theta = Constitution::initial(&field, budget)
        .unwrap()
        .with_ring_resonator(
            &field,
            1,
            ResonatorMaterial::new(
                identity.clone(),
                identity.scaled(&integer(2)),
                ExactRatMatrix::zero(identity.rows(), identity.columns()).unwrap(),
                None,
            )
            .unwrap(),
        )
        .unwrap();
    (field, theta, 1, 2)
}

fn cell(field: &Field, entrance: &DrivenEntrance, label: usize) -> Encoded {
    entrance.admit(field, &[vec![label]]).unwrap().remove(0)
}

fn close(reference: &Reference, resident: &mut Resident, carry_out: bool) {
    if carry_out {
        let family = resident.admitted().to_vec();
        reference.close_aeon(resident, &family).unwrap();
    }
}

fn refine(
    reference: &Reference,
    resident: &mut Resident,
    moment: Option<&MomentId>,
    phases: &ReceivingPhases,
    wave: &MatchedWave,
    from: usize,
    bind: Option<RecordingDeclaration>,
) -> PendingId {
    match moment {
        None => {
            reference
                .refine_recorded(resident, phases, wave, from, bind)
                .unwrap()
                .0
        }
        Some(moment) => {
            reference
                .refine_recorded_with(resident, moment, phases, wave, from, bind)
                .unwrap()
                .0
        }
    }
}

#[test]
fn a_committed_return_uses_its_deciding_slot_and_the_next_input_discriminates_publication() {
    let (field, theta, audio, text) = fixture();
    let reference =
        Reference::new(64, u64::MAX).with_reception(Reception::Carry(Absorption::Nothing));
    let incidence = BoundaryIncidence::declared(vec![1, 2, 3, 4]).unwrap();
    let entrance = DrivenEntrance::found(&field, text, incidence.clone()).unwrap();
    let current = Current::at_rest(&field);
    let phases = ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
    let per_slot = phases.junction_steps() - 1;
    let founding = theta.clone();
    let mut corrected = reference
        .mount_with(&field, &current, theta.clone())
        .unwrap();
    let mut withheld = reference.mount_with(&field, &current, theta).unwrap();
    let resonator = Operands::at_cut(&field, corrected.constitution(), corrected.current())
        .unwrap()
        .resonators()[audio]
        .clone()
        .unwrap();
    let mut samples: Vec<Rat> = (0..6 * per_slot)
        .map(|n| rat((n as i64 * 7919 % 4001) - 2000, 1 << 15))
        .collect();
    samples.extend(std::iter::repeat_n(Rat::zero(), 8 * per_slot));
    let wave = MatchedWave::new(
        resonator.admittance().clone(),
        resonator.hop().clone(),
        samples,
    )
    .unwrap();
    let bind = RecordingDeclaration {
        ring: audio,
        coordinate: 0,
        lattice: Some(Lattice::new(32)),
    };
    let mut from = 0;
    for n in 0..6 {
        for arm in [&mut corrected, &mut withheld] {
            let pending = refine(
                &reference,
                arm,
                None,
                &phases,
                &wave,
                from,
                (n == 0).then_some(bind),
            );
            reference.discard(arm, Handle::Pending(pending)).unwrap();
        }
        from += per_slot;
    }
    let mut moments = [None, None];
    // Common prior source arrivals. The actual next character below is fixed before release,
    // rather than selected by looking at an emission or manufactured by a task answer routine.
    for label in [0, 2] {
        for (arm, moment) in [&mut corrected, &mut withheld]
            .into_iter()
            .zip(&mut moments)
        {
            let input = cell(&field, &entrance, label);
            let pending = refine(&reference, arm, moment.as_ref(), &phases, &wave, from, None);
            let (staged, _) = reference.compare(arm, pending, &input).unwrap();
            reference.deposit(arm, staged).unwrap();
            let (entered, received) = reference.ingest(arm, moment.as_ref(), &input).unwrap();
            *moment = Some(entered);
            close(&reference, arm, received.forward.carry_out);
        }
        from += per_slot;
    }
    let before = corrected.constitution().clone();
    assert_eq!(corrected.constitution(), withheld.constitution());
    let actual = cell(&field, &entrance, 1);
    let mut decisions = Vec::new();
    for ((arm, moment), publish) in [&mut corrected, &mut withheld]
        .into_iter()
        .zip(&mut moments)
        .zip([true, false])
    {
        let deciding = refine(&reference, arm, moment.as_ref(), &phases, &wave, from, None);
        let committed = reference
            .commit_release(arm, deciding, &entrance, moment.as_ref())
            .unwrap();
        decisions.push(committed.release.clone());
        if let CommittedArrival::Entered {
            moment: entered,
            ingested,
            ..
        } = &committed.arrival
        {
            *moment = Some(*entered);
            close(&reference, arm, ingested.forward.carry_out);
        }
        let returned = reference
            .correct_release_return(arm, deciding, &actual, publish)
            .unwrap();
        assert_eq!(returned.arrival.forward.cells, 1);
        *moment = Some(returned.moment);
        assert_eq!(returned.publication.as_ref().unwrap().is_some(), publish);
        assert_eq!(returned.compared.is_some(), publish);
        assert!(
            matches!(
                reference.discard(arm, Handle::Pending(deciding)),
                Err(HnnError::UnknownHandle { .. })
            ),
            "the deciding slot is consumed exactly once after the actual return"
        );
    }
    assert_eq!(decisions[0], decisions[1]);
    assert_ne!(corrected.constitution(), &before);
    assert_eq!(withheld.constitution(), &before);
    assert_eq!(corrected.current(), withheld.current());
    from += per_slot;
    let mut readings = Vec::new();
    for (arm, moment) in [&mut corrected, &mut withheld].into_iter().zip(&moments) {
        let pending = refine(&reference, arm, moment.as_ref(), &phases, &wave, from, None);
        let faces = reference.release_faces(arm, &pending).unwrap();
        let class = ClassRelease::of_face(&faces.faces[0]).unwrap();
        readings.push((faces, class));
        reference.discard(arm, Handle::Pending(pending)).unwrap();
    }
    assert_ne!(
        readings[0].0, readings[1].0,
        "the same later pressure/source input must see the actual corrected material"
    );
    let output = |class: Option<usize>| {
        class
            .and_then(|class| incidence.label(class))
            .map(|label| char::from(b'A' + label as u8))
            .unwrap_or('_')
    };
    println!(
        "co-writing synthetic output: corrected \"{}\", withheld \"{}\"",
        output(readings[0].1.emitted),
        output(readings[1].1.emitted)
    );
    println!(
        "co-writing later classes: corrected {:?}, withheld {:?}",
        readings[0].1.emitted, readings[1].1.emitted
    );
    // Class/output change is measured explicitly, rather than inferred from material movement.
    println!(
        "co-writing actual class change: {}",
        readings[0].1.emitted != readings[1].1.emitted
    );
    assert_ne!(
        readings[0].1.emitted, readings[1].1.emitted,
        "this pinned observation discriminates an actual release, not merely a moved matrix"
    );

    // A generating passage is still refused by the whole-Resident serializer. The admitted
    // narrower scope here is constitution/carry plus an explicitly supplied exterior current;
    // it keeps no source moment, Arrived comparison, pending/staged handle or generating guard.
    // Both cold arms open the SAME new source at their declared saved current. No old slot or
    // emitting predecessor is borrowed, and no equality of the full live/cold passage is claimed.
    let later = cell(&field, &entrance, 0);
    let mut cold_releases = Vec::new();
    let mut cold_faces = Vec::new();
    for live in [&corrected, &withheld] {
        assert!(live.continuing_state(audio).is_err());
        let state = ContinuingState::from_text(
            &live
                .constitution()
                .continuing_state(audio)
                .unwrap()
                .with_carry(live.carried().cloned())
                .to_text(),
        )
        .unwrap();
        let exterior_lift: Vec<String> = live
            .current()
            .lift()
            .iter()
            .map(ToString::to_string)
            .collect();
        let exterior_current = Current::at(
            &field,
            exterior_lift.iter().map(|n| n.parse().unwrap()).collect(),
        )
        .unwrap();
        let mut cold = reference
            .mount_continued(&field, &exterior_current, founding.clone(), &state)
            .unwrap();
        assert_eq!(cold.constitution(), live.constitution());
        assert_eq!(cold.carried(), live.carried());
        let (moment, arrived) = reference.ingest(&mut cold, None, &later).unwrap();
        close(&reference, &mut cold, arrived.forward.carry_out);
        let declared = cold.admitted()[0].clone();
        let (pending, _) = reference.refine(&mut cold, &moment, &declared).unwrap();
        let faces = reference.release_faces(&cold, &pending).unwrap();
        let release = ClassRelease::of_face(&faces.faces[0]).unwrap();
        cold_releases.push(release.emitted);
        cold_faces.push(faces);
        reference
            .discard(&mut cold, Handle::Pending(pending))
            .unwrap();
    }
    println!(
        "co-writing cold later classes: corrected {:?}, withheld {:?}",
        cold_releases[0], cold_releases[1]
    );
    println!(
        "co-writing cold synthetic output: corrected \"{}\", withheld \"{}\"",
        output(cold_releases[0]),
        output(cold_releases[1])
    );
    assert_ne!(
        cold_faces[0], cold_faces[1],
        "the same fresh source must retain the correction's reading effect in the admitted cold scope"
    );
    // The development observation is class 3 in both cold arms: the narrowed fresh-source
    // future changes the reading but does not establish a changed cold class at this grain.
}

#[test]
fn release_correction_refuses_before_commit_and_consumes_one_actual_return() {
    let (field, theta, audio, text) = fixture();
    let reference =
        Reference::new(16, u64::MAX).with_reception(Reception::Carry(Absorption::Nothing));
    let entrance = DrivenEntrance::found(
        &field,
        text,
        BoundaryIncidence::declared(vec![1, 2, 3, 4]).unwrap(),
    )
    .unwrap();
    let current = Current::at_rest(&field);
    let phases = ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
    let per_slot = phases.junction_steps() - 1;
    let mut resident = reference.mount_with(&field, &current, theta).unwrap();
    let ops = Operands::at_cut(&field, resident.constitution(), resident.current()).unwrap();
    let resonator = ops.resonators()[audio].as_ref().unwrap();
    let wave = MatchedWave::new(
        resonator.admittance().clone(),
        resonator.hop().clone(),
        vec![rat(1, 8); per_slot],
    )
    .unwrap();
    let bind = RecordingDeclaration {
        ring: audio,
        coordinate: 0,
        lattice: Some(Lattice::new(32)),
    };
    let pending = refine(
        &reference,
        &mut resident,
        None,
        &phases,
        &wave,
        0,
        Some(bind),
    );
    let input = cell(&field, &entrance, 0);
    let snapshot = |r: &Resident| {
        (
            r.constitution().clone(),
            r.current().clone(),
            r.carried().cloned(),
            r.recording().cloned(),
            r.state_bits(),
        )
    };
    let before = snapshot(&resident);
    assert!(matches!(
        reference.correct_release_return(&mut resident, pending, &input, true),
        Err(HnnError::Unadmitted { .. })
    ));
    assert_eq!(snapshot(&resident), before);
    let committed = reference
        .commit_release(&mut resident, pending, &entrance, None)
        .unwrap();
    if let CommittedArrival::Entered { ingested, .. } = &committed.arrival {
        close(&reference, &mut resident, ingested.forward.carry_out);
    }
    let before = snapshot(&resident);
    let too_wide = entrance.admit(&field, &[vec![0, 1]]).unwrap().remove(0);
    assert!(
        reference
            .correct_release_return(&mut resident, pending, &too_wide, true)
            .is_err()
    );
    assert_eq!(snapshot(&resident), before);
    let returned = reference
        .correct_release_return(&mut resident, pending, &input, false)
        .unwrap();
    assert_eq!(returned.arrival.forward.cells, 1);
    assert!(returned.compared.is_none());
    assert!(matches!(returned.publication, Ok(None)));
    let after = snapshot(&resident);
    assert!(matches!(
        reference.correct_release_return(&mut resident, pending, &input, false),
        Err(HnnError::UnknownHandle { .. })
    ));
    assert_eq!(
        snapshot(&resident),
        after,
        "an acknowledged consequence enters exactly once"
    );
}

#[test]
fn a_refused_material_correction_keeps_the_actual_character_and_the_next_native_read() {
    let (field, theta, audio, text) = fixture_budget(0);
    let reference =
        Reference::new(16, u64::MAX).with_reception(Reception::Carry(Absorption::Nothing));
    let entrance = DrivenEntrance::found(
        &field,
        text,
        BoundaryIncidence::declared(vec![1, 2, 3, 4]).unwrap(),
    )
    .unwrap();
    let current = Current::at_rest(&field);
    let phases = ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
    let per_slot = phases.junction_steps() - 1;
    let mut resident = reference.mount_with(&field, &current, theta).unwrap();
    let ops = Operands::at_cut(&field, resident.constitution(), resident.current()).unwrap();
    let resonator = ops.resonators()[audio].as_ref().unwrap();
    let wave = MatchedWave::new(
        resonator.admittance().clone(),
        resonator.hop().clone(),
        vec![rat(1, 8); 2 * per_slot],
    )
    .unwrap();
    let bind = RecordingDeclaration {
        ring: audio,
        coordinate: 0,
        lattice: Some(Lattice::new(32)),
    };
    let pending = refine(
        &reference,
        &mut resident,
        None,
        &phases,
        &wave,
        0,
        Some(bind),
    );
    let committed = reference
        .commit_release(&mut resident, pending, &entrance, None)
        .unwrap();
    if let CommittedArrival::Entered { ingested, .. } = &committed.arrival {
        close(&reference, &mut resident, ingested.forward.carry_out);
    }
    let before = resident.constitution().clone();
    let returned = reference
        .correct_release_return(&mut resident, pending, &cell(&field, &entrance, 0), true)
        .unwrap();
    assert_eq!(returned.arrival.forward.cells, 1);
    assert!(returned.compared.is_some());
    assert!(
        matches!(
            returned.publication,
            Err(HnnError::ConstitutionBudget { .. })
        ),
        "this control explicitly denies material publication, not the actual arrival"
    );
    assert_eq!(resident.constitution(), &before);
    assert!(resident.moments().any(|moment| moment == returned.moment));
    let at = resident.carried().unwrap().ticks;
    let next = refine(
        &reference,
        &mut resident,
        Some(&returned.moment),
        &phases,
        &wave,
        per_slot,
        None,
    );
    assert!(resident.carried().unwrap().ticks > at);
    assert!(reference.release_faces(&resident, &next).is_ok());
    reference
        .discard(&mut resident, Handle::Pending(next))
        .unwrap();
}
