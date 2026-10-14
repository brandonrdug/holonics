//! Own recorded peers at one actual native clock; bounded mechanical correctness. Refs #73 #62.
use holonics::compression::landmark::context::{BaseMeasure, StopPrior};
use holonics::geometry::{RatVec3, screw::ScrewGenerator};
use holonics::hnn::constitution::{Lattice, Locus};
use holonics::hnn::encoding::{BoundaryIncidence, DrivenEntrance};
use holonics::hnn::field::{
    ContactDeclaration, CribDeclaration, FieldMaterial, ReceiverDeclaration,
};
use holonics::hnn::port::{ExecutionPort, Handle, PendingId};
use holonics::hnn::propagation::Operands;
use holonics::hnn::receiving::ReceivingPhases;
use holonics::hnn::reference::{
    PairedContact, PairedDisposition, Participant, RecordedPairedContact, RecordingDeclaration,
    Reference, Resident,
};
use holonics::hnn::ring::ResonatorMaterial;
use holonics::hnn::wave::MatchedWave;
use holonics::hnn::{Constitution, Current, Field, FieldDeclaration, HnnError, RingDeclaration};
use holonics::ratio::linear::ExactRatMatrix;
use holonics::ratio::{integer, rat};
use num_traits::Zero;

fn fixture(budget: u64) -> (Field, Constitution, Current, RecordingDeclaration) {
    let ring = |period: u64, lock: Vec<u64>| RingDeclaration {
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
    // A fixed three-ring admission fixture, explicitly on the zero-exponent contact
    // specialization. This test does not witness phase-dependent gates or paired machinery.
    let field = Field::declare(
        FieldDeclaration {
            rings: vec![ring(2, vec![0]), ring(2, vec![0]), ring(3, vec![1, 2])],
            contacts: vec![1, 2]
                .into_iter()
                .map(|source| ContactDeclaration {
                    from: 0,
                    to: source,
                    channel: vec![(0, 0), (1, 1)],
                    admittance: integer(2),
                    exponent: integer(0),
                })
                .collect(),
            loops: Vec::new(),
            sources: vec![1, 2],
            offsets: Vec::new(),
            alphabet: 3,
            step: integer(1),
            exponent_grain: 1,
            receivers: vec![ReceiverDeclaration {
                ring: 0,
                aperture: 3,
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
    .unwrap();
    let width = field.ring(1).width();
    let identity = ExactRatMatrix::identity(width).unwrap();
    let material = ResonatorMaterial::new(
        identity.clone(),
        identity.scaled(&integer(2)),
        ExactRatMatrix::zero(width, width).unwrap(),
        None,
    )
    .unwrap();
    let theta = Constitution::initial(&field, budget)
        .unwrap()
        .with_ring_resonator(&field, 1, material)
        .unwrap();
    let current = Current::at_rest(&field);
    let recording = RecordingDeclaration {
        ring: 1,
        coordinate: 0,
        lattice: Some(Lattice::new(32)),
    };
    (field, theta, current, recording)
}

fn wave(field: &Field, owner: &Resident, phases: &ReceivingPhases, side: usize) -> MatchedWave {
    let operands = Operands::at_cut(field, owner.constitution(), owner.current()).unwrap();
    let port = operands.resonators()[1].as_ref().unwrap();
    let samples = (0..phases.junction_steps() - 1)
        .map(|k| {
            if side == 0 {
                rat((k as i64 % 5) - 2, 8)
            } else {
                rat(3 - (k as i64 % 7), 16)
            }
        })
        .collect();
    MatchedWave::new(port.admittance().clone(), port.hop().clone(), samples).unwrap()
}

fn arm(
    reference: &Reference,
    budget: u64,
    side: usize,
    teach: bool,
) -> (Resident, PendingId, ReceivingPhases, MatchedWave) {
    let (field, theta, current, binding) = fixture(budget);
    let mut owner = reference.mount_with(&field, &current, theta).unwrap();
    let phases = ReceivingPhases::declare(
        &field,
        owner.constitution(),
        &current,
        &field.receivers()[0],
    )
    .unwrap();
    let pressure = wave(&field, &owner, &phases, side);
    let pending = reference
        .refine_recorded(&mut owner, &phases, &pressure, 0, Some(binding))
        .unwrap()
        .0;
    if teach {
        let entrance =
            DrivenEntrance::found(&field, 2, BoundaryIncidence::declared(vec![1, 2]).unwrap())
                .unwrap();
        let classes = if side == 0 {
            vec![0, 1, 0]
        } else {
            vec![1, 0, 1]
        };
        let target = entrance.admit(&field, &[classes]).unwrap().remove(0);
        let staged = reference.compare(&mut owner, pending, &target).unwrap().0;
        reference.deposit(&mut owner, staged).unwrap();
    } else {
        reference
            .discard(&mut owner, Handle::Pending(pending))
            .unwrap();
    }
    let pending = reference
        .refine_recorded(&mut owner, &phases, &pressure, 0, None)
        .unwrap()
        .0;
    (owner, pending, phases, pressure)
}

#[test]
fn recorded_peer_reads_each_own_pressure_and_changes_both_later_matched_inputs() {
    let reference = Reference::new(4, u64::MAX);
    let (mut a, pa, phases, pressure_a) = arm(&reference, u64::MAX, 0, true);
    let (mut b, pb, _, pressure_b) = arm(&reference, u64::MAX, 1, true);
    assert_ne!(pressure_a, pressure_b);
    assert!(
        PairedContact::identity(&a, pa, &b, pb).is_err(),
        "ordinary identity still refuses recording"
    );
    let field = a.field().clone();
    let before = [a.constitution().clone(), b.constitution().clone()];
    let carry = [a.carried().cloned(), b.carried().cloned()];
    let own_faces = [
        reference.release_faces(&a, &pa).unwrap(),
        reference.release_faces(&b, &pb).unwrap(),
    ];
    let contact = RecordedPairedContact::identity(&a, pa, &b, pb).unwrap();
    let result = reference
        .deposit_mutual_recorded(&mut a, &mut b, contact)
        .unwrap();
    assert_eq!(result.dispositions, [PairedDisposition::Published; 2]);
    assert!(result.publication.unwrap().is_some());
    assert_ne!(
        result.comparisons[0].pullback,
        result.comparisons[1].pullback
    );
    for side in 0..2 {
        let comparison = &result.comparisons[side];
        assert_eq!(comparison.ratio.faces(), &own_faces[side]);
        assert_eq!(
            comparison.ratio.observed(),
            own_faces[1 - side]
                .faces
                .iter()
                .cloned()
                .map(Some)
                .collect::<Vec<_>>()
        );
        assert_eq!(comparison.covector, comparison.ratio.covector().unwrap());
        assert!(comparison.deposit.produced_on(&before[side]));
        for locus in [Locus::SourcePort(1), Locus::Element(1), Locus::Resonator(1)] {
            assert!(
                !comparison.deposit.loci().contains(&locus),
                "actual recorded return excludes {locus:?}"
            );
        }
        assert!(
            comparison
                .deposit
                .loci()
                .iter()
                .any(|locus| matches!(locus, Locus::Channel(_)))
        );
    }
    for (side, owner, pending) in [(0, &mut a, pa), (1, &mut b, pb)] {
        assert_eq!(owner.carried(), carry[side].as_ref());
        assert_ne!(owner.constitution(), &before[side]);
        assert_eq!(
            owner.constitution().ring_resonator(1),
            before[side].ring_resonator(1)
        );
        assert!(matches!(
            reference.discard(owner, Handle::Pending(pending)),
            Err(HnnError::UnknownHandle { .. })
        ));
        // This specifically reads each changed material at identical new pressure/source/current
        // and rest/bind opening. It is a material effect, not a whole-state retention claim.
        let current = Current::at_rest(&field);
        let mut actual = reference
            .mount_with(&field, &current, owner.constitution().clone())
            .unwrap();
        let mut control = reference
            .mount_with(&field, &current, before[side].clone())
            .unwrap();
        let entrance =
            DrivenEntrance::found(&field, 2, BoundaryIncidence::declared(vec![1, 2]).unwrap())
                .unwrap();
        let new = entrance.admit(&field, &[vec![1, 1, 0]]).unwrap().remove(0);
        let ma = reference.ingest(&mut actual, None, &new).unwrap().0;
        let mc = reference.ingest(&mut control, None, &new).unwrap().0;
        let later_pressure = wave(&field, &actual, &phases, 1 - side);
        let binding = RecordingDeclaration {
            ring: 1,
            coordinate: 0,
            lattice: Some(Lattice::new(32)),
        };
        let ap = reference
            .refine_recorded_with(&mut actual, &ma, &phases, &later_pressure, 0, Some(binding))
            .unwrap()
            .0;
        let cp = reference
            .refine_recorded_with(
                &mut control,
                &mc,
                &phases,
                &later_pressure,
                0,
                Some(binding),
            )
            .unwrap()
            .0;
        assert_eq!(actual.current(), control.current());
        assert_ne!(
            reference.release_faces(&actual, &ap).unwrap(),
            reference.release_faces(&control, &cp).unwrap(),
            "both updated constitutions affect a new matched input at one opening"
        );
    }
}

#[test]
fn recorded_foreign_source_and_later_physical_clock_refuse_before_receiving() {
    let reference = Reference::new(4, u64::MAX);
    let (mut a, pa, phases, wave) = arm(&reference, u64::MAX, 0, true);
    let (mut b, pb, _, _) = arm(&reference, u64::MAX, 1, true);
    assert!(matches!(
        RecordedPairedContact::identity(&a, pb, &b, pa),
        Err(HnnError::ForeignHandle { .. })
    ));
    let contact = RecordedPairedContact::identity(&a, pa, &b, pb).unwrap();
    let before = [a.constitution().clone(), b.constitution().clone()];
    let later = reference
        .refine_recorded(&mut a, &phases, &wave, 0, None)
        .unwrap()
        .0;
    assert_eq!(
        a.current(),
        b.current(),
        "source lift still agrees while actual physical clock has moved"
    );
    assert!(RecordedPairedContact::identity(&a, later, &b, pb).is_err());
    assert!(
        reference
            .deposit_mutual_recorded(&mut a, &mut b, contact)
            .is_err()
    );
    assert_eq!(a.constitution(), &before[0]);
    assert_eq!(b.constitution(), &before[1]);
    reference.discard(&mut a, Handle::Pending(pa)).unwrap();
    reference.discard(&mut b, Handle::Pending(pb)).unwrap();
}

#[test]
fn recorded_one_sided_budget_refusal_preserves_both_materials_and_carries() {
    let reference = Reference::new(4, u64::MAX);
    let (mut a, pa, _, _) = arm(&reference, u64::MAX, 0, true);
    let (mut b, pb, _, _) = arm(&reference, 1, 1, false);
    let before = [a.constitution().clone(), b.constitution().clone()];
    let carry = [a.carried().cloned(), b.carried().cloned()];
    let counts = [
        a.ledger().balance().depositions,
        b.ledger().balance().depositions,
    ];
    let contact = RecordedPairedContact::identity(&a, pa, &b, pb).unwrap();
    let result = reference
        .deposit_mutual_recorded(&mut a, &mut b, contact)
        .unwrap();
    let refusal = result.publication.unwrap_err();
    assert_eq!(refusal.participant, Participant::Right);
    assert!(matches!(
        refusal.reason,
        HnnError::ConstitutionBudget { .. }
    ));
    assert_eq!(result.dispositions, [PairedDisposition::Refused; 2]);
    for (side, owner, pending) in [(0, &mut a, pa), (1, &mut b, pb)] {
        assert_eq!(owner.constitution(), &before[side]);
        assert_eq!(owner.carried(), carry[side].as_ref());
        assert_eq!(owner.ledger().balance().depositions, counts[side]);
        assert!(matches!(
            reference.discard(owner, Handle::Pending(pending)),
            Err(HnnError::UnknownHandle { .. })
        ));
        assert!(
            result.comparisons[side]
                .covector
                .logits()
                .iter()
                .flatten()
                .any(|x| !x.is_zero())
        );
    }
}

#[test]
fn identical_recorded_peers_receive_once_without_material_or_statistic_change() {
    let reference = Reference::new(4, u64::MAX);
    let (mut a, pa, _, _) = arm(&reference, u64::MAX, 0, true);
    let (mut b, pb, _, _) = arm(&reference, u64::MAX, 0, true);
    let before = [a.constitution().clone(), b.constitution().clone()];
    let carries = [a.carried().cloned(), b.carried().cloned()];
    let counts = [
        a.ledger().balance().depositions,
        b.ledger().balance().depositions,
    ];
    let contact = RecordedPairedContact::identity(&a, pa, &b, pb).unwrap();
    let returned = reference
        .deposit_mutual_recorded(&mut a, &mut b, contact)
        .unwrap();
    assert_eq!(returned.dispositions, [PairedDisposition::Unchanged; 2]);
    assert!(returned.publication.unwrap().is_none());
    for (side, owner, pending) in [(0, &mut a, pa), (1, &mut b, pb)] {
        assert_eq!(owner.constitution(), &before[side]);
        assert_eq!(owner.carried(), carries[side].as_ref());
        assert_eq!(owner.ledger().balance().depositions, counts[side]);
        assert!(matches!(
            reference.discard(owner, Handle::Pending(pending)),
            Err(HnnError::UnknownHandle { .. })
        ));
    }
}
