//! One actual peer comparison on the admitted identity contact. Mechanical correctness, not a
//! useful-output or joint finite-descent claim. Refs #73 #62.
use holonics::compression::landmark::context::{BaseMeasure, StopPrior};
use holonics::geometry::{RatVec3, screw::ScrewGenerator};
use holonics::hnn::encoding::{BoundaryIncidence, DrivenEntrance};
use holonics::hnn::field::{ContactDeclaration, CribDeclaration, ReceiverDeclaration};
use holonics::hnn::port::{ExecutionPort, Handle, MomentId, PendingId};
use holonics::hnn::receiving::ReceivingPhases;
use holonics::hnn::reference::{
    PairedContact, PairedDisposition, Participant, Reception, Reference, Resident,
};
use holonics::hnn::{Constitution, Current, Field, FieldDeclaration, HnnError, RingDeclaration};
use holonics::ratio::{integer, rat};
use num_traits::Zero;

fn field(aperture: usize) -> Field {
    let ring = |period, lock| RingDeclaration {
        period,
        lock,
        initial: 0,
        admittance: integer(2),
        screw: ScrewGenerator::new(RatVec3::from_i64(0, 0, 1), RatVec3::zero()),
        placements: (0..period)
            .map(|p| FieldDeclaration::quarter_turn(p, period))
            .collect(),
        reflector: (0..period)
            .map(|p| ((period - p) % period) as usize)
            .collect(),
    };
    Field::declare(
        FieldDeclaration {
            rings: vec![ring(4, vec![0, 2]), ring(3, vec![0]), ring(2, vec![])],
            contacts: vec![
                ContactDeclaration {
                    from: 0,
                    to: 1,
                    channel: vec![(0, 0), (1, 1)],
                    admittance: integer(2),
                    exponent: integer(2),
                },
                ContactDeclaration {
                    from: 1,
                    to: 2,
                    channel: vec![(0, 0), (1, 1)],
                    admittance: integer(2),
                    exponent: integer(0),
                },
            ],
            loops: vec![],
            sources: vec![0],
            offsets: vec![1],
            alphabet: 4,
            step: integer(1),
            exponent_grain: 1,
            receivers: vec![ReceiverDeclaration {
                ring: 2,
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
            population: 1 << 16,
            lattice: Default::default(),
        }
        .by_lattice_rule(),
    )
    .unwrap()
}

fn reading(
    reference: &Reference,
    field: &Field,
    budget: u64,
    labels: &[usize],
) -> (Resident, MomentId, PendingId, ReceivingPhases) {
    let theta = Constitution::initial(field, budget).unwrap();
    let mut owner = reference
        .mount_with(field, &Current::at_rest(field), theta)
        .unwrap();
    let entrance = DrivenEntrance::found(
        field,
        0,
        BoundaryIncidence::declared(vec![0, 1, 2, 3]).unwrap(),
    )
    .unwrap();
    let cells = entrance.admit(field, &[labels.to_vec()]).unwrap().remove(0);
    let (moment, _) = reference.ingest(&mut owner, None, &cells).unwrap();
    let phases = ReceivingPhases::declare(
        field,
        owner.constitution(),
        owner.current(),
        &field.receivers()[0],
    )
    .unwrap();
    let pending = reference.refine(&mut owner, &moment, &phases).unwrap().0;
    (owner, moment, pending, phases)
}

#[test]
fn both_own_pullbacks_publish_and_both_constitutions_change_later_matched_readings() {
    // This discriminating observation declares complete absorption on both arms, so their
    // later new source has the same rest opening as well as the same clock and cells.
    let reference = Reference::new(16, 1 << 40).with_reception(Reception::Rest);
    let field = field(2);
    let (mut a, ma, pa, _) = reading(&reference, &field, 1 << 40, &[0, 2, 0]);
    let (mut b, mb, pb, _) = reading(&reference, &field, 1 << 40, &[2, 0, 0]);
    // Distinct admitted prior observations form different constitutions through the existing
    // one-sided exterior route. The peer comparison below reads those real learners.
    let entrance = DrivenEntrance::found(
        &field,
        0,
        BoundaryIncidence::declared(vec![0, 1, 2, 3]).unwrap(),
    )
    .unwrap();
    for (owner, pending, targets) in [(&mut a, pa, vec![2, 3]), (&mut b, pb, vec![0, 1])] {
        let actual = entrance.admit(&field, &[targets]).unwrap().remove(0);
        let (staged, _) = reference.compare(owner, pending, &actual).unwrap();
        reference.deposit(owner, staged).unwrap();
    }
    let phases =
        ReceivingPhases::declare(&field, a.constitution(), a.current(), &field.receivers()[0])
            .unwrap();
    let pa = reference.refine(&mut a, &ma, &phases).unwrap().0;
    let pb = reference.refine(&mut b, &mb, &phases).unwrap().0;
    let before = [a.constitution().clone(), b.constitution().clone()];
    let a_faces = reference.release_faces(&a, &pa).unwrap();
    let b_faces = reference.release_faces(&b, &pb).unwrap();
    let contact = PairedContact::identity(&a, pa, &b, pb).unwrap();
    let result = reference.deposit_mutual(&mut a, &mut b, contact).unwrap();
    assert!(result.publication.as_ref().unwrap().is_some());
    assert_eq!(result.dispositions, [PairedDisposition::Published; 2]);
    for (side, own, peer) in [(0, &a_faces, &b_faces), (1, &b_faces, &a_faces)] {
        assert_eq!(result.comparisons[side].ratio.faces(), own);
        assert_eq!(
            result.comparisons[side].ratio.observed(),
            peer.faces.iter().cloned().map(Some).collect::<Vec<_>>()
        );
        assert_eq!(
            result.comparisons[side].covector,
            result.comparisons[side].ratio.covector().unwrap()
        );
    }
    for station in 0..phases.aperture() {
        for class in 0..field.alphabet() {
            let ab = result.comparisons[0]
                .ratio
                .log_ratio(station, class)
                .unwrap();
            let ba = result.comparisons[1]
                .ratio
                .log_ratio(station, class)
                .unwrap();
            assert_eq!(ab.numerator, ba.denominator);
            assert_eq!(ab.denominator, ba.numerator);
            assert_eq!(
                result.comparisons[0]
                    .ratio
                    .phase_gap(station, class)
                    .unwrap()
                    .turns(),
                -result.comparisons[1]
                    .ratio
                    .phase_gap(station, class)
                    .unwrap()
                    .turns()
            );
        }
    }
    let imaginary_a: Vec<_> = result.comparisons[0]
        .covector
        .logits()
        .iter()
        .flatten()
        .skip(1)
        .step_by(2)
        .collect();
    let imaginary_b: Vec<_> = result.comparisons[1]
        .covector
        .logits()
        .iter()
        .flatten()
        .skip(1)
        .step_by(2)
        .collect();
    assert!(imaginary_a.iter().any(|x| !x.is_zero()) || imaginary_b.iter().any(|x| !x.is_zero()));
    assert_ne!(
        result.comparisons[0].pullback, result.comparisons[1].pullback,
        "each pullback uses its own operands; it is not a cloned return"
    );
    assert_ne!(a.constitution(), &before[0]);
    assert_ne!(b.constitution(), &before[1]);
    for (owner, moment, pending) in [(&mut a, ma, pa), (&mut b, mb, pb)] {
        assert!(matches!(
            reference.discard(owner, Handle::Pending(pending)),
            Err(HnnError::UnknownHandle { .. })
        ));
        let later = reference.refine(owner, &moment, &phases).unwrap().0;
        let actual = reference.release_faces(owner, &later).unwrap();
        let control_theta = if moment == ma {
            before[0].clone()
        } else {
            before[1].clone()
        };
        let mut control = reference
            .mount_with(&field, owner.current(), control_theta)
            .unwrap();
        let entrance = DrivenEntrance::found(
            &field,
            0,
            BoundaryIncidence::declared(vec![0, 1, 2, 3]).unwrap(),
        )
        .unwrap();
        // Exact matched new input at both constitutions, independent of their earlier moments.
        let new = entrance.admit(&field, &[vec![2]]).unwrap().remove(0);
        reference.discard(owner, Handle::Pending(later)).unwrap();
        let actual_m = reference.ingest(owner, None, &new).unwrap().0;
        let control_m = reference.ingest(&mut control, None, &new).unwrap().0;
        let new_phases = ReceivingPhases::declare(
            &field,
            owner.constitution(),
            owner.current(),
            &field.receivers()[0],
        )
        .unwrap();
        let ap = reference.refine(owner, &actual_m, &new_phases).unwrap().0;
        let cp = reference
            .refine(&mut control, &control_m, &new_phases)
            .unwrap()
            .0;
        let actual_new = reference.release_faces(owner, &ap).unwrap();
        let control_new = reference.release_faces(&control, &cp).unwrap();
        assert_ne!(
            actual_new, control_new,
            "the updated constitution is consumed by a new matched input"
        );
        assert!(!actual.faces.is_empty());
    }
}

#[test]
fn foreign_producer_clock_shape_and_changed_cut_refuse_before_consuming() {
    let reference = Reference::new(16, 1 << 40);
    let f = field(2);
    let (mut a, ma, pa, _) = reading(&reference, &f, 1 << 40, &[0, 2, 0]);
    let (mut b, _, pb, _) = reading(&reference, &f, 1 << 40, &[2, 0, 0]);
    assert!(matches!(
        PairedContact::identity(&a, pb, &b, pa),
        Err(HnnError::ForeignHandle { .. })
    ));
    let g = field(1);
    let (c, _, pc, _) = reading(&reference, &g, 1 << 40, &[2, 0, 0]);
    assert!(PairedContact::identity(&a, pa, &c, pc).is_err());
    let (d, _, pd, _) = reading(&reference, &f, 1 << 40, &[1, 3]);
    assert!(PairedContact::identity(&a, pa, &d, pd).is_err());
    let contact = PairedContact::identity(&a, pa, &b, pb).unwrap();
    let entrance = DrivenEntrance::found(
        &f,
        0,
        BoundaryIncidence::declared(vec![0, 1, 2, 3]).unwrap(),
    )
    .unwrap();
    let cells = entrance.admit(&f, &[vec![2]]).unwrap().remove(0);
    reference.ingest(&mut a, Some(&ma), &cells).unwrap();
    let before = [a.constitution().clone(), b.constitution().clone()];
    assert!(reference.deposit_mutual(&mut a, &mut b, contact).is_err());
    assert_eq!(a.constitution(), &before[0]);
    assert_eq!(b.constitution(), &before[1]);
    reference.discard(&mut a, Handle::Pending(pa)).unwrap();
    reference.discard(&mut b, Handle::Pending(pb)).unwrap();
}

#[test]
fn one_sided_budget_refusal_keeps_both_materials_and_consumes_both_comparisons_once() {
    let reference = Reference::new(16, 1 << 40);
    let f = field(2);
    let (mut a, ma, pa, phases) = reading(&reference, &f, 1 << 40, &[0, 2, 0]);
    let (mut b, _, pb, _) = reading(&reference, &f, 1, &[2, 0, 0]);
    let entrance = DrivenEntrance::found(
        &f,
        0,
        BoundaryIncidence::declared(vec![0, 1, 2, 3]).unwrap(),
    )
    .unwrap();
    let target = entrance.admit(&f, &[vec![2, 3]]).unwrap().remove(0);
    let staged = reference.compare(&mut a, pa, &target).unwrap().0;
    reference.deposit(&mut a, staged).unwrap();
    let pa = reference.refine(&mut a, &ma, &phases).unwrap().0;
    let before = [a.constitution().clone(), b.constitution().clone()];
    let contact = PairedContact::identity(&a, pa, &b, pb).unwrap();
    let result = reference.deposit_mutual(&mut a, &mut b, contact).unwrap();
    let refusal = result.publication.as_ref().unwrap_err();
    assert_eq!(refusal.participant, Participant::Right);
    assert!(matches!(
        refusal.reason,
        HnnError::ConstitutionBudget { .. }
    ));
    assert_eq!(result.dispositions, [PairedDisposition::Refused; 2]);
    assert_eq!(a.constitution(), &before[0]);
    assert_eq!(b.constitution(), &before[1]);
    assert_eq!(result.comparisons[0].deposit.cut(), Some(a.occurrence()));
    assert_eq!(result.comparisons[1].deposit.cut(), Some(b.occurrence()));
    for (owner, pending) in [(&mut a, pa), (&mut b, pb)] {
        assert!(matches!(
            reference.discard(owner, Handle::Pending(pending)),
            Err(HnnError::UnknownHandle { .. })
        ));
        assert!(
            owner.continuing_state(0).is_err(),
            "the paired arrived operand cannot silently vanish in serialization"
        );
    }
}

#[test]
fn a_changed_material_cut_refuses_the_contact_without_reissuing_either_pending() {
    let reference = Reference::new(16, 1 << 40);
    let f = field(2);
    let (mut a, ma, pa, phases) = reading(&reference, &f, 1 << 40, &[0, 2, 0]);
    let (mut b, _, pb, _) = reading(&reference, &f, 1 << 40, &[2, 0, 0]);
    let contact = PairedContact::identity(&a, pa, &b, pb).unwrap();
    let later = reference.refine(&mut a, &ma, &phases).unwrap().0;
    let entrance = DrivenEntrance::found(
        &f,
        0,
        BoundaryIncidence::declared(vec![0, 1, 2, 3]).unwrap(),
    )
    .unwrap();
    let target = entrance.admit(&f, &[vec![2, 3]]).unwrap().remove(0);
    let staged = reference.compare(&mut a, later, &target).unwrap().0;
    reference.deposit(&mut a, staged).unwrap();
    let before = [a.constitution().clone(), b.constitution().clone()];
    assert!(reference.deposit_mutual(&mut a, &mut b, contact).is_err());
    assert_eq!(a.constitution(), &before[0]);
    assert_eq!(b.constitution(), &before[1]);
    reference.discard(&mut a, Handle::Pending(pa)).unwrap();
    reference.discard(&mut b, Handle::Pending(pb)).unwrap();
}

#[test]
fn a_zero_actual_pair_receives_once_without_changing_grams_carries_or_material_clocks() {
    let reference = Reference::new(16, 1 << 40);
    let f = field(2);
    let (mut a, _, pa, _) = reading(&reference, &f, 1 << 40, &[0, 2, 0]);
    let (mut b, _, pb, _) = reading(&reference, &f, 1 << 40, &[0, 2, 0]);
    let before = [a.constitution().clone(), b.constitution().clone()];
    let contact = PairedContact::identity(&a, pa, &b, pb).unwrap();
    let received = reference.deposit_mutual(&mut a, &mut b, contact).unwrap();
    assert!(received.publication.unwrap().is_none());
    assert_eq!(received.dispositions, [PairedDisposition::Unchanged; 2]);
    assert_eq!(a.constitution(), &before[0]);
    assert_eq!(b.constitution(), &before[1]);
    for (owner, pending) in [(&mut a, pa), (&mut b, pb)] {
        assert!(matches!(
            reference.discard(owner, Handle::Pending(pending)),
            Err(HnnError::UnknownHandle { .. })
        ));
    }
}
