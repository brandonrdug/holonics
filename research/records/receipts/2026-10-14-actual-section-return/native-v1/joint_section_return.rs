//! Actual section ingress, including a carry-out within its aperture. This tests passive native
//! deciding slots, not a joint generation certificate or useful semantic output.

use holonics::compression::landmark::context::{BaseMeasure, StopPrior};
use holonics::geometry::{RatVec3, screw::ScrewGenerator};
use holonics::hnn::encoding::{BoundaryIncidence, DrivenEntrance};
use holonics::hnn::field::{ContactDeclaration, CribDeclaration, ReceiverDeclaration};
use holonics::hnn::port::{ExecutionPort, Handle, MomentId, PendingId};
use holonics::hnn::receiving::ReceivingPhases;
use holonics::hnn::reference::{Reference, Resident};
use holonics::hnn::{Constitution, Current, Encoded, Field, FieldDeclaration, HnnError, RingDeclaration};
use holonics::ratio::{integer, rat};

fn fixture() -> (Field, Constitution, DrivenEntrance, ReceivingPhases) {
    let ring = |lock| RingDeclaration {
        period: 2,
        screw: ScrewGenerator::new(RatVec3::from_i64(0,0,1), RatVec3::zero()),
        placements: (0..2).map(|node| FieldDeclaration::quarter_turn(node,2)).collect(),
        lock, reflector: vec![0,1], admittance: integer(2), initial: 0,
    };
    let field = Field::declare(FieldDeclaration {
        rings: vec![ring(vec![0,1]),ring(vec![])],
        contacts: vec![ContactDeclaration {
            from: 0, to: 1, channel: vec![(0,0),(1,1)], admittance: integer(2), exponent: integer(0),
        }],
        loops: vec![], sources: vec![0], offsets: vec![], alphabet: 2,
        step: integer(1), exponent_grain: 1,
        receivers: vec![ReceiverDeclaration {
            ring: 1, aperture: 4, tolerance: rat(1,16), depth: 2,
            prior: StopPrior::half(), mass: 1, base: BaseMeasure::Even, receiving_prior: 0,
        }],
        crib: CribDeclaration { window: 16, offset: 1 },
        population: 1<<16, lattice: Default::default(),
    }.by_lattice_rule()).unwrap();
    let theta = Constitution::initial(&field,1<<40).unwrap();
    let entrance = DrivenEntrance::found(&field,0,BoundaryIncidence::declared(vec![0,1]).unwrap()).unwrap();
    let phases = ReceivingPhases::declare(&field,&theta,&Current::at_rest(&field),&field.receivers()[0]).unwrap();
    (field,theta,entrance,phases)
}

fn packet(field: &Field, entrance: &DrivenEntrance, labels: &[usize]) -> Encoded {
    entrance.admit(field,&[labels.to_vec()]).unwrap().remove(0)
}

fn opened(reference: &Reference, field: &Field, theta: &Constitution, entrance: &DrivenEntrance,
    phases: &ReceivingPhases) -> (Resident, MomentId, PendingId) {
    let mut resident = reference.mount_with(field,&Current::at_rest(field),theta.clone()).unwrap();
    let (moment, input) = reference.ingest(&mut resident,None,&packet(field,entrance,&[0])).unwrap();
    assert!(!input.forward.carry_out);
    let pending = reference.refine(&mut resident,&moment,phases).unwrap().0;
    (resident,moment,pending)
}

#[test]
fn an_actual_section_acknowledges_its_prefix_and_cannot_compare_or_replay_it() {
    let (field,theta,entrance,phases) = fixture();
    let reference = Reference::new(8,u64::MAX);
    let (mut resident,moment,pending) = opened(&reference,&field,&theta,&entrance,&phases);
    let actual = packet(&field,&entrance,&[0,1,1,0]);
    let first = reference.return_section(&mut resident,pending,&actual).unwrap();
    assert_eq!(first.entered,0..3);
    assert!(!first.complete());
    assert!(first.arrival.as_ref().unwrap().forward.carry_out);
    assert_eq!(resident.moment(&moment).unwrap().cells(),4);
    assert!(matches!(reference.compare(&mut resident,pending,&actual),Err(HnnError::Unadmitted {reason})
        if reason.contains("completely")));
    assert!(matches!(reference.return_section(&mut resident,pending,&actual),Err(HnnError::AeonAwaitingClose)));
    let family=resident.admitted().to_vec();
    reference.close_aeon(&mut resident,&family).unwrap();
    let wrong=packet(&field,&entrance,&[0,1,0,0]);
    let before=resident.state_bits();
    assert!(matches!(reference.return_section(&mut resident,pending,&wrong),Err(HnnError::Unadmitted {reason})
        if reason.contains("resumes")));
    assert_eq!(before,resident.state_bits());
    let last=reference.return_section(&mut resident,pending,&actual).unwrap();
    assert_eq!(last.entered,3..4);
    assert!(last.complete());
    assert_eq!(resident.moment(&moment).unwrap().cells(),5,"only the unentered suffix entered");
    assert!(matches!(reference.return_section(&mut resident,pending,&actual),Err(HnnError::Unadmitted {reason})
        if reason.contains("once")));
    let (staged,comparison)=reference.compare(&mut resident,pending,&actual).unwrap();
    assert_eq!(comparison.forward.faces().faces.len(),4);
    reference.deposit(&mut resident,staged).unwrap();
    println!("actual returned classes {:?}; acknowledged ranges {:?}, {:?}; comparison coordinates {}",
        actual.classes_read().collect::<Vec<_>>(),first.entered,last.entered,comparison.forward.faces().faces.len());
}

#[test]
fn the_same_complete_arrival_with_and_without_publication_changes_a_later_native_section() {
    let (field,theta,entrance,phases)=fixture();
    let reference=Reference::new(8,u64::MAX);
    let actual=packet(&field,&entrance,&[0,1,1,0]);
    let mut later=Vec::new();
    for publish in [true,false] {
        let (mut resident,moment,pending)=opened(&reference,&field,&theta,&entrance,&phases);
        let first=reference.return_section(&mut resident,pending,&actual).unwrap();
        let family=resident.admitted().to_vec();
        reference.close_aeon(&mut resident,&family).unwrap();
        let last=reference.return_section(&mut resident,pending,&actual).unwrap();
        assert_eq!((first.extent,last.extent),(3,4));
        if publish {
            let (staged,_)=reference.compare(&mut resident,pending,&actual).unwrap();
            reference.deposit(&mut resident,staged).unwrap();
        } else {
            reference.discard(&mut resident,Handle::Pending(pending)).unwrap();
        }
        let next=reference.refine(&mut resident,&moment,&phases).unwrap().0;
        let faces=reference.release_faces(&resident,&next).unwrap();
        println!("later passive native section publication {publish}: {:?}",faces.logits);
        later.push(faces);
    }
    assert_ne!(later[0],later[1],"matched ingress and clock; only admitted publication differs");
}
