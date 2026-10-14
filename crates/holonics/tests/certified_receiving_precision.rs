//! Actual issued comparisons, actual endpoint certificates and common publication.
//! Target and finite mesh families are declared before the action. No authored eta/g.

use holonics::compression::landmark::context::{BaseMeasure,StopPrior};
use holonics::geometry::{RatVec3,screw::ScrewGenerator};
use holonics::hnn::constitution::coarsening::{ReceivingPrecisionCell,ReceivingPrecisionFamily,
    ReceivingPrecisionScanBudget,ReceivingPrecisionActionFamily,ReceivingPrecisionActionRefusal};
use holonics::hnn::constitution::{Lattice,Locus,ContinuingState,gamma_length};
use holonics::hnn::encoding::{BoundaryIncidence,DrivenEntrance};
use holonics::hnn::field::{ContactDeclaration,CribDeclaration,ReceiverDeclaration};
use holonics::hnn::port::{ExecutionPort,Handle};
use holonics::hnn::receiving::ReceivingPhases;
use holonics::hnn::reference::{Reception,Reference};
use holonics::hnn::{Constitution,Current,Field,FieldDeclaration,HnnError,RingDeclaration};
use holonics::ratio::{integer,rat,Rat};
use num_traits::{Signed,Zero};

fn field()->Field {
    let ring=|period,lock|RingDeclaration {period,lock,initial:0,admittance:integer(2),
        screw:ScrewGenerator::new(RatVec3::from_i64(0,0,1),RatVec3::zero()),
        placements:(0..period).map(|p|FieldDeclaration::quarter_turn(p,period)).collect(),
        reflector:(0..period).map(|p|((period-p)%period) as usize).collect()};
    Field::declare(FieldDeclaration {rings:vec![ring(4,vec![0,2]),ring(3,vec![0]),ring(2,vec![])],
        contacts:vec![ContactDeclaration {from:0,to:1,channel:vec![(0,0),(1,1)],admittance:integer(2),exponent:integer(2)},
            ContactDeclaration {from:1,to:2,channel:vec![(0,0),(1,1)],admittance:integer(2),exponent:integer(0)}],
        loops:vec![],sources:vec![0],offsets:vec![1],alphabet:4,step:integer(1),exponent_grain:1,
        receivers:vec![ReceiverDeclaration {ring:2,aperture:2,tolerance:rat(1,16),depth:2,
            prior:StopPrior::half(),mass:1,base:BaseMeasure::Even,receiving_prior:0}],
        crib:CribDeclaration {window:16,offset:1},population:1<<16,lattice:Default::default(),
    }.by_lattice_rule()).unwrap()
}
fn family(field:&Field,theta:&Constitution,cells:Vec<ReceivingPrecisionCell>)->ReceivingPrecisionActionFamily {
    let m=2*field.alphabet();let n=field.ring(2).width();let previews=32;
    let depth=theta.chart_rule(Locus::ReceivingMap(2)).unwrap().target_exponent() as usize;
    // Fixed workload upper-bound partition: all offered cells, moved/held previews,
    // complete dense chart preparations/recertifications and two reached stations.
    let products=previews*(8*m*n*(n+12*2+4)+8*n*n*n*(depth+n+2).pow(2));
    ReceivingPrecisionActionFamily::declare(ReceivingPrecisionFamily::declare(2,16,cells.clone(),
        vec![integer(64);n],integer(1<<20),integer(1<<20),ReceivingPrecisionScanBudget {
            cells:cells.len(),row_products:products,bits:1<<26,
        }).unwrap(),previews).unwrap()
}

#[test]
fn an_issued_non_native_endpoint_is_certified_published_and_read_later() {
    let field=field();let reference=Reference::new(16,1<<40).with_reception(Reception::Rest);
    let opening=Constitution::initial(&field,1<<40).unwrap();
    let mut resident=reference.mount_with(&field,&Current::at_rest(&field),opening.clone()).unwrap();
    let entrance=DrivenEntrance::found(&field,0,BoundaryIncidence::declared(vec![0,1,2,3]).unwrap()).unwrap();
    let source=entrance.admit(&field,&[vec![0,2,0]]).unwrap().remove(0);
    let target=entrance.admit(&field,&[vec![3,1]]).unwrap().remove(0);
    let (moment,_)=reference.ingest(&mut resident,None,&source).unwrap();
    // Workload-derived prospective member: the current native carry's fine grid,
    // known before the reached return, not chosen to force a positive margin.
    let locus=Locus::ReceivingMap(2);let original=resident.constitution().clone();
    let fine=original.lattice(locus).unwrap().finer(gamma_length(original.clock(locus)+1)).unwrap();
    let declared=family(&field,&original,vec![ReceivingPrecisionCell::Native,
        ReceivingPrecisionCell::Fixed(Lattice::new(0)),ReceivingPrecisionCell::Fixed(fine)]);
    let later_declared=family(&field,&original,vec![ReceivingPrecisionCell::Native,
        ReceivingPrecisionCell::Fixed(Lattice::new(0))]);
    let phases=ReceivingPhases::declare(&field,&original,resident.current(),&field.receivers()[0]).unwrap();
    let pending=reference.refine(&mut resident,&moment,&phases).unwrap().0;
    let (staged,actual)=reference.compare(&mut resident,pending,&target).unwrap();
    // Independent existing native receiving-only owner on the SAME real issued
    // operands. This reads its old carry/release before installing any codec.
    let native_family=ReceivingPrecisionFamily::declare(2,16,vec![ReceivingPrecisionCell::Native],
        vec![integer(64);field.ring(2).width()],integer(1<<20),integer(1<<20),
        ReceivingPrecisionScanBudget {cells:1,row_products:1<<20,bits:1<<26}).unwrap();
    let native_oracle=original.receiving_precision_scan(&actual,&native_family).unwrap();
    let returned=reference.deposit_receiving_precision(&mut resident,staged,&actual,&declared).unwrap();
    for (i,c) in returned.action.candidates.iter().enumerate() {
        eprintln!("certified_precision index={i} cell={:?} prior={} eta={} retained_bits={} price={:?} phase={:?} refusal={:?} pairings={:?}",
            c.cell,c.prior_moving,c.eta,c.retained_bits,c.complete_price,c.phase,c.refusal,
            c.pairings.iter().map(|p|(&p.native,&p.precision_change,&p.neighbor)).collect::<Vec<_>>());
    }
    eprintln!("certified_precision_selected={:?} hold={:?} complete_work={:?}",returned.action.selected,returned.action.hold,returned.action.work_series);
    let publication=returned.publication.expect("this fixed family supplies an actual certified priced endpoint");
    let selected=&returned.action.candidates[returned.action.selected.unwrap()];
    assert_eq!(selected.cell,ReceivingPrecisionCell::Fixed(fine));
    assert!(selected.precision_delta.entries().iter().any(|x|!x.is_zero()));
    assert!(selected.certificate.as_ref().unwrap().alignment.is_positive());
    assert!(selected.joint.as_ref().unwrap().holds());
    assert_eq!(resident.constitution().receiving_precision_mesh(2),Some((fine,16)));
    let law=resident.constitution().receiving_law(2).unwrap();let old=original.receiving_law(2).unwrap();
    assert_ne!(law.map(),old.map());assert_eq!(law.map().entries().len(),old.map().entries().len());
    assert_eq!(publication.deposit.joint_receiver_deltas[0].1,selected.delta);
    assert_eq!(publication.deposit.commit,original.commit()+1);
    assert_eq!(selected.eta,native_oracle.native.linear_step(locus));
    assert_eq!(publication.deposit.released,native_oracle.native.released);
    let native_total=native_oracle.candidates[0].image.decode_total().unwrap();
    let actual_carry=law.map_remainder();
    for i in 0..law.map().rows() {for j in 0..law.map().columns() {
        assert_eq!(law.map().get(i,j).unwrap()+actual_carry.get(i,j).unwrap(),*native_total.get(i,j).unwrap(),
            "the actual retained Map and carry decode to the SAME full native successor");
    }}
    assert!(resident.constitution().on_lattice());
    let gram=law.gram();
    for i in 0..selected.precision_delta.rows() {for j in 0..selected.precision_delta.columns() {
        let expected=(0..gram.rows()).map(|k|selected.precision_delta.get(i,k).unwrap()*gram.get(k,j).unwrap()).sum::<Rat>();
        assert_eq!(selected.normal_precision_product.get(i,j).unwrap(),&expected);
    }}
    assert!(publication.deposit.released.iter().any(|(_,carrier,_,_)|*carrier==holonics::hnn::constitution::Carrier::Map),
        "first installation preserves the completed OLD native fine release");
    // Whole real material/codec/carry round trip, with no predecessor replay.
    let text=resident.continuing_state(0).unwrap().to_text();
    let state=ContinuingState::from_text(&text).unwrap();
    let restored=opening.continued(&state).unwrap();assert_eq!(&restored,resident.constitution());
    // Restore the SAME actual source passage. Re-ingesting these source cells
    // would be a new clock/phase/material encounter, not a cold parity arm.
    let mut cold=reference.mount_continued(&field,&Current::at_rest(&field),
        Constitution::initial(&field,1<<40).unwrap(),&state).unwrap();
    assert_eq!(cold.current(),resident.current());
    let cold_moment=cold.moments().next().expect("the actual restored source slot");
    assert_eq!(cold.moment(&cold_moment).unwrap(),resident.moment(&moment).unwrap());
    assert!(matches!(reference.refine(&mut cold,&moment,&phases),Err(HnnError::ForeignHandle {..})));
    let phases=ReceivingPhases::declare(&field,resident.constitution(),resident.current(),&field.receivers()[0]).unwrap();
    let cold_phases=ReceivingPhases::declare(&field,cold.constitution(),cold.current(),&field.receivers()[0]).unwrap();
    let pending=reference.refine(&mut resident,&moment,&phases).unwrap().0;
    let cold_pending=reference.refine(&mut cold,&cold_moment,&cold_phases).unwrap().0;
    let (later_staged,later)=reference.compare(&mut resident,pending,&target).unwrap();
    let (_,cold_later)=reference.compare(&mut cold,cold_pending,&target).unwrap();
    assert_eq!(later.forward,cold_later.forward,"later actual raw Faces include exact codec-bearing material");
    assert_ne!(later.forward.faces().logits,actual.forward.faces().logits);
    assert_eq!(later.forward.faces().logits.len(),selected.pairings.len());
    for (station,pair) in selected.pairings.iter().enumerate() {
        for row in 0..pair.neighbor_logits.len() {
            assert_eq!(&actual.forward.faces().logits[station][row]+&pair.neighbor_logits[row],later.forward.faces().logits[station][row]);
            assert!((&pair.neighbor_logits[row]-&pair.native_logits[row]).abs()<=selected.finite_box_precision_logits[row]);
        }
    }
    // The installed codec's NEXT prox/phase/prior action is recertified from
    // this contemporary producer; ordinary old-certificate publication refuses.
    let before_later=format!("{:?}",resident);
    assert!(matches!(reference.deposit(&mut resident,later_staged),Err(HnnError::Unadmitted {
        reason:"an installed receiving Map codec is updated only by its actual endpoint certificate owner",
    })));
    assert_eq!(before_later,format!("{:?}",resident));
    let next=reference.deposit_receiving_precision(&mut resident,later_staged,&later,&later_declared).unwrap();
    assert!(next.publication.is_some());
    assert_eq!(resident.constitution().receiving_precision_mesh(2),Some((fine,16)));
    assert!(next.publication.as_ref().unwrap().deposit.released.iter().all(|(_,carrier,_,_)|
        *carrier!=holonics::hnn::constitution::Carrier::Map),"the new exact contemporary Map carry releases no fine residual");
    eprintln!("certified_precision_publication non_native=true actual_delta=true old_release_retained=true restored_material=true later_actual_logits=true");
}

#[test]
fn a_coarse_actual_ray_refuses_while_native_and_real_handles_remain_usable() {
    let field=field();let reference=Reference::new(16,1<<40).with_reception(Reception::Rest);
    let theta=Constitution::initial(&field,1<<40).unwrap();
    let mut resident=reference.mount_with(&field,&Current::at_rest(&field),theta).unwrap();
    let mut foreign=reference.mount(&field,&Current::at_rest(&field)).unwrap();
    let entrance=DrivenEntrance::found(&field,0,BoundaryIncidence::declared(vec![0,1,2,3]).unwrap()).unwrap();
    let source=entrance.admit(&field,&[vec![0,2,0]]).unwrap().remove(0);
    let target=entrance.admit(&field,&[vec![3,1]]).unwrap().remove(0);
    let declared=family(&field,resident.constitution(),vec![ReceivingPrecisionCell::Native,ReceivingPrecisionCell::Fixed(Lattice::new(0))]);
    let (moment,_)=reference.ingest(&mut resident,None,&source).unwrap();
    let phases=ReceivingPhases::declare(&field,resident.constitution(),resident.current(),&field.receivers()[0]).unwrap();
    let pending=reference.refine(&mut resident,&moment,&phases).unwrap().0;
    let (staged,actual)=reference.compare(&mut resident,pending,&target).unwrap();
    let before=format!("{:?}",resident);let handles=reference.read(&resident).unwrap();
    let source_before=resident.moment(&moment).unwrap().clone();
    assert!(handles.2.iter().any(|(h,_)|*h==Handle::Staged(staged)));
    let mut malformed=actual.clone();malformed.phases.clear();
    assert!(reference.deposit_receiving_precision(&mut resident,staged,&malformed,&declared).is_err());
    assert_eq!(before,format!("{:?}",resident));assert_eq!(handles,reference.read(&resident).unwrap());
    let no_workspace=ReceivingPrecisionActionFamily::declare(ReceivingPrecisionFamily::declare(2,16,
        vec![ReceivingPrecisionCell::Native],vec![integer(64);field.ring(2).width()],integer(1<<20),integer(1<<20),
        ReceivingPrecisionScanBudget {cells:1,row_products:1<<20,bits:0}).unwrap(),2).unwrap();
    assert!(reference.deposit_receiving_precision(&mut resident,staged,&actual,&no_workspace).is_err());
    assert_eq!(before,format!("{:?}",resident));assert_eq!(handles,reference.read(&resident).unwrap());
    let other=format!("{:?}",foreign);
    assert!(reference.deposit_receiving_precision(&mut foreign,staged,&actual,&declared).is_err());
    assert_eq!(other,format!("{:?}",foreign));
    let returned=reference.deposit_receiving_precision(&mut resident,staged,&actual,&declared).unwrap();
    assert!(returned.action.candidates.iter().any(|c|c.cell==ReceivingPrecisionCell::Fixed(Lattice::new(0))
        && matches!(c.refusal,Some(ReceivingPrecisionActionRefusal::NullActualEndpoint|ReceivingPrecisionActionRefusal::NonpositiveActualAlignment))));
    let selected=&returned.action.candidates[returned.action.selected.unwrap()];
    assert_eq!(selected.cell,ReceivingPrecisionCell::Native);
    assert!(selected.precision_delta.entries().iter().all(Zero::is_zero));
    assert!(returned.publication.is_some());
    assert_eq!(resident.constitution().receiving_precision_mesh(2),None);
    assert_eq!(resident.moment(&moment).unwrap(),&source_before);
    eprintln!("certified_precision_coarse_refusal actual_ray_refused=true native_published=true malformed_and_foreign_zero_writes=true");
}
