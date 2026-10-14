//! Real reached receiving-return precision measurements, not adaptive-policy publication.
//! The task targets and cell family are fixed before passage; no gradient or eta is authored.

use holonics::compression::landmark::context::{BaseMeasure,StopPrior};
use holonics::geometry::{RatVec3,screw::ScrewGenerator};
use holonics::hnn::constitution::coarsening::{ReceivingPrecisionCell,ReceivingPrecisionDisposition,
    ReceivingPrecisionFamily,ReceivingPrecisionScanBudget,ReceivingPrecisionSelection};
use holonics::hnn::constitution::{Lattice,Locus};
use holonics::hnn::encoding::{BoundaryIncidence,DrivenEntrance};
use holonics::hnn::field::{ContactDeclaration,CribDeclaration,ReceiverDeclaration};
use holonics::hnn::port::{ExecutionPort,Handle};
use holonics::hnn::ratio::{Faces,HolonRatio,TargetPhases};
use holonics::hnn::receiving::{ReceivingPhases,ReceivingRead};
use holonics::hnn::reference::{Reception,Reference};
use holonics::hnn::{Constitution,Current,Field,FieldDeclaration,HnnError,RingDeclaration};
use holonics::ratio::{integer,rat};
use num_traits::{Signed,Zero};

fn field()->Field {
    let ring=|period,lock|RingDeclaration {period,lock,initial:0,admittance:integer(2),
        screw:ScrewGenerator::new(RatVec3::from_i64(0,0,1),RatVec3::zero()),
        placements:(0..period).map(|p|FieldDeclaration::quarter_turn(p,period)).collect(),
        reflector:(0..period).map(|p|((period-p)%period) as usize).collect()};
    Field::declare(FieldDeclaration {
        rings:vec![ring(4,vec![0,2]),ring(3,vec![0]),ring(2,vec![])],
        contacts:vec![ContactDeclaration {from:0,to:1,channel:vec![(0,0),(1,1)],admittance:integer(2),exponent:integer(2)},
            ContactDeclaration {from:1,to:2,channel:vec![(0,0),(1,1)],admittance:integer(2),exponent:integer(0)}],
        loops:vec![],sources:vec![0],offsets:vec![1],alphabet:4,step:integer(1),exponent_grain:1,
        receivers:vec![ReceiverDeclaration {ring:2,aperture:2,tolerance:rat(1,16),depth:2,
            prior:StopPrior::half(),mass:1,base:BaseMeasure::Even,receiving_prior:0}],
        crib:CribDeclaration {window:16,offset:1},population:1<<16,lattice:Default::default(),
    }.by_lattice_rule()).unwrap()
}
fn family(field:&Field,cells:Vec<ReceivingPrecisionCell>)->ReceivingPrecisionFamily {
    // Finite diagnostic workspace derived from this fixed family/shape. No theta budget
    // is increased by the scan and no installed policy chooses its own accuracy.
    let width=field.ring(2).width();let rows=2*field.alphabet();
    ReceivingPrecisionFamily::declare(2,16,cells.clone(),vec![integer(64);width],integer(1<<20),integer(1<<20),
        ReceivingPrecisionScanBudget {cells:cells.len(),row_products:(2*2+1)*rows*width*cells.len(),bits:1<<26}).unwrap()
}

#[test]
fn actual_reached_precision_scan_retains_carry_and_exposes_neighbor_certificate_gate() {
    let field=field();let reference=Reference::new(16,1<<40).with_reception(Reception::Rest);
    let theta=Constitution::initial(&field,1<<40).unwrap();
    let mut resident=reference.mount_with(&field,&Current::at_rest(&field),theta).unwrap();
    let entrance=DrivenEntrance::found(&field,0,BoundaryIncidence::declared(vec![0,1,2,3]).unwrap()).unwrap();
    let source=entrance.admit(&field,&[vec![0,2,0]]).unwrap().remove(0);
    let target=entrance.admit(&field,&[vec![3,1]]).unwrap().remove(0);
    let (moment,_)=reference.ingest(&mut resident,None,&source).unwrap();
    let phases=ReceivingPhases::declare(&field,resident.constitution(),resident.current(),&field.receivers()[0]).unwrap();
    let pending=reference.refine(&mut resident,&moment,&phases).unwrap().0;
    let (staged,actual)=reference.compare(&mut resident,pending,&target).unwrap();
    let before=format!("{:?}",resident);
    let declaration=family(&field,vec![ReceivingPrecisionCell::Native,ReceivingPrecisionCell::Fixed(Lattice::new(0)),
        ReceivingPrecisionCell::Fixed(Lattice::new(2)),ReceivingPrecisionCell::Fixed(Lattice::new(4))]);
    let scan=resident.constitution().receiving_precision_scan(&actual,&declaration).unwrap();
    assert_eq!(before,format!("{:?}",resident),"the scanner has no publication authority");
    assert_eq!(scan.work.native_successors,1);
    assert_eq!(scan.work.entries_split,4*2*field.alphabet()*field.ring(2).width());
    eprintln!("precision_native step={} work={:?}",scan.native.linear_step(Locus::ReceivingMap(2)),scan.work);
    for (i,c) in scan.candidates.iter().enumerate() {
        eprintln!("precision_neighbor index={} cell={:?} lower={} curvature={} native_payload={} proposed_payload={} description={} price=[{},{}] phase={} pairings={:?}",
            i,c.cell,c.ray.lower_alignment,c.ray.curvature_upper,c.native_map_and_carry_bits,
            c.proposed_map_and_carry_bits,c.description_bits,c.complete_price.lower,c.complete_price.upper,c.phase,
            c.pairings.iter().map(|p|(&p.native,&p.precision_change,&p.neighbor)).collect::<Vec<_>>());
    }
    let native=&scan.candidates[0];
    assert_eq!(native.disposition,ReceivingPrecisionDisposition::OrdinaryNativeCandidate);
    assert!(native.precision_delta.entries().iter().all(Zero::is_zero));
    let total=native.image.decode_total().unwrap();
    for candidate in &scan.candidates {
        assert_eq!(candidate.image.decode_total().unwrap(),total,"each exact map-plus-carry decoder retains every coordinate");
        assert_eq!(candidate.pairings.len(),2);
        for term in &candidate.pairings {assert_eq!(term.native.clone()+&term.precision_change,term.neighbor);}
        for (row,ceiling) in candidate.finite_box_logits.iter().enumerate() {
            assert!(ceiling>=&holonics::ratio::Rat::zero());
            for term in &candidate.pairings {
                let actual_change=(&term.neighbor_logits[row]-&term.native_logits[row]).abs();
                assert!(actual_change<=*ceiling,"same declared feature box encloses actual reached change");
            }
        }
        if candidate.precision_delta.entries().iter().any(|x|!x.is_zero()) {
            assert_eq!(candidate.disposition,ReceivingPrecisionDisposition::NeedsActualCandidateCertificate);
        }
    }
    assert!(scan.candidates.iter().skip(1).any(|c|c.precision_delta.entries().iter().any(|x|!x.is_zero())),
        "the actual fixed family must contain a different map endpoint");
    assert!(scan.native.steps.iter().any(|(locus,r)|*locus==Locus::ReceivingMap(2)&&r.step.alignment.is_positive()),
        "the existing native certificate reads a positive intended direction");
    assert!(scan.candidates.iter().skip(1).any(|c|c.ray.lower_alignment<=holonics::ratio::Rat::zero()),
        "a fixed rounded neighbor demonstrates why the old positive certificate cannot be copied");
    // The automatic measurement never turns a changed endpoint into an ordinary action.
    if let ReceivingPrecisionSelection::Ordinary {candidate}=scan.selection {
        assert!(scan.candidates[candidate].precision_delta.entries().iter().all(Zero::is_zero));
    }
    // Scan the single ordinary member separately: its numeric selection reduces to
    // the same ordinary native successor, without installing a new precision policy.
    let ordinary=resident.constitution().receiving_precision_scan(&actual,&family(&field,vec![ReceivingPrecisionCell::Native])).unwrap();
    assert_eq!(ordinary.selection,ReceivingPrecisionSelection::Ordinary {candidate:0});
    assert_eq!(ordinary.candidates[0].delta,native.delta);
    // The SAME original real staged comparison remains available to its actual consumer.
    reference.deposit(&mut resident,staged).unwrap();
    assert_eq!(resident.constitution().commit(),actual.deposit.commit()+1);
    assert_ne!(before,format!("{:?}",resident));
}

#[test]
fn precision_scan_refusals_leave_actual_source_handles_and_material_unchanged() {
    let field=field();let reference=Reference::new(16,1<<40);
    let theta=Constitution::initial(&field,1<<40).unwrap();
    let mut a=reference.mount_with(&field,&Current::at_rest(&field),theta.clone()).unwrap();
    let mut b=reference.mount_with(&field,&Current::at_rest(&field),theta).unwrap();
    let entrance=DrivenEntrance::found(&field,0,BoundaryIncidence::declared(vec![0,1,2,3]).unwrap()).unwrap();
    let source=entrance.admit(&field,&[vec![0,2,0]]).unwrap().remove(0);
    let target=entrance.admit(&field,&[vec![3,1]]).unwrap().remove(0);
    let (moment,_)=reference.ingest(&mut a,None,&source).unwrap();
    let phases=ReceivingPhases::declare(&field,a.constitution(),a.current(),&field.receivers()[0]).unwrap();
    let pending=reference.refine(&mut a,&moment,&phases).unwrap().0;
    let (staged,actual)=reference.compare(&mut a,pending,&target).unwrap();
    let before=format!("{:?}",a);let foreign_before=format!("{:?}",b);
    let good=family(&field,vec![ReceivingPrecisionCell::Native]);
    let wrong=ReceivingPrecisionFamily::declare(2,8,vec![ReceivingPrecisionCell::Native],vec![integer(64);field.ring(2).width()],
        integer(1<<20),integer(1<<20),ReceivingPrecisionScanBudget {cells:1,row_products:1<<16,bits:1<<26}).unwrap();
    assert!(a.constitution().receiving_precision_scan(&actual,&wrong).is_err());
    let work=ReceivingPrecisionFamily::declare(2,16,vec![ReceivingPrecisionCell::Native],vec![integer(64);field.ring(2).width()],
        integer(1<<20),integer(1<<20),ReceivingPrecisionScanBudget {cells:1,row_products:0,bits:1<<26}).unwrap();
    assert!(a.constitution().receiving_precision_scan(&actual,&work).is_err());
    let space=ReceivingPrecisionFamily::declare(2,16,vec![ReceivingPrecisionCell::Native],vec![integer(64);field.ring(2).width()],
        integer(1<<20),integer(1<<20),ReceivingPrecisionScanBudget {cells:1,row_products:1<<16,bits:0}).unwrap();
    assert!(a.constitution().receiving_precision_scan(&actual,&space).is_err());
    let mut malformed=actual.clone();malformed.forward=actual.forward.clone();
    malformed.phases.clear();assert!(a.constitution().receiving_precision_scan(&malformed,&good).is_err());
    assert_eq!(before,format!("{:?}",a));assert_eq!(foreign_before,format!("{:?}",b));
    reference.deposit(&mut a,staged).unwrap();
    assert!(matches!(a.constitution().receiving_precision_scan(&actual,&good),Err(HnnError::StaleDeposit {..})));
    // Equal founding constitutions are numerically the SAME producer material; this read-only
    // scan must not invent source-issuer authentication or publish into the other occurrence.
    assert_eq!(foreign_before,format!("{:?}",b));
    // A different real comparison learns different material at the SAME commit.
    // The subsequent returned deposit must not be scanned on the foreign material.
    let other_target=entrance.admit(&field,&[vec![0,2]]).unwrap().remove(0);
    let (bm,_)=reference.ingest(&mut b,None,&source).unwrap();
    let bp=ReceivingPhases::declare(&field,b.constitution(),b.current(),&field.receivers()[0]).unwrap();
    let pending=reference.refine(&mut b,&bm,&bp).unwrap().0;
    let (bs,_)=reference.compare(&mut b,pending,&other_target).unwrap();
    reference.deposit(&mut b,bs).unwrap();
    assert_eq!(a.constitution().commit(),b.constitution().commit());
    assert_ne!(a.constitution(),b.constitution());
    let ap=ReceivingPhases::declare(&field,a.constitution(),a.current(),&field.receivers()[0]).unwrap();
    let pending=reference.refine(&mut a,&moment,&ap).unwrap().0;
    let (_,second)=reference.compare(&mut a,pending,&target).unwrap();
    let foreign=format!("{:?}",b);
    assert!(matches!(b.constitution().receiving_precision_scan(&second,&good),Err(HnnError::ForeignDeposit {..})));
    assert_eq!(foreign,format!("{:?}",b));
}

fn ratio_operands(original:&HolonRatio)->(Vec<usize>,TargetPhases,Vec<bool>) {
    let mut targets=vec![0;original.faces().faces.len()];
    let mut phases=vec![holonics::ratio::Rat::zero();targets.len()];
    let mut compared=vec![false;targets.len()];
    let branch=original.phases()[0].branch.clone();
    for (&station,phase) in original.stations().iter().zip(original.phases()) {
        assert_eq!(phase.branch,branch);
        targets[station]=phase.target;phases[station]=phase.target_phase.clone();compared[station]=true;
    }
    (targets,TargetPhases {branch,phases},compared)
}

#[test]
fn issued_precision_prices_refuse_raw_fibre_target_phase_branch_and_station_substitutions() {
    let field=field();let reference=Reference::new(16,1<<40).with_reception(Reception::Rest);
    let theta=Constitution::initial(&field,1<<40).unwrap();
    let mut resident=reference.mount_with(&field,&Current::at_rest(&field),theta).unwrap();
    let entrance=DrivenEntrance::found(&field,0,BoundaryIncidence::declared(vec![0,1,2,3]).unwrap()).unwrap();
    let source=entrance.admit(&field,&[vec![0,2,0]]).unwrap().remove(0);
    let target=entrance.admit(&field,&[vec![3,1]]).unwrap().remove(0);
    let (moment,_)=reference.ingest(&mut resident,None,&source).unwrap();
    let phases=ReceivingPhases::declare(&field,resident.constitution(),resident.current(),&field.receivers()[0]).unwrap();
    let pending=reference.refine(&mut resident,&moment,&phases).unwrap().0;
    let (staged,actual)=reference.compare(&mut resident,pending,&target).unwrap();
    let declaration=family(&field,vec![ReceivingPrecisionCell::Native]);
    let genuine=resident.constitution().receiving_precision_scan(&actual,&declaration).unwrap();
    let before=format!("{:?}",resident);let source_before=resident.moment(&moment).unwrap().clone();
    let read_before=reference.read(&resident).unwrap();
    assert!(read_before.2.iter().any(|(h,_)|*h==Handle::Staged(staged)));
    assert!(read_before.2.iter().any(|(h,_)|*h==Handle::Moment(moment)));
    let (targets,target_phases,mask)=ratio_operands(&actual.forward);

    // Find a real executed native displacement whose fractional cell movement is
    // nonzero. Move only the unresolved raw fibre inside its SAME original cell,
    // to the opposite side of that endpoint's actual next-cell crossing. Neither
    // the issued Deposit, its gradient nor the selected eta is altered.
    let q=rat(1,16);let mut changed=None;
    for (station,pairing) in genuine.candidates[0].pairings.iter().enumerate() {
        for row in (0..pairing.native_logits.len()).step_by(2) {
            let movement=&pairing.native_logits[row];
            let residue=movement-&q*holonics::ratio::Rat::from_integer((movement/&q).floor().to_integer());
            if residue.is_zero() {continue;}
            let original=&actual.forward.faces().logits[station][row];
            let fibre=&actual.forward.faces().faces[station].cells()[row/2].fibre;
            let crossing=&q-&residue;
            let new_fibre=if fibre<&crossing {(&crossing+&q)/integer(2)} else {&crossing/integer(2)};
            let replacement=original-fibre+new_fibre;
            assert_ne!((original+movement)/&q,(&replacement+movement)/&q);
            assert_ne!(((original+movement)/&q).floor(),((&replacement+movement)/&q).floor());
            changed=Some((station,row,replacement));break;
        }
        if changed.is_some() {break;}
    }
    let (station,row,replacement)=changed.expect("the real native endpoint has a nonintegral cell displacement");
    let mut logits=actual.forward.faces().logits.clone();logits[station][row]=replacement;
    let reads=logits.into_iter().map(|x|ReceivingRead::of_logits(x,16)).collect::<Vec<_>>();
    let replaced_faces=Faces::of_reads(&reads,16).unwrap();
    for (original,replaced) in actual.forward.faces().faces.iter().zip(&replaced_faces.faces) {
        assert_eq!(original.observation(),replaced.observation(),"all observed grain cells and phase blocks remain the SAME");
    }
    let substituted=HolonRatio::compare_partition(replaced_faces,&targets,&target_phases,&mask).unwrap();
    assert_eq!(substituted.covector().unwrap(),actual.forward.covector().unwrap(),
        "the old sample/covector check cannot detect this raw-fibre substitution");
    let mut raw=actual.clone();raw.forward=substituted;

    let mut changed_targets=targets.clone();changed_targets[0]=(changed_targets[0]+1)%field.alphabet();
    let mut target_read=actual.clone();
    target_read.forward=HolonRatio::compare_partition(actual.forward.faces().clone(),&changed_targets,&target_phases,&mask).unwrap();
    let mut changed_phases=target_phases.clone();changed_phases.phases[0]+=rat(1,16);
    let mut phase_read=actual.clone();
    phase_read.forward=HolonRatio::compare_partition(actual.forward.faces().clone(),&targets,&changed_phases,&mask).unwrap();
    let mut changed_branch=target_phases.clone();changed_branch.branch+=1;
    let mut branch_read=actual.clone();
    branch_read.forward=HolonRatio::compare_partition(actual.forward.faces().clone(),&targets,&changed_branch,&mask).unwrap();
    assert_eq!(branch_read.forward.covector().unwrap(),actual.forward.covector().unwrap(),
        "branch substitution alone keeps the numerical odometer covector");
    let mut changed_mask=mask.clone();changed_mask[0]=false;
    let mut station_read=actual.clone();
    station_read.forward=HolonRatio::compare_partition(actual.forward.faces().clone(),&targets,&target_phases,&changed_mask).unwrap();

    for (name,substitution) in [("raw_fibre",raw),("target",target_read),("phase",phase_read),
        ("branch",branch_read),("station",station_read)] {
        assert_eq!(substitution.deposit,actual.deposit,"the authentic original deposit is retained");
        assert!(matches!(resident.constitution().receiving_precision_scan(&substitution,&declaration),
            Err(HnnError::Unadmitted {reason:"a precision price consumes its immutable issued faces, stations, full request and phases"})),
            "{name} must refuse at the issued comparison owner BEFORE the detached native successor");
        assert_eq!(before,format!("{:?}",resident));
        assert_eq!(reference.read(&resident).unwrap(),read_before);
        assert_eq!(resident.moment(&moment).unwrap(),&source_before);
        eprintln!("issued_precision_substitution name={name} refused resident_unchanged=true original_staged_and_source_available=true");
    }
    assert_eq!(resident.constitution().receiving_precision_scan(&actual,&declaration).unwrap(),genuine);
    reference.deposit(&mut resident,staged).unwrap();
    assert_eq!(resident.constitution().commit(),actual.deposit.commit()+1);
    assert_eq!(resident.moment(&moment).unwrap(),&source_before);
}
