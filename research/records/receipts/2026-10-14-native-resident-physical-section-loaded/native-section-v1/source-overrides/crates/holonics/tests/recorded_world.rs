//! The common machine: actual pressure, independent encoded intake, a participating World,
//! retained keys, actual consequence/correction, then continuing pressure/action.
//! These are native law fixtures, not independently specified useful task performance.

use holonics::compression::landmark::context::{BaseMeasure,StopPrior};
use holonics::geometry::{RatVec3,screw::ScrewGenerator};
use holonics::hnn::{Constitution,Current,Encoded,Field,FieldDeclaration,RingDeclaration,WordOpening};
use holonics::hnn::constitution::Lattice;
use holonics::hnn::encoding::{BoundaryIncidence,DrivenEntrance};
use holonics::hnn::field::{ConstitutionRead,ContactDeclaration,CribDeclaration,ReceiverDeclaration};
use holonics::hnn::physical::PhysicalReceiver;
use holonics::hnn::physical::action::{AdmittedWaves,BoundJointWorld,KeyState,ModelKey,WorldModel,RecordedWorldConsequenceReturn};
use holonics::hnn::propagation::Operands;
use holonics::hnn::receiving::ReceivingPhases;
use holonics::hnn::reference::RecordingDeclaration;
use holonics::hnn::ring::ResonatorMaterial;
use holonics::hnn::wave::{MatchedWave,WavePort};
use holonics::hnn::word::{RecordedDrive,EndChange};
use holonics::hnn::word::action::PortPreparation;
use holonics::hnn::word::variation::VariationBudget;
use holonics::holon::{Holon,HolonState,PortHolon};
use holonics::holon::law::{ReferenceHolon,Scheme};
use holonics::ratio::{Rat,integer,rat};
use holonics::ratio::linear::{ExactRatMatrix,inertia::SymmetricForm};
use holonics::receiver::receipt::{ReceiptLaw,RegionChart};
use holonics::receiver::reception::{JointLaw,ReceiverFace};
use num_traits::Zero;

const N:usize=4;

fn fixture()->(Field,Constitution,Encoded,RecordingDeclaration) {fixture_budget(u64::MAX)}

fn fixture_budget(budget:u64)->(Field,Constitution,Encoded,RecordingDeclaration) {
    let ring=|source|RingDeclaration {period:2,
        screw:ScrewGenerator::new(RatVec3::from_i64(0,0,1),RatVec3::zero()),
        placements:(0..2).map(|node|FieldDeclaration::quarter_turn(node,2)).collect(),
        lock:if source {vec![0,1]} else {vec![]},reflector:vec![0,1],admittance:integer(2),initial:0};
    // The pressure source has no symbolic lock: actual symbols advance their World-source
    // navigator, never the immutable recording navigator. This is the declared ingress scope.
    let field=Field::declare(FieldDeclaration {rings:vec![ring(false),ring(true),ring(false)],
        contacts:vec![0,1].into_iter().map(|from|ContactDeclaration {from,to:2,channel:vec![(0,0),(1,1)],
            admittance:integer(2),exponent:integer(0)}).collect(),loops:vec![],sources:vec![0,1],offsets:vec![],
        alphabet:2,step:integer(1),exponent_grain:1,receivers:vec![ReceiverDeclaration {ring:2,aperture:2,
            tolerance:rat(1,16),depth:2,prior:StopPrior::half(),mass:1,base:BaseMeasure::Even,receiving_prior:0}],
        crib:CribDeclaration {window:16,offset:1},population:1<<16,lattice:Default::default()}.by_lattice_rule()).unwrap();
    let identity=ExactRatMatrix::identity(N).unwrap();
    let mut theta=Constitution::initial(&field,budget).unwrap()
        .with_ports(2,None,None,Some(identity.clone())).unwrap()
        .with_ring_resonator(&field,0,ResonatorMaterial::new(identity.clone(),identity.scaled(&integer(2)),
            ExactRatMatrix::zero(N,N).unwrap(),None).unwrap()).unwrap();
    // Existing constant element scope admits external source-clock translations. This is
    // the same fixed-coefficient first scope as native optional-J packet ingress.
    for ring in 0..field.rings().len() {
        theta=theta.with_element(ring,identity.clone(),ExactRatMatrix::zero(N,N).unwrap(),
            (0..N).map(|_|(vec![Rat::zero();N],vec![Rat::zero();N])).collect()).unwrap();
    }
    let entrance=DrivenEntrance::found(&field,1,BoundaryIncidence::declared(vec![0,1]).unwrap()).unwrap();
    let packet=entrance.admit(&field,&[vec![0]]).unwrap().remove(0);
    (field,theta,packet,RecordingDeclaration {ring:0,coordinate:0,lattice:Some(Lattice::new(32))})
}

fn world_law(field:&Field)->Holon {
    let omega=ExactRatMatrix::new((0..2*N).map(|i|(0..2*N).map(|j|
        if i<N && j==N+i {-integer(1)} else if i>=N && j==i-N {integer(1)} else {Rat::zero()}).collect()).collect()).unwrap();
    let storage=SymmetricForm::from_rows((0..2*N).map(|i|(0..2*N).map(|j|
        if i==j {integer(1)} else {Rat::zero()}).collect()).collect()).unwrap();
    let input=ExactRatMatrix::new((0..2*N).map(|i|(0..N).map(|j|
        if i==j {integer(1)} else {Rat::zero()}).collect()).collect()).unwrap();
    let _=field;
    Holon::new(PortHolon::medium(&omega,&ExactRatMatrix::zero(2*N,2*N).unwrap(),storage,&input,false).unwrap()).unwrap()
}

fn world_and_keys(field:&Field,chart:&Encoded,origin:usize)->(BoundJointWorld,Vec<ModelKey>) {
    let law=ReferenceHolon::new(world_law(field),field.step().clone(),Scheme::Midpoint).unwrap();
    let face=ReceiverFace::receiver_state(N,N).unwrap();
    let joint=JointLaw::new(law.clone(),N).unwrap();
    let state=HolonState::at(vec![Rat::zero();2*N],0);
    let readers=(0..2*N).map(|i|(0..2*N).map(|j|if i==j {integer(1)} else {Rat::zero()}).collect()).collect();
    let receipt=ReceiptLaw::new(2*N,readers,vec![RegionChart::new(integer(1),field.step().clone(),0).unwrap();2*N]).unwrap();
    let world=BoundJointWorld::new_recorded(field,joint,state,face.clone(),receipt,vec![integer(2);N],chart.clone(),origin).unwrap();
    let true_key=ModelKey::declare(law.clone(),vec![integer(2);N]).unwrap().with_face(face,N).unwrap();
    let wrong_face=ReceiverFace::new(ExactRatMatrix::zero(N,N).unwrap(),ExactRatMatrix::identity(N).unwrap(),
        vec![integer(100),Rat::zero(),Rat::zero(),Rat::zero()],vec![Rat::zero();N]).unwrap();
    let wrong_key=ModelKey::declare(law,vec![integer(2);N]).unwrap().with_face(wrong_face,N).unwrap();
    (world,vec![true_key,wrong_key])
}

fn seed<'f>(field:&'f Field,theta:Constitution,chart:&Encoded,record:RecordingDeclaration)
    ->(PhysicalReceiver<'f>,usize,WavePort) {
    let current=Current::at_rest(field);let receiver=&field.receivers()[0];
    let ticks=ReceivingPhases::declare(field,&theta,&current,receiver).unwrap().junction_steps();
    let ops=Operands::exact_at_cut(field,&theta,&current).unwrap();
    let mut standalone=WavePort::on_lattice(ops.resonators()[0].clone().unwrap(),0,Lattice::new(32)).unwrap();
    let wave=MatchedWave::new(integer(2),field.step().clone(),vec![Rat::zero();ticks]).unwrap();
    let mut medium=PhysicalReceiver::new(field,theta,current,WordOpening::Rest).unwrap();
    // The existing recorded owner binds the port on one actual full Word. Ending its explicitly
    // declared differential keeps the source/primal/recording, as required by the World guard.
    let end=EndChange::rest(field,&ops);
    let states=end.storage.iter().flatten().count()+end.arrivals.iter().flatten().flatten().count()
        +end.states.iter().flatten().flatten().count()+end.resonators.iter().flatten().flatten().flatten().count();
    let parameters:usize=(0..field.contacts().len()).map(|contact|
        [medium.constitution().contact_storage(contact),medium.constitution().contact_stiffness(contact),
         medium.constitution().contact_dissipation(contact)].iter().map(|f|f.rows()*f.columns()).sum::<usize>()).sum();
    let received=medium.receive_recorded_contact_blind(chart,receiver,&wave,0,Some(record),Some(
        VariationBudget {ratios:(states*parameters).max((states+parameters)*receiver.aperture*2*field.alphabet()),
            bits:u64::MAX,column_ticks:parameters*ticks})).unwrap();
    assert!(received.closes());
    for tick in standalone.receive(&wave).unwrap() {tick.unwrap();}
    assert!(medium.end_held_contact_variation().is_some());
    assert!(medium.resident().held_contact_variation().is_none());
    (medium,ticks,standalone)
}

fn preparation(field:&Field)->PortPreparation {
    PortPreparation::new(field,1,ExactRatMatrix::new(vec![vec![integer(1)],vec![Rat::zero()],
        vec![Rat::zero()],vec![Rat::zero()]]).unwrap()).unwrap()
}

#[test]
fn recorded_pressure_intake_world_consequence_correction_and_continuation_share_the_actual_medium() {
    let (field,theta,packet,record)=fixture();let chart=packet.part(0..0).unwrap();
    let receiver=&field.receivers()[0];let prep=preparation(&field);
    let (mut medium,ticks,mut standalone)=seed(&field,theta,&chart,record);
    let (world,keys)=world_and_keys(&field,&chart,ticks);
    medium.bind_recorded_world(world,1).unwrap();
    medium.bind_world_model(WorldModel::found(keys,0).unwrap().with_face_observations()).unwrap();
    let before_record=medium.resident().recording().unwrap().clone();
    let wave=MatchedWave::new(integer(2),field.step().clone(),(0..ticks).map(|n|rat(n as i64+1,7)).collect()).unwrap();
    let prepared=medium.prepare_recorded_world(&chart,receiver,&prep,&[false,true],RecordedDrive::Supplied {wave:wave.clone(),from:0}).unwrap();
    let admitted=AdmittedWaves::declare_native(prepared.preparation(),0,integer(1),64).unwrap();
    assert!(prepared.ask_world_keys(&admitted).is_err(),
        "the nonlinear recorded prospect retains/refuses the initially plural state fibres");
    let received=prepared.encounter(&admitted,&[integer(1)]).unwrap();
    assert!(received.encounter.is_ok());assert!(received.word.closes());assert!(received.balances.closes());
    assert_eq!(received.source_returns.len(),ticks);
    assert!(received.boundary_carry.remainder().iter().any(|r|!r.is_zero()),
        "the continuation/source projection control has a genuinely nonzero World wave fibre");
    assert!(received.source_returns.iter().all(|r|&r.work+&received.encounter.as_ref().unwrap().steps()[r.tick-1].port_work==Rat::zero()));
    for tick in standalone.receive(&wave).unwrap() {tick.unwrap();}
    assert_eq!(received.recording.state(),standalone.state());
    assert_eq!(received.recording.remainders(),standalone.remainders());
    assert_eq!(before_record.ticks()+ticks,received.recording.ticks());
    assert_eq!(medium.participating_world().unwrap().native_tick().unwrap(),received.carry.ticks);
    assert_eq!(medium.world_model().unwrap().tick(),ticks as u64);
    assert!(medium.participating_world().unwrap().is_available());
    assert!(matches!(medium.world_model().unwrap().states()[1],KeyState::FaceIncompatible {..}));
    let comparison=received.comparison.as_ref().unwrap().as_ref().unwrap();
    assert!(comparison.publication.is_some());
    assert_ne!(comparison.receiving_before,comparison.receiving_after);
    assert!(comparison.publication.as_ref().unwrap().contact_candidate_scope.is_some());
    // Intake advances actual source owners without advancing native/World/recording clocks.
    let before_tick=received.carry.ticks;let before_world=medium.participating_world().unwrap().state().clone();
    let ingress=medium.ingest_recorded_contact_source(None,&packet).unwrap();
    assert_eq!(ingress.ingested.forward.cells,packet.len());assert!(ingress.variation.is_none());
    assert!(ingress.projected_world_boundary.is_some());
    assert_eq!(medium.resident().recording().unwrap(),&received.recording);
    assert_eq!(medium.participating_world().unwrap().state(),&before_world);
    assert_eq!(medium.resident().carried().unwrap().ticks,before_tick);
    // A new actual consequence uses the contemporary source, R, recording and World model.
    let prepared=medium.prepare_recorded_world(&chart,receiver,&prep,&[false,true],RecordedDrive::FreeTermination).unwrap();
    let admitted=AdmittedWaves::declare_native(prepared.preparation(),0,integer(1),64).unwrap();
    let possible=prepared.ask_world_keys(&admitted).unwrap();
    let requested=possible.outcomes[0].keys[0].1.clone();
    let result=prepared.encounter_world_consequence(&admitted,&requested).unwrap();
    let RecordedWorldConsequenceReturn::Executed {reception,fulfilled,..}=result else {panic!("the law-fixture requested face is reachable");};
    assert_eq!(fulfilled,Some(true));assert!(reception.encounter.is_ok());
    assert_eq!(reception.carry.ticks,before_tick+ticks);
    assert_eq!(medium.world_model().unwrap().tick(),(2*ticks) as u64);
    assert!(medium.participating_world().unwrap().is_available());
    assert!(medium.resident().held_contact_variation().is_none());
}

#[test]
fn missing_pressure_and_unsupported_recorded_world_futures_refuse_without_mutation() {
    let (field,theta,packet,record)=fixture();let chart=packet.part(0..0).unwrap();
    let (mut medium,ticks,_)=seed(&field,theta,&chart,record);
    let (world,_)=world_and_keys(&field,&chart,ticks);
    let before=format!("{:?}",medium.resident());
    assert!(medium.bind_recorded_world(world,0).is_err());
    assert_eq!(format!("{:?}",medium.resident()),before);
    let (world,_)=world_and_keys(&field,&chart,ticks);medium.bind_recorded_world(world,1).unwrap();
    let before=format!("{:?}",medium.resident());let prep=preparation(&field);
    let wave=MatchedWave::new(integer(2),field.step().clone(),vec![integer(1);ticks-1]).unwrap();
    assert!(medium.prepare_recorded_world(&chart,&field.receivers()[0],&prep,&[false,true],
        RecordedDrive::Supplied {wave,from:0}).is_err());
    assert_eq!(format!("{:?}",medium.resident()),before);
    // An ordinary contact-only continuation would fail to advance the participating World.
    let wave=MatchedWave::new(integer(2),field.step().clone(),vec![integer(1);ticks]).unwrap();
    assert!(medium.receive_recorded_contact_continuing_blind(&chart,&field.receivers()[0],&wave,0).is_err());
    assert_eq!(format!("{:?}",medium.resident()),before);
    assert!(medium.participating_world().unwrap().is_available());
}

struct Samples {values:Vec<Rat>,at:usize,chunk:usize}
impl holonics::hnn::wave::input::ExactChunkSource for Samples {
    type Error=std::convert::Infallible;
    fn read_chunk(&mut self,maximum:std::num::NonZeroUsize)->Result<Vec<Rat>,Self::Error> {
        let end=(self.at+maximum.get().min(self.chunk)).min(self.values.len());
        let next=self.values[self.at..end].to_vec();self.at=end;Ok(next)
    }
}

#[test]
fn actual_backing_chunks_and_material_refusal_still_acknowledge_pressure_and_independent_packet_intake() {
    use holonics::hnn::wave::input::{MatchedInput,PacketInput,RecordedInputLaw};
    use std::num::NonZeroUsize;
    let mut outcomes=Vec::new();
    for chunk in [usize::MAX,1] {
        // Zero explicitly refuses new material publication. It is not a larger resource policy.
        let (field,theta,packet,record)=fixture_budget(0);let chart=packet.part(0..0).unwrap();
        let (mut medium,ticks,_)=seed(&field,theta,&chart,record);
        let (world,keys)=world_and_keys(&field,&chart,ticks);
        medium.bind_recorded_world(world,1).unwrap();
        medium.bind_world_model(WorldModel::found(keys,0).unwrap().with_face_observations()).unwrap();
        let mut input=MatchedInput::new(Samples {values:(0..ticks).map(|n|rat(n as i64+1,7)).collect(),at:0,chunk},
            "actual-world-pressure".into(),record,integer(2),field.step().clone(),0,NonZeroUsize::new(ticks).unwrap()).unwrap();
        let returned=input.encounter_recorded_world(&mut medium,&chart,&field.receivers()[0],&preparation(&field),
            &[false,true],|native|Ok((AdmittedWaves::declare_native(native,0,integer(1),64)?,vec![integer(1)]))).unwrap();
        assert_eq!(returned.span.samples,0..ticks);assert_eq!(returned.span.ticks,ticks..2*ticks);
        assert_eq!(returned.span.law,RecordedInputLaw::CompleteWorld);
        assert_eq!(input.offset(),ticks);assert_eq!(input.buffered(),0);
        assert!(returned.reception.encounter.is_ok());
        assert!(matches!(returned.reception.comparison,Err(holonics::hnn::HnnError::ConstitutionBudget {..})),
            "the actual receiving return hits the explicitly denied material budget");
        assert!(medium.participating_world().unwrap().is_available());
        let recording=medium.resident().recording().unwrap().clone();
        let world=medium.participating_world().unwrap().state().clone();
        let mut packet_input=PacketInput::new(&packet,"independent-information-after-world-refusal".into(),None,
            NonZeroUsize::new(1).unwrap()).unwrap();
        let intake=packet_input.ingest_next(&mut medium).unwrap().unwrap();
        assert!(packet_input.complete());assert_eq!(packet_input.offset(),packet.len());
        assert_eq!(intake.ingress.ingested.forward.cells,packet.len());
        assert_eq!(medium.resident().recording().unwrap(),&recording);
        assert_eq!(medium.participating_world().unwrap().state(),&world);
        outcomes.push((medium.current().clone(),medium.resident().carried().unwrap().clone(),recording,
            world,medium.constitution().clone(),medium.world_model().unwrap().clone(),
            medium.participating_world().unwrap().source_boundary().unwrap().clone(),returned.reception.reads));
    }
    assert_eq!(outcomes[0],outcomes[1],"I/O partitions leave the actual common native/World future unchanged");
}
