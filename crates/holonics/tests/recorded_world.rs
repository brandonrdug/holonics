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
use num_traits::{Signed, Zero};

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

fn joined_response_budget(field:&Field,theta:&Constitution,ticks:usize)->VariationBudget {
    use holonics::holon::law::HolonLaw;
    let current=Current::at_rest(field);
    let ops=Operands::exact_at_cut(field,theta,&current).unwrap();
    let point=EndChange::rest(field,&ops);
    let states=point.storage.iter().flatten().count()+point.arrivals.iter().flatten().flatten().count()
        +point.states.iter().flatten().flatten().count()+point.resonators.iter().flatten().flatten().flatten().count();
    let parameters=(0..field.contacts().len()).map(|a|
        [theta.contact_storage(a),theta.contact_stiffness(a),theta.contact_dissipation(a)]
            .into_iter().map(|f|f.rows()*f.columns()).sum::<usize>()).sum::<usize>();
    let law=ReferenceHolon::new(world_law(field),field.step().clone(),Scheme::Midpoint).unwrap();
    let holon=law.holon();let counts=holon.counts();
    let state=HolonState::at(vec![Rat::zero();counts.storage],0);
    let coefficients=law.prepare_commit(&state,&vec![Rat::zero();counts.external],
        holon.storage_at(0),holon.active().relation(),holon.storage_at(1)).unwrap();
    // The exact initial future retains TWO complete numerical frames plus F/G/P/Q
    // and Xi/E, matching its actual storage owner. This is a workload-derived extent.
    let mut frame=1+counts.storage*counts.storage;
    for matrix in [&coefficients.storage,&coefficients.flow_coefficient,&coefficients.effort_coefficient,
        &coefficients.dirac_flow,&coefficients.dirac_effort,&coefficients.system,
        &coefficients.external_effort_coefficient,&coefficients.external_target] {
        frame+=matrix.entries().len();
    }
    frame+=coefficients.flow_constant.len()+coefficients.effort_constant.len()+coefficients.target.len()
        +counts.storage+counts.external;
    let charts=counts.storage*counts.storage+2*counts.storage*counts.external+counts.external*counts.external;
    // Only the native finite codec stores six coordinate families and its typed
    // units; the separate exact World representation retains its own full extent.
    let native_finite=6*states*parameters+states+parameters+1;
    VariationBudget {ratios:native_finite+2*parameters*counts.storage+2*frame+charts,
        bits:holonics::hnn::constitution::CAMPAIGN_ONE_BUDGET,
        column_ticks:2*parameters*3*ticks}
}

#[test]
fn prospective_coupled_world_columns_follow_actual_pressure_and_free_acknowledgements() {
    let (field,theta,packet,record)=fixture();let chart=packet.part(0..0).unwrap();
    let receiver=&field.receivers()[0];
    let (mut exact,ticks,_)=seed(&field,theta.clone(),&chart,record.clone());
    let (mut finite,finite_ticks,_)=seed(&field,theta.clone(),&chart,record.clone());
    assert_eq!(ticks,finite_ticks);
    let (world,_)=world_and_keys(&field,&chart,ticks);exact.bind_recorded_world(world,1).unwrap();
    let (world,_)=world_and_keys(&field,&chart,ticks);finite.bind_recorded_world(world,1).unwrap();
    let budget=joined_response_budget(&field,exact.constitution(),ticks);
    let before=format!("{:?}",exact.resident());
    let refused=exact.begin_recorded_world_contact_translation_scope(VariationBudget {ratios:0,..budget});
    assert!(refused.is_err());assert_eq!(format!("{:?}",exact.resident()),before);
    let primal=exact.resident().carried().unwrap().clone();
    let recording=exact.resident().recording().unwrap().clone();
    let world_point=exact.participating_world().unwrap().state().clone();
    exact.begin_recorded_world_contact_translation_scope(budget).unwrap();
    finite.begin_recorded_world_contact_translation_scope(budget).unwrap();
    assert_eq!(exact.resident().carried(),Some(&primal));
    assert_eq!(exact.resident().recording(),Some(&recording));
    assert_eq!(exact.participating_world().unwrap().state(),&world_point);
    assert_eq!(exact.resident().held_contact_variation().unwrap().reading().words,0);
    assert!(exact.resident().held_contact_variation().unwrap().world_columns().unwrap()
        .iter().flatten().all(Rat::is_zero));
    let before=format!("{:?}",exact.resident());
    assert!(exact.begin_recorded_world_contact_translation_scope(budget).is_err());
    assert_eq!(format!("{:?}",exact.resident()),before);
    // An independently declared error-only box and prospective differential grain.
    // The actual World Xi/E remain exact, with every stored coordinate charged.
    let (mut constrained,constrained_ticks,_)=seed(&field,theta,&chart,record);
    assert_eq!(ticks,constrained_ticks);
    let (world,_)=world_and_keys(&field,&chart,ticks);
    constrained.bind_recorded_world(world,1).unwrap();
    constrained.begin_recorded_world_contact_translation_scope(
        VariationBudget {ratios:budget.ratios-1,..budget}).unwrap();
    let before=format!("{:?}",constrained.resident());
    let refused=constrained.declare_finite_contact_error_box(rat(1,65536),integer(1<<16));
    assert!(matches!(refused,Err(holonics::hnn::HnnError::Unadmitted {reason:
        "the finite center, radius, meshes, envelope and typed units fit the predeclared ratio allocation"})));
    assert_eq!(format!("{:?}",constrained.resident()),before);
    finite.declare_finite_contact_error_box(rat(1,65536),integer(1<<16)).unwrap();
    assert_eq!(finite.resident().held_contact_variation().unwrap().reading().retained_ratios,
        budget.ratios);
    let wave=MatchedWave::new(integer(2),field.step().clone(),
        (0..ticks).map(|t|rat(t as i64+1,7)).collect()).unwrap();
    for passage in 0..3 {
        let drive=if passage==0 {RecordedDrive::Supplied {wave:wave.clone(),from:0}}
            else {RecordedDrive::FreeTermination};
        let a=exact.receive_recorded_coupled_world_blind(&chart,receiver,drive.clone()).unwrap();
        let b=finite.receive_recorded_coupled_world_blind(&chart,receiver,drive).unwrap();
        assert!(a.word.closes()&&b.word.closes());assert!(a.balances.closes()&&b.balances.closes());
        assert_eq!(a.carry,b.carry);assert_eq!(a.recording,b.recording);
        assert_eq!(a.boundary_carry,b.boundary_carry);assert_eq!(a.source_returns,b.source_returns);
        assert_eq!(exact.current(),finite.current());assert_eq!(exact.constitution(),finite.constitution());
        assert_eq!(exact.participating_world().unwrap().state(),finite.participating_world().unwrap().state());
        assert!(exact.participating_world().unwrap().is_available());
        assert!(finite.participating_world().unwrap().is_available());
        assert_eq!(a.carry.ticks,(passage+2)*ticks);
        assert_eq!(a.variation.words,passage+1);assert_eq!(b.variation.words,passage+1);
        assert_eq!(a.world_variation.native_origin,ticks);assert_eq!(a.world_variation.world_origin,0);
        assert_eq!(a.world_variation.steps,(passage+1)*ticks);
        assert_eq!(a.world_variation.column_steps,(passage+1)*ticks*a.variation.parameters);
        assert_eq!(a.world_variation.next_native_tick,a.carry.ticks);
        assert_eq!(a.world_variation.next_world_tick,exact.participating_world().unwrap().state().commit);
        assert_eq!(a.world_variation.steps,b.world_variation.steps);
        let j=exact.resident().held_contact_variation().unwrap().columns();
        let jhat=finite.resident().held_contact_variation().unwrap().columns();
        let errors=finite.resident().held_contact_variation().unwrap().column_radii();
        let values=|column:&EndChange|column.storage.iter().chain(column.arrivals.iter().flatten())
            .chain(column.states.iter().flatten()).chain(column.resonators.iter().flatten().flatten())
            .flatten().cloned().collect::<Vec<_>>();
        assert_eq!(j.len(),jhat.len());assert_eq!(j.len(),errors.len());
        for ((oracle,center),radius) in j.iter().zip(&jhat).zip(&errors) {
            let oracle=values(oracle);let center=values(center);assert_eq!(oracle.len(),radius.len());
            assert!(oracle.iter().zip(&center).zip(radius).all(|((x,c),e)|(x-c).abs()<=*e));
        }
        assert_eq!(a.world_columns.len(),b.world_columns.len());
        assert_eq!(b.world_columns.len(),b.world_column_radii.len());
        for ((oracle,center),radius) in a.world_columns.iter().zip(&b.world_columns).zip(&b.world_column_radii) {
            assert_eq!(oracle.len(),center.len());assert_eq!(center.len(),radius.len());
            assert!(oracle.iter().zip(center).zip(radius).all(|((x,c),e)|(x-c).abs()<=*e));
        }
        assert!(a.variation.retained_bits<=budget.bits && b.variation.retained_bits<=budget.bits);
        assert!(a.variation.retained_ratios<=budget.ratios);
        assert_eq!(b.variation.retained_ratios,budget.ratios);
    }
    assert!(exact.resident().held_contact_variation().unwrap().world_columns().unwrap()
        .iter().flatten().any(|x|!x.is_zero()),"the actual native wave reaches a nonzero World sensitivity");
    assert!(finite.resident().held_contact_variation().unwrap().world_column_radii().unwrap()
        .iter().flatten().any(|e|!e.is_zero()),"the retained World future consumes native finite error");
}

fn coupled_station_allowance(field:&Field,theta:&Constitution,ticks:usize)->(VariationBudget,holonics::hnn::word::variation::gain::StationResponseBudget) {
    let mut held=joined_response_budget(field,theta,ticks);
    let ops=Operands::exact_at_cut(field,theta,&Current::at_rest(field)).unwrap();
    let point=EndChange::rest(field,&ops);
    let states=point.storage.iter().flatten().count()+point.arrivals.iter().flatten().flatten().count()
        +point.states.iter().flatten().flatten().count()+point.resonators.iter().flatten().flatten().flatten().count();
    let parameters=(0..field.contacts().len()).map(|a|
        [theta.contact_storage(a),theta.contact_stiffness(a),theta.contact_dissipation(a)]
            .into_iter().map(|x|x.rows()*x.columns()).sum::<usize>()).sum::<usize>();
    let world_states=2*N;
    // Four declared observed Words plus two blind Words: charge both native and
    // actual Robin applications for every held/opening axis, before passage.
    held.column_ticks=2*(parameters+states+world_states)*6*ticks;
    let rows=field.receivers()[0].aperture*2*field.alphabet();
    let response=holonics::hnn::word::variation::gain::StationResponseBudget {
        ratios:rows*(2*parameters+states+world_states),bits:held.bits,
    };
    (held,response)
}

#[test]
fn coupled_station_costate_pairs_world_carry_and_receiving_return_then_later_comparison() {
    use holonics::hnn::physical::contact::ContactObservation;
    let (field,theta,packet,record)=fixture();let chart=packet.part(0..0).unwrap();let receiver=&field.receivers()[0];
    let target=DrivenEntrance::found(&field,1,BoundaryIncidence::declared(vec![0,1]).unwrap()).unwrap()
        .admit(&field,&[vec![1,0]]).unwrap().remove(0);
    let (mut exact,ticks,_)=seed(&field,theta.clone(),&chart,record.clone());
    let (mut finite,_,_)=seed(&field,theta.clone(),&chart,record);
    let (budget,response_budget)=coupled_station_allowance(&field,exact.constitution(),ticks);
    for medium in [&mut exact,&mut finite] {
        let (world,_)=world_and_keys(&field,&chart,ticks);medium.bind_recorded_world(world,1).unwrap();
        medium.begin_recorded_world_contact_translation_scope(budget).unwrap();
    }
    finite.declare_finite_contact_error_box(rat(1,65536),integer(1<<16)).unwrap();
    let wave=MatchedWave::new(integer(2),field.step().clone(),(0..ticks).map(|t|rat(t as i64+1,7)).collect()).unwrap();
    let mut world_carried=false;let mut receiving_moved=false;
    for passage in 0..3 {
        let drive=if passage==0 {RecordedDrive::Supplied {wave:wave.clone(),from:0}} else {RecordedDrive::FreeTermination};
        let a=exact.communicate_recorded_coupled_world(&chart,receiver,drive.clone(),response_budget,|blind| {
            assert_eq!(blind.carry.ticks,(passage+2)*ticks);
            Some(ContactObservation {observed:target.clone(),compared:vec![true;receiver.aperture]})
        }).unwrap();
        let b=finite.communicate_recorded_coupled_world(&chart,receiver,drive,response_budget,|blind| {
            assert!(blind.word.closes()&&blind.balances.closes());
            Some(ContactObservation {observed:target.clone(),compared:vec![true;receiver.aperture]})
        }).unwrap();
        assert_eq!(a.blind.carry,b.blind.carry);assert_eq!(a.blind.recording,b.blind.recording);
        assert_eq!(a.blind.boundary_carry,b.blind.boundary_carry);assert_eq!(a.blind.source_returns,b.blind.source_returns);
        let ar=a.station_response.as_ref().expect("actual complete coupled observer");
        let br=b.station_response.as_ref().expect("actual complete finite observer");
        assert_eq!(ar.opening_world_coordinates,2*N);assert_eq!(br.opening_world_coordinates,2*N);
        let ac=a.comparison.as_ref().expect("actual same-Word comparison").as_ref().unwrap();
        let bc=b.comparison.as_ref().expect("actual same-Word finite comparison").as_ref().unwrap();
        assert_eq!(ac.ratio,bc.ratio);assert!(ac.coupled_world.is_some()&&bc.coupled_world.is_some());
        assert_eq!(ac.opening_return.native_costate,bc.opening_return.native_costate);
        assert_eq!(ac.opening_return.world_costate,bc.opening_return.world_costate);
        assert_eq!(ac.opening_return.world_costate.len(),2*N);
        assert!(ac.metric.is_empty()&&bc.metric.is_empty(),"no native-only CKD bound is passed as a coupled metric");
        for ((oracle,center),error) in ac.total.iter().zip(&bc.total).zip(&bc.total_radius) {assert!((oracle-center).abs()<=*error);}
        for ((oracle,center),error) in ac.carried.iter().zip(&bc.carried).zip(&bc.carried_radius) {assert!((oracle-center).abs()<=*error);}
        for ((oracle,center),error) in ac.within_word.iter().zip(&bc.within_word).zip(&bc.within_word_radius) {assert!((oracle-center).abs()<=*error);}
        for c in [ac,bc] {
            for j in 0..c.total.len() {
                assert_eq!(c.carried[j],&c.opening_return.native_carried[j]+&c.opening_return.world_carried[j]);
                assert_eq!(c.carried_radius[j],&c.opening_return.native_radius[j]+&c.opening_return.world_radius[j]);
                assert_eq!(c.total[j],&c.within_word[j]+&c.carried[j]);
            }
        }
        world_carried|=ac.opening_return.world_carried.iter().any(|x|!x.is_zero());
        let ap=a.publication.as_ref().expect("receiving-only native publication");
        let bp=b.publication.as_ref().expect("receiving-only finite publication");
        if let (Some(ap),Some(bp))=(ap,bp) {
            assert_eq!(ap.before,bp.before);assert_eq!(ap.after,bp.after);
            assert!(ap.comparison_return.factors().is_empty()&&bp.comparison_return.factors().is_empty());
            receiving_moved|=ap.before!=ap.after;
            assert!(ap.publication.contact_candidate_scope.is_some());
            assert!(ap.publication.steps.iter().all(|(_,s)|s.contact_candidate_scope==ap.publication.contact_candidate_scope));
            assert_eq!(ap.world.native_origin,ticks);assert_eq!(bp.world.native_origin,ticks);
        }
        assert_eq!(exact.constitution(),finite.constitution());
        assert_eq!(exact.resident().carried(),finite.resident().carried());
        assert_eq!(exact.participating_world().unwrap().state(),finite.participating_world().unwrap().state());
        assert!(exact.participating_world().unwrap().is_available()&&finite.participating_world().unwrap().is_available());
    }
    assert!(world_carried,"the later actual station return consumes a nonzero opening World term");
    assert!(receiving_moved,"the actual direct receiving covector changes raw R");
}

#[test]
fn coupled_station_extent_refusal_keeps_one_completed_blind_future_and_later_comparison() {
    use holonics::hnn::physical::contact::ContactObservation;
    let (field,theta,packet,record)=fixture();let chart=packet.part(0..0).unwrap();let receiver=&field.receivers()[0];
    let (mut observed,ticks,_)=seed(&field,theta.clone(),&chart,record.clone());
    let (mut blind,_,_)=seed(&field,theta,&chart,record);
    let (budget,response_budget)=coupled_station_allowance(&field,observed.constitution(),ticks);
    for medium in [&mut observed,&mut blind] {
        let (world,_)=world_and_keys(&field,&chart,ticks);medium.bind_recorded_world(world,1).unwrap();
        medium.begin_recorded_world_contact_translation_scope(budget).unwrap();
        medium.declare_finite_contact_error_box(rat(1,65536),integer(1<<16)).unwrap();
    }
    let wave=MatchedWave::new(integer(2),field.step().clone(),(0..ticks).map(|t|rat(t as i64+1,7)).collect()).unwrap();
    // Two FIXED complete Words carry the actual pressure through the contact and
    // into the World; the refused observer is the third actual Word, as in the
    // independently validated three-Word future control. No J/E/Xi reset or seed.
    for warm in 0..2 {
        let drive=if warm==0 {RecordedDrive::Supplied {wave:wave.clone(),from:0}} else {RecordedDrive::FreeTermination};
        let a=observed.receive_recorded_coupled_world_blind(&chart,receiver,drive.clone()).unwrap();
        let b=blind.receive_recorded_coupled_world_blind(&chart,receiver,drive).unwrap();
        assert_eq!(a.carry,b.carry);assert_eq!(a.recording,b.recording);
        assert_eq!(a.world_columns,b.world_columns);assert_eq!(a.world_column_radii,b.world_column_radii);
        assert_eq!(a.variation.words,warm+1);
    }
    let before=observed.constitution().clone();
    let a=observed.communicate_recorded_coupled_world(&chart,receiver,RecordedDrive::FreeTermination,
        holonics::hnn::word::variation::gain::StationResponseBudget {ratios:response_budget.ratios-1,..response_budget},
        |_|panic!("a refused observer supplies no comparison callback")).unwrap();
    let b=blind.receive_recorded_coupled_world_blind(&chart,receiver,RecordedDrive::FreeTermination).unwrap();
    assert!(matches!(a.station_response,Err(holonics::hnn::HnnError::Unadmitted {reason:
        "the coupled station matrices exceed their declared complete native and World extent"})));
    assert!(a.comparison.unwrap().is_none()&&a.publication.unwrap().is_none());
    assert_eq!(a.blind.carry,b.carry);assert_eq!(a.blind.recording,b.recording);assert_eq!(a.blind.boundary_carry,b.boundary_carry);
    assert_eq!(a.blind.world_columns,b.world_columns);assert_eq!(a.blind.world_column_radii,b.world_column_radii);
    assert_eq!(a.blind.variation.words,3);assert_eq!(a.blind.carry.ticks,4*ticks);
    assert_eq!(observed.constitution(),&before);assert_eq!(observed.constitution(),blind.constitution());
    assert_eq!(observed.resident().held_contact_variation().unwrap().columns(),blind.resident().held_contact_variation().unwrap().columns());
    assert_eq!(observed.resident().held_contact_variation().unwrap().column_radii(),blind.resident().held_contact_variation().unwrap().column_radii());
    assert!(a.blind.world_column_radii.iter().flatten().any(|e|!e.is_zero()));
    let target=DrivenEntrance::found(&field,1,BoundaryIncidence::declared(vec![0,1]).unwrap()).unwrap()
        .admit(&field,&[vec![1,0]]).unwrap().remove(0);
    let later=observed.communicate_recorded_coupled_world(&chart,receiver,RecordedDrive::FreeTermination,response_budget,
        |_|Some(ContactObservation {observed:target,compared:vec![true;receiver.aperture]})).unwrap();
    assert!(later.station_response.is_ok());assert!(later.comparison.unwrap().is_some());
    assert_eq!(later.blind.variation.words,4);assert_eq!(later.blind.carry.ticks,5*ticks);
    assert!(observed.participating_world().unwrap().is_available());
}


/// The bound is declared from a complete independent blind reading of this SAME
/// fixed three-Word workload. It admits native J/E/Xi and the actual operator;
/// the independently sufficient observer allowance cannot replace that shared bound.
#[test]
fn coupled_station_shared_bits_refusal_releases_only_observer_and_acknowledges_one_passage() {
    let (field,theta,packet,record)=fixture();let chart=packet.part(0..0).unwrap();let receiver=&field.receivers()[0];
    let (mut priced,ticks,_)=seed(&field,theta.clone(),&chart,record.clone());
    let (budget,response_budget)=coupled_station_allowance(&field,priced.constitution(),ticks);
    let (world,_)=world_and_keys(&field,&chart,ticks);priced.bind_recorded_world(world,1).unwrap();
    priced.begin_recorded_world_contact_translation_scope(budget).unwrap();
    priced.declare_finite_contact_error_box(rat(1,65536),integer(1<<16)).unwrap();
    let wave=MatchedWave::new(integer(2),field.step().clone(),(0..ticks).map(|t|rat(t as i64+1,7)).collect()).unwrap();
    let mut shared_bits=0;
    for passage in 0..3 {
        let drive=if passage==0 {RecordedDrive::Supplied {wave:wave.clone(),from:0}} else {RecordedDrive::FreeTermination};
        let read=priced.receive_recorded_coupled_world_blind(&chart,receiver,drive).unwrap();
        shared_bits=shared_bits.max(read.variation.retained_bits.checked_add(read.variation.operator_cache_bits_peak).unwrap());
    }
    assert!(shared_bits<budget.bits);
    for warm_words in [0,2] {
        let (mut observed,_,_)=seed(&field,theta.clone(),&chart,record.clone());
        let (mut blind,_,_)=seed(&field,theta.clone(),&chart,record.clone());
        for medium in [&mut observed,&mut blind] {
            let (world,_)=world_and_keys(&field,&chart,ticks);medium.bind_recorded_world(world,1).unwrap();
            medium.begin_recorded_world_contact_translation_scope(VariationBudget {bits:shared_bits,..budget}).unwrap();
            medium.declare_finite_contact_error_box(rat(1,65536),integer(1<<16)).unwrap();
        }
        for warm in 0..warm_words {
            let drive=if warm==0 {RecordedDrive::Supplied {wave:wave.clone(),from:0}} else {RecordedDrive::FreeTermination};
            let a=observed.receive_recorded_coupled_world_blind(&chart,receiver,drive.clone()).unwrap();
            let b=blind.receive_recorded_coupled_world_blind(&chart,receiver,drive).unwrap();
            assert_eq!(a.carry,b.carry);assert_eq!(a.world_columns,b.world_columns);assert_eq!(a.world_column_radii,b.world_column_radii);
        }
        let drive=if warm_words==0 {RecordedDrive::Supplied {wave:wave.clone(),from:0}} else {RecordedDrive::FreeTermination};
        let material=observed.constitution().clone();
        let a=observed.communicate_recorded_coupled_world(&chart,receiver,drive.clone(),response_budget,
            |_|panic!("shared-bit observer refusal must not issue a comparison callback")).unwrap();
        let b=blind.receive_recorded_coupled_world_blind(&chart,receiver,drive).unwrap();
        let reason=match &a.station_response {Err(holonics::hnn::HnnError::Unadmitted {reason})=>*reason,
            other=>panic!("expected optional shared-bit refusal, got {other:?}")};
        assert_eq!(reason,"the coupled observer workspace exceeds the shared held exact-bit budget",
            "this workload-derived boundary admits the opening and refuses only after actual optional work");
        eprintln!("shared_bits warm_words={warm_words} bound={shared_bits} reason={reason} observer_attempts={} blind_attempts={}",
            a.blind.variation.column_ticks,b.variation.column_ticks);
        assert!(a.blind.variation.column_ticks>b.variation.column_ticks,
            "the observer's actual attempted applications remain charged after its population is released");
        assert!(a.comparison.unwrap().is_none()&&a.publication.unwrap().is_none());
        assert_eq!(a.blind.carry,b.carry);assert_eq!(a.blind.recording,b.recording);assert_eq!(a.blind.boundary_carry,b.boundary_carry);
        assert_eq!(a.blind.source_returns,b.source_returns);assert_eq!(a.blind.reads,b.reads);
        assert_eq!(a.blind.world_columns,b.world_columns);assert_eq!(a.blind.world_column_radii,b.world_column_radii);
        assert_eq!(observed.resident().held_contact_variation().unwrap().columns(),blind.resident().held_contact_variation().unwrap().columns());
        assert_eq!(observed.resident().held_contact_variation().unwrap().column_radii(),blind.resident().held_contact_variation().unwrap().column_radii());
        assert_eq!(observed.participating_world().unwrap().state(),blind.participating_world().unwrap().state());
        assert!(observed.participating_world().unwrap().is_available());assert_eq!(observed.constitution(),&material);
        assert_eq!(a.blind.carry.ticks,(warm_words+2)*ticks);
        if warm_words==2 {assert!(a.blind.world_column_radii.iter().flatten().any(|e|!e.is_zero()));}
    }
}
