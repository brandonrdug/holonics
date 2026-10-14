//! A resident physical section of the SAME admitted native Word.
//!
//! [agent-inferred] A numerical packet is not comparison authority. The minter retains the
//! common pre-execution issuance; the importer checks that witness, the complete opening,
//! actual codecs, clocks and work before its sole native successor write. Internal ticks need
//! no host record. The last crossing and folded receipts are actual section outputs, never a
//! reconstructed per-hop history. Resident acknowledgement remains at the physical publisher.

use super::*;
use super::kept::Kept;
use super::variation::{ConditionalColumnImage, SectionColumnPanel};

fn refuse<T>(reason: &'static str) -> Result<T, HnnError> {
    Err(HnnError::Unadmitted { reason })
}

/// Every present primal split/solve fibre, in the native ordered partition. These are raw
/// coordinates; contact solve/u/w decoders are h/hG/G, not a common state mesh.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SectionRemainders {
    pub anchors: Vec<Vec<Rat>>,
    pub storage: Vec<Vec<Rat>>,
    pub element_drive: Vec<Vec<Rat>>,
    pub solves: Vec<Vec<Rat>>,
    pub solves_continuing: bool,
    pub arrivals: Vec<[Vec<Rat>; 2]>,
    pub states: Vec<[Vec<Rat>; 2]>,
}

impl SectionRemainders {
    fn of(c: &Carried) -> Self {
        Self { anchors:c.anchors.clone(), storage:c.storage.clone(),
            element_drive:c.element_drive.clone(), solves:c.solves.clone(),
            solves_continuing:c.solves_continuing, arrivals:c.arrivals.clone(), states:c.states.clone() }
    }
    fn carried(&self) -> Carried {
        Carried { anchors:self.anchors.clone(), storage:self.storage.clone(),
            element_drive:self.element_drive.clone(), solves:self.solves.clone(),
            solves_continuing:self.solves_continuing, arrivals:self.arrivals.clone(), states:self.states.clone() }
    }
    fn values(&self) -> impl Iterator<Item=&Rat> {
        self.anchors.iter().chain(&self.storage).chain(&self.element_drive).chain(&self.solves)
            .flatten().chain(self.arrivals.iter().flatten().flatten())
            .chain(self.states.iter().flatten().flatten())
    }
    fn fits(&self, packet: &PhysicalSectionPacket<'_>) -> bool {
        let before=&packet.remainders;
        let vectors=|a:&[Vec<Rat>],b:&[Vec<Rat>]| a.len()==b.len()
            && a.iter().zip(b).all(|(a,b)|a.len()==b.len());
        let pairs=|a:&[[Vec<Rat>;2]],b:&[[Vec<Rat>;2]]| a.len()==b.len()
            && a.iter().zip(b).all(|(a,b)|vectors(a,b));
        if !vectors(&self.anchors,&before.anchors) || !vectors(&self.storage,&before.storage)
            || !vectors(&self.element_drive,&before.element_drive) || !vectors(&self.solves,&before.solves)
            || !pairs(&self.arrivals,&before.arrivals) || !pairs(&self.states,&before.states)
            || self.solves_continuing!=before.solves_continuing { return false; }
        let in_cell=|xs:&[Rat],scale:&Rat| match packet.operands.lattice() {
            Some(l) => { let half=l.transient().unit()*scale/integer(2);
                xs.iter().all(|x|x>=&(-&half)&&x<&half) },
            None => xs.iter().all(Zero::is_zero),
        };
        let one=integer(1);
        self.anchors.iter().chain(&self.storage).chain(&self.element_drive)
            .all(|v|in_cell(v,&one))
            && self.arrivals.iter().flatten().all(|v|in_cell(v,&one))
            && self.solves.iter().zip(&self.states).zip(packet.operands.contacts())
                .all(|((solve,[u,w]),c)| { let [s,us,ws]=c.wave_scales(packet.operands.step());
                    in_cell(solve,&s)&&in_cell(u,&us)&&in_cell(w,&ws) })
    }
}

/// Actual supplied amplitudes enter once. Free termination remains a distinct connected law.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SectionDrive { Supplied(Vec<Rat>), FreeTermination }
impl SectionDrive {
    pub fn kind(&self) -> RecordingInputKind { match self {
        Self::Supplied(_) => RecordingInputKind::SuppliedPressure,
        Self::FreeTermination => RecordingInputKind::FreeTermination } }
}

/// The circulation's complete count and additive receipt, with its actual last boundary.
/// No earlier amplitude, absorbed wave or reflected wave is fabricated on import.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SectionCirculation {
    pub count: usize,
    pub first_tick: usize,
    pub kind: RecordingInputKind,
    pub incident_energy: Rat,
    pub absorbed_energy: Rat,
    pub reflected_energy: Rat,
    pub work: Rat,
    pub port: Rat,
    pub last: RecordedTick,
}
impl SectionCirculation {
    pub fn closes(&self) -> bool {
        self.count>0 && self.first_tick.checked_add(self.count-1)==Some(self.last.tick)
            && self.last.kind==self.kind && self.last.closes()
            && self.incident_energy>=Rat::zero() && self.absorbed_energy>=Rat::zero()
            && self.reflected_energy>=Rat::zero()
            && self.work==&self.incident_energy-&self.absorbed_energy
            && self.port==&self.incident_energy-&self.reflected_energy
            && (self.kind!=RecordingInputKind::FreeTermination || self.incident_energy.is_zero())
    }
}

/// The last actual full tick's crossing. It is a selected boundary, not a reverse-sweep tape.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SectionLastCrossing {
    pub before: EndChange,
    pub anchors: Vec<Vec<Rat>>,
    pub element_midpoints: Vec<Vec<Rat>>,
    pub element_contrasts: Vec<Vec<Rat>>,
    pub contact_midpoints: Vec<Vec<Rat>>,
}

/// A complete numerical result. A backend binds it to the borrowed packet via `image`.
pub struct PhysicalSectionOutput {
    pub end: EndChange,
    pub remainders: SectionRemainders,
    pub resonators: Vec<Option<Resonance>>,
    pub last_crossing: SectionLastCrossing,
    pub last_partings: Vec<Option<BreakReceipt>>,
    pub balance: TickBalance,
    pub field_balance: FieldBalance,
    pub circulation: SectionCirculation,
    pub columns: ConditionalColumnImage,
    /// Complete attempted setup/phase basis work; admitted beside column-tick work.
    pub peak_bits: u64,
}

/// Native identity is private. Numerical equality with another opening cannot substitute for it.
pub struct PhysicalSectionImage {
    witness: StationExecutionWitness,
    pub output: PhysicalSectionOutput,
}

/// The source-bound native owner mints this only from an unrun admitted recording.
/// Coefficients and present fibres are immutable; future forcing comes from resident primal motion.
pub struct PhysicalSectionPacket<'a> {
    field: &'a Field,
    operands: Operands,
    source: Arc<SourceMoment>,
    producing: crate::hnn::constitution::Constitution,
    current: Current,
    opening: EndChange,
    remainders: SectionRemainders,
    resonators: Vec<Option<Resonance>>,
    recording: RecordingCarry,
    opened_at: usize,
    ticks: usize,
    drive: SectionDrive,
    panel: SectionColumnPanel,
    witness: StationExecutionWitness,
}
impl PhysicalSectionPacket<'_> {
    pub fn field(&self)->&Field { self.field }
    pub fn operands(&self)->&Operands { &self.operands }
    pub fn source(&self)->&SourceMoment { &self.source }
    pub fn producing(&self)->&crate::hnn::constitution::Constitution { &self.producing }
    pub fn current(&self)->&Current { &self.current }
    pub fn opening(&self)->&EndChange { &self.opening }
    pub fn remainders(&self)->&SectionRemainders { &self.remainders }
    pub fn resonators(&self)->&[Option<Resonance>] { &self.resonators }
    pub fn recording(&self)->&RecordingCarry { &self.recording }
    pub fn opened_at(&self)->usize { self.opened_at }
    pub fn ticks(&self)->usize { self.ticks }
    pub fn drive(&self)->&SectionDrive { &self.drive }
    pub fn panel(&self)->&SectionColumnPanel { &self.panel }
    pub fn image(&self, output:PhysicalSectionOutput)->PhysicalSectionImage {
        PhysicalSectionImage { witness:self.witness.clone(), output }
    }
    pub(crate) fn mint<'a>(word:&mut Word<'a>,ticks:usize,phases:&ReceivingPhases,
        input:Option<(&crate::hnn::wave::MatchedWave,usize)>,panel:SectionColumnPanel)
        ->Result<PhysicalSectionPacket<'a>,HnnError> {
        if ticks==0 || ticks!=phases.junction_steps() || word.ticks()!=0 || word.ended
            || word.execution.is_some() || word.ring_run.is_some() || !word.source_returns.is_empty()
            || word.clock.ticks()!=BigUint::from(word.opened_at) {
            return refuse("a resident section binds its actual unrun complete native recording declaration");
        }
        let recording=word.recording_carry()?;
        let drive=match input {
            Some((wave,from)) => {
                let end=from.checked_add(ticks).ok_or(HnnError::CountOverflow)?;
                if end>wave.samples().len() || wave.hop()!=word.operands.step()
                    || wave.admittance()!=recording.operands().admittance()
                    || word.recording_input_kind()!=Some(RecordingInputKind::SuppliedPressure) {
                    return refuse("a resident supplied section retains its actual recording frame and full amplitudes");
                }
                SectionDrive::Supplied(wave.samples()[from..end].to_vec())
            },
            None => { word.declare_recorded_free_termination()?; SectionDrive::FreeTermination },
        };
        let (producing,current,source,_)=word.native_source.as_ref().ok_or(HnnError::Unadmitted {
            reason:"a resident physical section requires the actual native source producer" })?;
        let (producing,current,source)=(producing.clone(),current.clone(),source.clone());
        let opening=word.change()?;
        let remainders=SectionRemainders::of(&word.carried);
        let resonators=word.resonators.clone();
        // The source-owned opener checks the actual canonical point and native source/recording.
        word.recorded_source_operand()?;
        let witness=word.issue_station_execution(phases)?;
        Ok(PhysicalSectionPacket { field:word.field,operands:word.operands.clone(),source,
            producing,current,opening,remainders,resonators,recording,opened_at:word.opened_at,
            ticks,drive,panel,witness })
    }

    pub(crate) fn import(&self,word:&mut Word<'_>,image:PhysicalSectionImage)->Result<(),HnnError> {
        if word.ticks()!=0 || word.ended || word.opened_at!=self.opened_at
            || word.field!=self.field || word.operands!=self.operands || word.change()?!=self.opening
            || SectionRemainders::of(&word.carried)!=self.remainders || word.resonators!=self.resonators
            || word.recording_carry()?!=self.recording
            || !image.witness.witnesses(word.execution.as_ref().ok_or(HnnError::Unadmitted {
                reason:"the actual resident section retains its common execution issuance" })?)
            || !self.witness.witnesses(word.execution.as_ref().expect("checked issuance")) {
            return refuse("a resident section imports only into its own unchanged issued native opening");
        }
        let o=&image.output;
        let end_tick=self.opened_at.checked_add(self.ticks).ok_or(HnnError::CountOverflow)?;
        let mut shape=EndChange::rest(self.field,&self.operands);
        shape.resonator_phases=self.operands.resonators().iter()
            .map(|r|r.as_ref().map(|r|r.phase_at(end_tick-1))).collect();
        let mut before_shape=shape.clone();
        before_shape.resonator_phases=self.operands.resonators().iter()
            .map(|r|r.as_ref().map(|r|r.phase_at((end_tick-1).saturating_sub(1)))).collect();
        if !same_shape(&shape,&o.end) || !same_shape(&before_shape,&o.last_crossing.before)
            || !o.remainders.fits(self) || o.resonators.len()!=self.resonators.len()
            || o.last_partings.len()!=self.operands.contacts().len()
            || !vectors_fit(&o.last_crossing.anchors,&shape.storage)
            || !vectors_fit(&o.last_crossing.element_midpoints,&shape.storage)
            || !vectors_fit(&o.last_crossing.element_contrasts,&shape.storage)
            || !vectors_fit(&o.last_crossing.contact_midpoints,
                &shape.states.iter().map(|[_,w]|w.clone()).collect::<Vec<_>>())
            || o.circulation.count!=self.ticks || o.circulation.first_tick!=self.opened_at
            || o.circulation.kind!=self.drive.kind() || !o.circulation.closes()
            || o.circulation.last.ring!=self.recording.ring()
            || o.circulation.last.coordinate!=self.recording.coordinate()
            || o.circulation.last.absorbed.len()!=shape.storage[self.recording.ring()].len()
            || o.circulation.last.reflected.len()!=shape.storage[self.recording.ring()].len() {
            return refuse("a resident section preserves full native shape, phases, codecs and circulation counts");
        }
        let h=self.operands.step(); let y=self.recording.operands().admittance();
        let incident=match &self.drive { SectionDrive::Supplied(xs)=>xs.iter()
            .map(|a|h*y*a*a/integer(4)).sum(),SectionDrive::FreeTermination=>Rat::zero() };
        let last_a=match &self.drive { SectionDrive::Supplied(xs)=>xs.last().expect("positive extent").clone(),
            SectionDrive::FreeTermination=>Rat::zero() };
        if o.circulation.incident_energy!=incident || o.circulation.last.incident!=last_a
            || o.circulation.last.incident_energy!=h*y*&last_a*&last_a/integer(4)
            || o.circulation.last.absorbed_energy!=h*y*dot(&o.circulation.last.absorbed,&o.circulation.last.absorbed)/integer(4)
            || o.circulation.last.reflected_energy!=h*y*dot(&o.circulation.last.reflected,&o.circulation.last.reflected)/integer(4)
            || !o.balance.closes() || !o.field_balance.closes() || !o.balance.boundary.is_zero()
            || !o.field_balance.boundary.is_zero()
            || o.balance.before!=global_power(&self.operands,&self.opening.storage,&self.opening.arrivals,&self.opening.states)?
            || o.balance.after!=global_power(&self.operands,&o.end.storage,&o.end.arrivals,&o.end.states)?
            || o.balance.before!=o.field_balance.before || o.balance.after!=o.field_balance.after
            || o.balance.residual!=o.field_balance.residual() || o.balance.bound!=o.field_balance.bound {
            return refuse("the actual resident section closes native power and its unsplit recorded circulation");
        }
        for (g,((prior,next),ops)) in self.resonators.iter().zip(&o.resonators)
            .zip(self.operands.resonators()).enumerate() {
            match (prior,next,ops) {
                (None,None,None)=>{},
                (Some(prior),Some(next),Some(ops)) => {
                    if next.open!=prior.open || next.steps.len()!=self.ticks
                        || next.steps.stored()!=1 || next.steps.is_whole()
                        || o.end.resonators[g].as_ref()!=Some(&next.state)
                        || next.remainders.rate.len()!=ops.width()
                        || next.remainders.state.iter().any(|r|r.len()!=ops.width())
                        || !ResonatorBalance::of(g,next).closes() {
                        return refuse("a resident loaded ring retains its actual state, complete folded work and remainder partition");
                    }
                }, _=>return refuse("a resident section neither adds nor removes loaded native rings"),
            }
        }
        // All checks precede the native write. The caller holds the backend transaction through
        // source/canonical/J publication; any later refusal invalidates that provisional future.
        let PhysicalSectionOutput { end,remainders,resonators,last_crossing,last_partings,balance,
            field_balance,circulation,columns:_,peak_bits }=image.output;
        word.storage=end.storage;word.arrivals=end.arrivals;word.states=end.states;
        word.carried=remainders.carried();word.resonators=resonators;
        word.clock.advance(&BigUint::from(self.ticks));
        word.passage=Kept::Folded {count:self.ticks,fold:Some(Passage {
            storage:last_crossing.before.storage,arrivals:last_crossing.before.arrivals,
            states:last_crossing.before.states,anchors:last_crossing.anchors,
            midpoints:last_crossing.element_midpoints,contrasts:last_crossing.element_contrasts,
            rates:last_crossing.contact_midpoints })};
        word.settled=Some(balance.after.clone());
        word.balances=Kept::Folded {count:self.ticks,fold:Some(balance)};
        word.fields=Kept::Folded {count:self.ticks,fold:Some(field_balance)};
        word.partings=Kept::Folded {count:self.ticks,fold:Some(last_partings)};
        let record=word.recording.as_mut().expect("minted recording");
        record.section=Some(circulation);record.staged=None;
        word.peak_bits=word.peak_bits.max(peak_bits).max(word.state_bits());
        Ok(())
    }
}

fn vectors_fit(a:&[Vec<Rat>],b:&[Vec<Rat>])->bool {
    a.len()==b.len() && a.iter().zip(b).all(|(a,b)|a.len()==b.len())
}
fn same_shape(a:&EndChange,b:&EndChange)->bool {
    vectors_fit(&a.storage,&b.storage) && a.arrivals.len()==b.arrivals.len()
        && a.arrivals.iter().zip(&b.arrivals).all(|(a,b)|vectors_fit(a,b))
        && a.states.len()==b.states.len() && a.states.iter().zip(&b.states).all(|(a,b)|vectors_fit(a,b))
        && a.resonator_phases==b.resonator_phases && a.resonators.len()==b.resonators.len()
        && a.resonators.iter().zip(&b.resonators).all(|(a,b)|match (a,b) {
            (None,None)=>true,(Some(a),Some(b))=>vectors_fit(a,b),_=>false })
}
