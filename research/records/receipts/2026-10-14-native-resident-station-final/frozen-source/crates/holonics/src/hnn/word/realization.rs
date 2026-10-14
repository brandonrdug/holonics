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
#[derive(Clone, Debug, PartialEq, Eq)]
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
impl PhysicalSectionOutput {
    pub fn stored_bits(&self)->Result<u64,HnnError> {
        let mut bits=point_bits(&self.end)?.checked_add(point_bits(&self.last_crossing.before)?)
            .ok_or(HnnError::CountOverflow)?;
        for xs in [&self.last_crossing.anchors,&self.last_crossing.element_midpoints,
            &self.last_crossing.element_contrasts,&self.last_crossing.contact_midpoints,
            &self.columns.centers,&self.columns.radii] { add_values(&mut bits,xs.iter().flatten())?; }
        add_values(&mut bits,self.remainders.values())?;
        add_resonators(&mut bits,&self.resonators)?;
        add_values(&mut bits,[&self.balance.before,&self.balance.after,&self.balance.dissipation,
            &self.balance.resist,&self.balance.contrast,&self.balance.loaded_port,
            &self.balance.loaded_split,&self.balance.boundary,&self.balance.residual,&self.balance.bound])?;
        let f=&self.field_balance;
        add_values(&mut bits,[&f.before,&f.after,&f.dissipation,&f.resist,&f.contrast,&f.junction,
            &f.element_chart,&f.element_split,&f.transit_chart,&f.transit_split,&f.resonator_before,
            &f.resonator_after,&f.pump,&f.port,&f.resonator_dissipation,&f.resonator_integration,
            &f.resonator_chart,&f.resonator_split,&f.loaded_port,&f.loaded_split,&f.boundary,
            &f.interconnection,&f.bound,&f.resonator_bound])?;
        let c=&self.circulation;let t=&c.last;
        add_values(&mut bits,[&c.incident_energy,&c.absorbed_energy,&c.reflected_energy,&c.work,&c.port,
            &t.incident,&t.incident_energy,&t.absorbed_energy,&t.reflected_energy,&t.work,&t.port])?;
        add_values(&mut bits,t.absorbed.iter().chain(&t.reflected))?;
        add_count(&mut bits,c.count)?;add_count(&mut bits,c.first_tick)?;add_count(&mut bits,t.tick)?;
        // Break receipts remain native transient outputs; this first blind section refuses
        // nonempty break laws rather than omitting their numerical resource/lineage effects.
        if self.last_partings.iter().any(Option::is_some) {
            return refuse("resident blind sections do not yet lower contact break receipts");
        }
        add_count(&mut bits,self.last_partings.len())?;
        Ok(bits)
    }
}

/// Native identity is private. Numerical equality with another opening cannot substitute for it.
pub struct PhysicalSectionImage {
    witness: StationExecutionWitness,
    pub output: PhysicalSectionOutput,
}

/// A selected station boundary and complete successor under the SAME common issuance.
/// Only the packet can bind the numerical samples to its before-execution witness.
pub struct PhysicalStationSectionImage {
    image: PhysicalSectionImage,
    samples: super::variation::gain::StationSectionSamples,
}
impl PhysicalStationSectionImage {
    pub fn output(&self)->&PhysicalSectionOutput { &self.image.output }
    pub fn samples(&self)->&super::variation::gain::StationSectionSamples { &self.samples }
    pub(crate) fn into_parts(self) -> (PhysicalSectionImage,super::variation::gain::StationSectionSamples) {
        (self.image,self.samples)
    }
}

/// Equality-only identity for a backend's prepared numerical section. Construction stays
/// with the actual packet, and equality is the EXISTING common issuance's witness equality.
/// This neither issues another occurrence nor grants image/import/publication authority.
#[derive(Clone, PartialEq, Eq)]
pub struct PhysicalSectionPreparationKey {
    witness: StationExecutionWitness,
}
impl std::fmt::Debug for PhysicalSectionPreparationKey {
    fn fmt(&self,f:&mut std::fmt::Formatter<'_>)->std::fmt::Result {
        f.debug_struct("PhysicalSectionPreparationKey").finish_non_exhaustive()
    }
}
impl PhysicalSectionPreparationKey {
    /// A numerical preparation may execute only for the very packet that supplied its key.
    /// Equal sources, operands, openings and clocks from another issuance do not match.
    pub fn matches(&self, packet: &PhysicalSectionPacket<'_>) -> bool {
        self.witness == packet.witness
    }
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
    station_plan: Option<super::variation::gain::StationSectionPlan>,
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
    pub fn station_plan(&self)->Option<&super::variation::gain::StationSectionPlan> { self.station_plan.as_ref() }
    pub(crate) fn declare_station_plan(&mut self,plan:super::variation::gain::StationSectionPlan)->Result<(),HnnError> {
        if self.station_plan.is_some() || !plan.matches(self) {
            return refuse("a station declaration belongs to this actual unrun native section");
        }
        self.station_plan=Some(plan);Ok(())
    }
    pub(crate) fn execution_witness(&self)->StationExecutionWitness { self.witness.clone() }
    /// Identify this immutable packet's existing issuance without cloning its descriptor
    /// or exposing a scalar/pointer stamp. Backends retain this beside prepared workspace.
    pub fn preparation_key(&self) -> PhysicalSectionPreparationKey {
        PhysicalSectionPreparationKey { witness: self.witness.clone() }
    }
    pub fn stored_bits(&self)->Result<u64,HnnError> {
        let mut bits=self.panel.stored_bits()?.checked_add(self.producing.exact_bits())
            .and_then(|b|b.checked_add(self.source.dense_bits())).ok_or(HnnError::CountOverflow)?;
        if let Some(plan)=&self.station_plan {
            bits=bits.checked_add(plan.stored_bits()?).ok_or(HnnError::CountOverflow)?;
        }
        // Actual operands/recording descriptor, plus the common issuance's duplicate opening.
        let ops=super::variation::section_operand_bits(&self.operands)?;
        bits=bits.checked_add(ops.checked_mul(2).ok_or(HnnError::CountOverflow)?)
            .ok_or(HnnError::CountOverflow)?;
        let mut point=point_bits(&self.opening)?;
        add_values(&mut point,self.remainders.values())?;add_resonators(&mut point,&self.resonators)?;
        add_values(&mut point,self.recording.state().into_iter().flatten())?;
        add_values(&mut point,self.recording.remainders().all())?;
        bits=bits.checked_add(point.checked_mul(2).ok_or(HnnError::CountOverflow)?)
            .ok_or(HnnError::CountOverflow)?;
        for x in self.current.lift() { bits=bits.checked_add(x.bits()+1).ok_or(HnnError::CountOverflow)?; }
        if let SectionDrive::Supplied(xs)=&self.drive {
            // The actual Word keeps one transient declared-input binding through comparison.
            add_values(&mut bits,xs.iter().chain(xs.iter()))?;
        }
        add_count(&mut bits,self.opened_at)?;add_count(&mut bits,self.ticks)?;
        Ok(bits)
    }
    pub fn image(&self, output:PhysicalSectionOutput)->PhysicalSectionImage {
        PhysicalSectionImage { witness:self.witness.clone(), output }
    }
    pub fn station_image(&self,output:PhysicalSectionOutput,
        samples:super::variation::gain::StationSectionSamples)->Result<PhysicalStationSectionImage,HnnError> {
        let plan=self.station_plan.as_ref().ok_or(HnnError::Unadmitted {
            reason:"a numerical station image belongs to an actual declared station section" })?;
        plan.validate_output(self,&samples,&output)?;
        Ok(PhysicalStationSectionImage {image:self.image(output),samples})
    }
    /// An explicitly selected SAME-law host section reference, for controls and a declared
    /// host implementation. Device failures never call this. No imported result is verified
    /// by replaying this reference; parity fixtures compare independent executions.
    pub fn reference_image(&self)->Result<PhysicalSectionImage,HnnError> {
        if self.station_plan.is_some() {
            return refuse("a station section executes its selected incoming carriers in the same reference pass");
        }
        Ok(self.reference_output()?.0)
    }
    /// Explicit one-pass host control of actual station sampling. No production refusal
    /// invokes this reference; no imported station carrier is verified by replay.
    pub fn reference_station_image(&self)->Result<PhysicalStationSectionImage,HnnError> {
        if self.station_plan.is_none() {
            return refuse("a reference station pass has an actual before-motion declaration");
        }
        let (image,samples)=self.reference_output()?;
        self.station_image(image.output,samples.ok_or(HnnError::CountOverflow)?)
    }
    fn reference_output(&self)->Result<(PhysicalSectionImage,Option<super::variation::gain::StationSectionSamples>),HnnError> {
        let mut word=Word::on_change(self.field,self.operands.clone(),self.opening.clone(),self.opened_at)?;
        word.carried=self.remainders.carried();word.resonators=self.resonators.clone();
        word.native_source=Some((self.producing.clone(),self.current.clone(),self.source.clone(),
            self.opening.support(self.field)));
        word.recording=Some(recording::Recording { ring:self.recording.ring(),
            coordinate:self.recording.coordinate(),lattice:self.recording.lattice(),kind:self.drive.kind(),
            staged:None,ticks:Vec::new(),section:None,section_input:None,broken:false });
        // The explicit reference retains its bounded local recording; every other additive
        // receipt is folded as it is executed. No earlier Word lives in the native future.
        word.passage=Kept::folded();word.balances=Kept::folded();word.fields=Kept::folded();
        word.partings=Kept::folded();
        for r in word.resonators.iter_mut().flatten() { r.steps=Kept::folded(); }
        let input=match &self.drive { SectionDrive::Supplied(xs)=>Some(crate::hnn::wave::MatchedWave::new(
            self.recording.operands().admittance().clone(),self.operands.step().clone(),xs.clone())?),
            SectionDrive::FreeTermination=>None };
        let mut samples=self.station_plan.as_ref().map(|plan|plan.empty_samples());
        let (columns,last_loaded)=if let Some(plan)=&self.station_plan {
            self.panel.reference_run_observed(&mut word,self.ticks,input.as_ref(),Some(plan),samples.as_mut())?
        } else { self.panel.reference_run(&mut word,self.ticks,input.as_ref())? };
        let ticks=word.recorded_ticks()?;
        let last=ticks.last().ok_or(HnnError::CountOverflow)?.clone();
        let circulation=SectionCirculation { count:ticks.len(),first_tick:self.opened_at,kind:self.drive.kind(),
            incident_energy:ticks.iter().map(|t|&t.incident_energy).sum(),
            absorbed_energy:ticks.iter().map(|t|&t.absorbed_energy).sum(),
            reflected_energy:ticks.iter().map(|t|&t.reflected_energy).sum(),
            work:ticks.iter().map(|t|&t.work).sum(),port:ticks.iter().map(|t|&t.port).sum(),last };
        let p=word.passage.last().ok_or(HnnError::CountOverflow)?;
        let mut before=self.opening.clone();before.storage=p.storage.clone();
        before.arrivals=p.arrivals.clone();before.states=p.states.clone();
        before.resonators=last_loaded;
        before.resonator_phases=self.operands.resonators().iter()
            .map(|r|r.as_ref().map(|r|r.phase_at((self.opened_at+self.ticks-1).saturating_sub(1)))).collect();
        let last_crossing=SectionLastCrossing { before,anchors:p.anchors.clone(),
            element_midpoints:p.midpoints.clone(),element_contrasts:p.contrasts.clone(),
            contact_midpoints:p.rates.clone() };
        Ok((self.image(PhysicalSectionOutput { end:word.change()?,remainders:SectionRemainders::of(&word.carried),
            resonators:word.resonators.clone(),last_crossing,
            last_partings:word.partings.last().ok_or(HnnError::CountOverflow)?.clone(),
            balance:word.balances.reading().ok_or(HnnError::CountOverflow)?,
            field_balance:word.fields.reading().ok_or(HnnError::CountOverflow)?,
            circulation,columns,peak_bits:word.peak_bits }),samples))
    }
    pub(crate) fn mint<'a>(word:&mut Word<'a>,ticks:usize,phases:&ReceivingPhases,
        input:Option<(&crate::hnn::wave::MatchedWave,usize)>,panel:SectionColumnPanel)
        ->Result<PhysicalSectionPacket<'a>,HnnError> {
        if ticks==0 || ticks!=phases.junction_steps() || word.ticks()!=0 || word.ended
            || word.execution.is_some() || word.ring_run.is_some() || !word.source_returns.is_empty()
            || word.operands.surfaces().iter().any(Option::is_some)
            || word.clock.ticks()!=BigUint::from(word.opened_at) {
            return refuse("a resident section binds its actual unrun complete native recording declaration without unsupported break laws");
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
            ticks,drive,panel,station_plan:None,witness })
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
        let on_mesh=|xs:&[Rat],scale:&Rat,lattice:Option<Lattice>| match lattice {
            Some(l)=>xs.iter().all(|x|(x/(l.unit()*scale)).is_integer()),None=>true };
        let wave_lattice=self.operands.lattice().map(|l|l.transient());
        let one=integer(1);
        if o.end.storage.iter().chain(o.end.arrivals.iter().flatten()).any(|v|!on_mesh(v,&one,wave_lattice))
            || o.end.states.iter().zip(self.operands.contacts()).any(|([u,w],c)| {
                let [_,us,ws]=c.wave_scales(self.operands.step());
                !on_mesh(u,&us,wave_lattice)||!on_mesh(w,&ws,wave_lattice) }) {
            return refuse("a resident primal point lies on its actual wave and decoder-scaled contact meshes");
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
            || !o.balance.closes() || !o.field_balance.closes()
            || o.balance.boundary!=o.circulation.work || o.field_balance.boundary!=o.circulation.work
            || o.balance.before!=global_power(&self.operands,&self.opening.storage,&self.opening.arrivals,&self.opening.states)?
            || o.balance.after!=global_power(&self.operands,&o.end.storage,&o.end.arrivals,&o.end.states)?
            || o.balance.before!=o.field_balance.before || o.balance.after!=o.field_balance.after
            || o.balance.dissipation!=o.field_balance.dissipation
            || o.balance.resist!=o.field_balance.resist || o.balance.contrast!=o.field_balance.contrast
            || o.balance.loaded_port!=o.field_balance.loaded_port
            || o.balance.loaded_split!=o.field_balance.loaded_split
            || &o.balance.residual+&o.balance.loaded_split!=o.field_balance.residual()
            || o.balance.bound!=o.field_balance.bound {
            return refuse("the actual resident section closes native power and its unsplit recorded circulation");
        }
        let mut opening_energy=Rat::zero();let mut end_energy=Rat::zero();
        let mut loaded_terms: [Rat;7]=std::array::from_fn(|_|Rat::zero());
        for (g,((prior,next),ops)) in self.resonators.iter().zip(&o.resonators)
            .zip(self.operands.resonators()).enumerate() {
            match (prior,next,ops) {
                (None,None,None)=>{},
                (Some(prior),Some(next),Some(ops)) => {
                    let last=next.steps.last().ok_or(HnnError::Unadmitted {
                        reason:"a resident loaded ring retains its actual last folded point" })?;
                    let rb=ResonatorBalance::of(g,next);
                    let energy=ops.material().energy(shape.resonator_phases[g].expect("loaded phase"),
                        &next.state[0],&next.state[1])?;
                    let lattice=if g==self.recording.ring() {self.recording.lattice()} else {wave_lattice};
                    let rho_fits=match lattice {
                        Some(l)=> {let half=l.unit()/integer(2);
                            next.remainders.all().all(|r|r>=&(-&half)&&r<&half)},
                        None=>next.remainders.all().all(Zero::is_zero),
                    };
                    if next.open!=prior.open || next.steps.len()!=self.ticks
                        || next.steps.stored()!=1 || next.steps.is_whole()
                        || o.end.resonators[g].as_ref()!=Some(&next.state)
                        || next.remainders.rate.len()!=ops.width()
                        || next.remainders.state.iter().any(|r|r.len()!=ops.width())
                        || next.state.iter().any(|xs|!on_mesh(xs,&one,lattice)) || !rho_fits
                        || rb.end!=energy || !rb.closes() {
                        return refuse("a resident loaded ring retains its actual state, complete folded work and remainder partition");
                    }
                    // The fold's state/rate/phase/drive/output/fibre are its LAST actual tick,
                    // while its before/work/bounds are the FIRST opening and additive totals.
                    // Bind those last coordinates to the retained point, not just equal energy.
                    if last.input.iter().chain(&last.state)
                        .chain([&last.drive,&last.right,&last.output,&last.rate])
                        .any(|xs|xs.len()!=ops.width())
                        || last.remainders.rate.len()!=ops.width()
                        || last.remainders.state.iter().any(|xs|xs.len()!=ops.width())
                        || last.state!=next.state || last.remainders!=next.remainders
                        || Some(last.phase)!=shape.resonator_phases[g]
                        || o.last_crossing.before.resonators[g].as_ref()!=Some(&last.input)
                        || last.before!=prior.open || last.after!=energy || !last.closes()
                        || last.output.iter().zip(&last.drive).zip(&last.rate)
                            .any(|((b,a),rate)|*b!=a-integer(2)/ops.admittance()*rate) {
                        return refuse("a resident loaded fold and its retained last point share exact state, fibre, phase and output coordinates");
                    }
                    if g==self.recording.ring()
                        && (last.drive!=self.recording.drive(&last_a)
                            || last.output!=o.circulation.last.reflected
                            || rb.port!=o.circulation.port) {
                        return refuse("the resident recording binds its actual last pressure, reflected output and folded port work");
                    }
                    for (sum,term) in loaded_terms.iter_mut().zip([
                        &rb.pump,&rb.port,&rb.dissipation,&rb.integration,&rb.chart,&rb.split,&rb.bound]) {
                        *sum+=term;
                    }
                    opening_energy+=&prior.open;end_energy+=energy;
                }, _=>return refuse("a resident section neither adds nor removes loaded native rings"),
            }
        }
        if o.field_balance.resonator_before!=opening_energy || o.field_balance.resonator_after!=end_energy {
            return refuse("the resident loaded work refers to the actual complete opening and end states");
        }
        let [pump,port,dissipation,integration,chart,split,bound]=loaded_terms;
        let field=&o.field_balance;
        if field.pump!=pump || field.port!=port || field.resonator_dissipation!=dissipation
            || field.resonator_integration!=integration || field.resonator_chart!=chart
            || field.resonator_split!=split || field.resonator_bound!=bound
            || field.loaded_port!=-&port || field.interconnection!=&field.loaded_port+&field.port {
            return refuse("the resident loaded work is the same folded work as its native field receipt");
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
        record.section=Some(circulation);record.section_input=Some(self.drive.clone());record.staged=None;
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

fn add_count(bits:&mut u64,n:usize)->Result<(),HnnError> {
    *bits=bits.checked_add(u64::from(usize::BITS-n.leading_zeros())+1).ok_or(HnnError::CountOverflow)?;
    Ok(())
}
fn add_values<'a>(bits:&mut u64,xs:impl IntoIterator<Item=&'a Rat>)->Result<(),HnnError> {
    for x in xs { *bits=bits.checked_add(x.numer().bits()).and_then(|b|b.checked_add(x.denom().bits()))
        .and_then(|b|b.checked_add(1)).ok_or(HnnError::CountOverflow)?; }
    Ok(())
}
fn point_bits(point:&EndChange)->Result<u64,HnnError> {
    let mut bits=0;
    for xs in point.storage.iter().chain(point.arrivals.iter().flatten())
        .chain(point.states.iter().flatten()).chain(point.resonators.iter().flatten().flatten()) {
        add_count(&mut bits,xs.len())?;add_values(&mut bits,xs.iter())?;
    }
    for n in [point.storage.len(),point.arrivals.len(),point.states.len(),point.resonators.len()] {
        add_count(&mut bits,n)?;
    }
    for phase in &point.resonator_phases { add_count(&mut bits,phase.unwrap_or(0))?; }
    Ok(bits)
}
fn add_resonators(bits:&mut u64,resonators:&[Option<Resonance>])->Result<(),HnnError> {
    add_count(bits,resonators.len())?;
    for r in resonators.iter().flatten() {
        add_values(bits,[&r.open])?;add_values(bits,r.state.iter().flatten())?;
        add_values(bits,r.remainders.all())?;add_count(bits,r.steps.len())?;
        if let Some(t)=r.steps.reading() {
            add_values(bits,[&t.before,&t.after,&t.pump,&t.port,&t.dissipation,&t.integration,&t.chart,&t.split,
                &t.chart_bound,&t.split_bound,&t.bound])?;
            add_values(bits,t.state.iter().flatten().chain(&t.output).chain(&t.rate))?;
            add_values(bits,t.input.iter().flatten().chain(&t.drive).chain(&t.right))?;
            add_values(bits,t.remainders().all())?;add_count(bits,t.phase)?;
        }
    }
    Ok(())
}
