//! The contemporary native contact and participating World columns, on one actual passage.
//!
//! The existing contact law advances J at the native full tick. At that SAME tick's
//! source port, da reads its advanced storage column, Xi' = F Xi + G da and
//! db = P Xi + Q da use the actual pre-return Robin charts, and db replaces that
//! source storage column before the next native hop. The source-wave split is the
//! declared straight-through point law; its primal signed fibre remains independent.
//! This owner keeps no past Words, controls or column sequence.

use super::*;
use crate::hnn::physical::action::{
    BoundJointWorld, NativeEncounter, NativeEncounterFailure, PreparedWorldFutureStep,
    ProspectiveWorldFuture, RecordedWorldColumnHook, WaveJointStep,
};
mod station;
use station::CoupledStationObserver;

/// Exact work/storage readings of the contemporary World carrier. This is a
/// fixed quadratic Robin and native source split-identity point scope; these
/// counts and coordinates confer no comparison, policy or finite-ray authority.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoupledWorldVariationReading {
    pub native_origin: usize,
    pub world_origin: u64,
    pub next_native_tick: usize,
    pub next_world_tick: u64,
    pub parameters: usize,
    pub state_coordinates: usize,
    pub retained_ratios: usize,
    pub retained_bits: u64,
    pub steps: usize,
    pub column_steps: usize,
    pub chart_preparations: usize,
    pub chart_binding_checks: usize,
    pub point_predictions: usize,
    pub workspace_bits_peak: u64,
}

impl HeldContactVariation {
    pub fn coupled_world_reading(&self) -> Result<Option<CoupledWorldVariationReading>, HnnError> {
        let Some(future) = &self.world_future else {
            return Ok(None);
        };
        let origin = future.origin();
        let r = future.reading()?;
        Ok(Some(CoupledWorldVariationReading {
            native_origin: origin.native_tick,
            world_origin: origin.world_tick,
            next_native_tick: future.native_tick(),
            next_world_tick: future.world_tick(),
            parameters: r.parameters,
            state_coordinates: r.state_coordinates,
            retained_ratios: r.retained_ratios,
            retained_bits: r.retained_bits,
            steps: r.steps,
            column_steps: r.column_steps,
            chart_preparations: r
                .chart_preparations
                .checked_add(self.world_chart_recoveries)
                .ok_or(HnnError::CountOverflow)?,
            chart_binding_checks: r.chart_binding_checks,
            point_predictions: r.point_predictions,
            workspace_bits_peak: r.workspace_bits_peak,
        }))
    }

    /// Contemporary World state columns in the SAME native raw-parameter order.
    /// The fixed quadratic Robin law and the native source split-identity point law
    /// are their scope; these readings confer no learner-policy or codec derivative.
    pub fn world_columns(&self) -> Option<&[Vec<Rat>]> {
        self.world_future
            .as_ref()
            .map(ProspectiveWorldFuture::columns)
    }

    /// Exact nonnegative enclosure paired with [`Self::world_columns`].
    pub fn world_column_radii(&self) -> Option<&[Vec<Rat>]> {
        self.world_future
            .as_ref()
            .map(ProspectiveWorldFuture::radii)
    }

    pub(crate) fn same_coupled_origin(&self, next: &Self) -> bool {
        match (&self.world_future, &next.world_future) {
            (Some(before), Some(after)) => {
                before.origin() == after.origin() && before.coordinates() == after.coordinates()
            }
            _ => false,
        }
    }

    /// Both original canonical native configuration and actual World state are fixed
    /// at this new prospective origin. In particular a nonzero native rate does NOT
    /// assert fixed momentum. Admission/publication of the declaration belongs to Resident.
    pub(crate) fn begin_coupled_on_canonical_word(
        word: &Word<'_>,
        canonical: &ReceptionCarry,
        world: &BoundJointWorld,
        budget: VariationBudget,
    ) -> Result<Self, HnnError> {
        if !world.is_available() || world.native_tick()? != canonical.ticks {
            return refuse(
                "a prospective coupled origin binds the actual acknowledged World clock",
            );
        }
        let mut next = Self::begin_on_canonical_word(
            word,
            canonical,
            budget,
            ContactVariationAction::RealizedFactorTranslation,
        )?;
        next.world_future = Some(ProspectiveWorldFuture::begin_fixed_state(
            world,
            next.coordinates(),
        )?);
        next.read_bits()?;
        Ok(next)
    }

    pub(crate) fn admit_coupled_world(&self, world: &BoundJointWorld) -> Result<(), HnnError> {
        let future = self.world_future.as_ref().ok_or(HnnError::Unadmitted {
            reason: "the recorded World consumes an explicitly declared coupled future",
        })?;
        if future.native_tick() != self.reading.next_tick {
            return refuse("native and World columns retain the same actual crossing");
        }
        future.admit_current(world, self.coordinates())
    }

    /// Execute the ordinary recorded World owner once, with its actual current columns.
    /// A failed encounter retains its actual partial receipt and poisons the advanced World;
    /// the detached columns acquire no Resident acknowledgement on that path.
    pub(crate) fn run_recorded_world_blind(
        &self,
        word: &mut Word<'_>,
        world: &mut BoundJointWorld,
        phases: &ReceivingPhases,
        drive: &RecordedDrive,
        compared: &[bool],
    ) -> Result<(Self, Result<NativeEncounter, NativeEncounterFailure>), HnnError> {
        let (next,encounter,_)=self.run_recorded_world_columns(word,world,phases,drive,compared,None)?;
        Ok((next,encounter))
    }

    pub(crate) fn run_recorded_world_station(
        &self, word:&mut Word<'_>, world:&mut BoundJointWorld, phases:&ReceivingPhases,
        drive:&RecordedDrive, budget:gain::StationResponseBudget,
    )->Result<(Self,Result<NativeEncounter,NativeEncounterFailure>,Result<Box<gain::HeldRun>,HnnError>),HnnError> {
        let (next,encounter,response)=self.run_recorded_world_columns(word,world,phases,drive,
            &vec![false;phases.aperture()],Some(budget))?;
        Ok((next,encounter,response.expect("an explicitly requested coupled observer has a completed outcome")))
    }

    #[allow(clippy::too_many_arguments)]
    fn run_recorded_world_columns(
        &self, word:&mut Word<'_>, world:&mut BoundJointWorld, phases:&ReceivingPhases,
        drive:&RecordedDrive, compared:&[bool], observation:Option<gain::StationResponseBudget>,
    )->Result<(Self,Result<NativeEncounter,NativeEncounterFailure>,Option<Result<Box<gain::HeldRun>,HnnError>>),HnnError> {
        self.admit_coupled_world(world)?;
        let boundary = world.source_boundary().ok_or(HnnError::Unadmitted {
            reason: "coupled columns use the actual recorded World source boundary",
        })?;
        let ring = boundary.ring();
        if word.ticks() != 0
            || word.opened_at() != self.reading.next_tick
            || compared.len() != phases.aperture()
            || !phases.is_declared_restriction(word.field)?
        {
            return refuse("the coupled columns begin on their actual unrun complete native Word");
        }
        let ticks = phases.junction_steps();
        // One native and one World column application per parameter and full tick.
        let work = ticks
            .checked_mul(self.coordinates().len())
            .and_then(|n| n.checked_mul(2))
            .and_then(|n| n.checked_add(self.reading.column_ticks))
            .ok_or(HnnError::CountOverflow)?;
        if work > self.budget.column_ticks {
            return refuse("the coupled native and World column work exceeds its declared future");
        }
        let mut next = self.clone();
        next.columns.set(self.opened_packed(word)?)?;
        next.reading.words = next
            .reading
            .words
            .checked_add(1)
            .ok_or(HnnError::CountOverflow)?;
        next.section_operator_family = None;
        let law = ContactColumns {
            field: word.field,
            theta: &self.producing,
            operands: word.operands.clone().unsplit()?,
            operator: TickOperatorCache::new(),
        };
        let epochs = phases.epochs().collect::<Vec<_>>();
        // Observer-only admission refuses before allocation/motion, then the SAME
        // actual native/J/Xi executor completes one blind passage. Never replay it.
        let (observer,observer_refusal)=match observation {
            None=>(None,None),
            Some(budget)=>match CoupledStationObserver::prepare(self,word,phases,budget) {
                Ok(observer)=>(Some(Box::new(observer)),None),Err(error)=>(None,Some(error)),
            },
        };
        let mut hook = CoupledColumns {
            next,
            law,
            ring,
            opened_at: word.opened_at(),
            ticks,
            executed: 0,
            basis_count: 0,
            staged: None,
            observer,
        };
        // Admit the complete resident native/World + operator + optional observer
        // footprint before motion. Only the optional population may become NoScore.
        hook.read_bits_with_native_extra(hook.law.operator.stored_bits()?,true)?;
        let encounter = world.execute_recorded_word_with_columns(
            word,
            ring,
            ticks,
            &epochs,
            compared,
            phases.grain(),
            drive,
            &mut hook,
        );
        if encounter.is_err() {
            // No actual columns are acknowledged on an interrupted native/World passage.
            return Ok((self.clone(), encounter, observation.map(|_|Err(HnnError::Unadmitted {
                reason:"an interrupted coupled encounter issues no station comparison"}))));
        }
        if hook.executed != ticks
            || hook.staged.is_some()
            || word.ticks() != ticks
            || word.is_ended()
        {
            world.invalidate();
            return refuse(
                "the coupled column executor completed each actual native and Robin step once",
            );
        }
        hook.next.reading.next_tick = word
            .opened_at()
            .checked_add(ticks)
            .ok_or(HnnError::CountOverflow)?;
        hook.next.admit_coupled_world(world)?;
        // The actual ending clock also participates in the SAME shared reading
        // before the optional population can issue its completed comparison.
        hook.read_bits()?;
        let response=match (hook.observer.take(),observer_refusal) {
            (Some(observer),_)=>Some(observer.finish(self,word)),
            (None,Some(error))=>Some(Err(error)),
            _=>None,
        };
        Ok((hook.next, encounter,response))
    }
}

struct CoupledColumns<'a> {
    next: HeldContactVariation,
    law: ContactColumns<'a>,
    ring: usize,
    opened_at: usize,
    ticks: usize,
    executed: usize,
    basis_count: usize,
    staged: Option<PreparedWorldFutureStep>,
    observer: Option<Box<CoupledStationObserver>>,
}

impl RecordedWorldColumnHook for CoupledColumns<'_> {
    fn native_tick(&mut self, tick: &ExecutedTick<'_>) -> Result<(), HnnError> {
        if tick.index != self.executed
            || tick.clock != self.opened_at + self.executed
            || self.executed >= self.ticks
            || self.staged.is_some()
        {
            return refuse("coupled columns consume each real native tick in order");
        }
        if let Some(observer)=&mut self.observer {
            let work=observer.native_tick(tick,&self.next)?;
            self.next.reading.column_ticks=self.next.reading.column_ticks.checked_add(work).ok_or(HnnError::CountOverflow)?;
        }
        self.next.columns.advance(&self.law, tick)?;
        self.executed += 1;
        self.next.reading.column_ticks = self
            .next
            .reading
            .column_ticks
            .checked_add(self.next.coordinates().len())
            .ok_or(HnnError::CountOverflow)?;
        let basis = self.law.operator.basis_evaluations();
        self.next.reading.operator_basis_evaluations = self
            .next
            .reading
            .operator_basis_evaluations
            .checked_add(
                basis
                    .checked_sub(self.basis_count)
                    .ok_or(HnnError::CountOverflow)?,
            )
            .ok_or(HnnError::CountOverflow)?;
        self.basis_count = basis;
        self.read_bits()
    }

    fn before_return(&mut self, word: &Word<'_>, world: &BoundJointWorld) -> Result<(), HnnError> {
        if word.ticks() != self.executed || self.executed == 0 || self.staged.is_some() {
            return refuse("the Robin tangent reads the actual just-executed native wave once");
        }
        let future = self
            .next
            .world_future
            .as_ref()
            .expect("admitted coupled future");
        // Reuse only the exact current numeric World binding. The first pending-ACK
        // transition may require a fresh chart; the returned actual next-point owner
        // otherwise already retained these same coefficient/phase maps.
        let refreshed = if future.charts().admit_world(world).is_ok() {
            None
        } else {
            Some(world.wave_tangent_charts()?)
        };
        let charts = refreshed.as_ref().unwrap_or_else(|| future.charts());
        if let Some(observer)=&mut self.observer {
            let work=observer.before_return(charts,self.ring)?;
            self.next.reading.column_ticks=self.next.reading.column_ticks.checked_add(work).ok_or(HnnError::CountOverflow)?;
        }
        let mut incoming = Vec::with_capacity(self.next.coordinates().len());
        let mut errors = Vec::with_capacity(self.next.coordinates().len());
        for column in self.next.columns.columns() {
            let center = column.decode();
            let offset = center
                .storage
                .iter()
                .take(self.ring)
                .map(Vec::len)
                .sum::<usize>();
            let wave = center
                .storage
                .get(self.ring)
                .ok_or(HnnError::CountOverflow)?
                .clone();
            let radius = column.decoded_radius();
            let end = offset
                .checked_add(wave.len())
                .ok_or(HnnError::CountOverflow)?;
            errors.push(
                radius
                    .get(offset..end)
                    .ok_or(HnnError::CountOverflow)?
                    .to_vec(),
            );
            incoming.push(wave);
        }
        if refreshed.is_some() {
            self.next.world_chart_recoveries = self
                .next
                .world_chart_recoveries
                .checked_add(1)
                .ok_or(HnnError::CountOverflow)?;
        }
        let stage = self
            .next
            .world_future
            .as_ref()
            .expect("admitted coupled future")
            .prepare_step(
                world,
                &charts,
                self.next.coordinates(),
                word.source_wave(self.ring)?,
                &incoming,
                &errors,
            )?;
        let stage_peak = stage
            .stored_bits()?
            .checked_add(stage.workspace_bits_peak())
            .ok_or(HnnError::CountOverflow)?;
        let recovery_peak = refreshed.as_ref().map_or(Ok(0), |charts| {
            charts
                .stored_bits()?
                .checked_add(charts.setup_bits_peak())
                .ok_or(HnnError::CountOverflow)
        })?;
        let extra = self
            .law
            .operator
            .stored_bits()?
            .checked_add(stage_peak.max(recovery_peak))
            .ok_or(HnnError::CountOverflow)?;
        self.read_bits_with_native_extra(extra,false)?;
        self.staged = Some(stage);
        Ok(())
    }

    fn after_return(
        &mut self,
        word: &Word<'_>,
        world: &BoundJointWorld,
        step: &WaveJointStep,
    ) -> Result<(), HnnError> {
        let stage = self.staged.take().ok_or(HnnError::Unadmitted {
            reason: "an actual Robin return consumes its own staged coupled tangent",
        })?;
        if step.native_tick != word.opened_at() + self.executed
            || stage.coordinates() != self.next.coordinates()
        {
            return refuse(
                "the returned Robin columns keep their actual clock and raw parameter order",
            );
        }
        let mut returned = Vec::with_capacity(self.next.coordinates().len());
        for (j, column) in self.next.columns.columns().iter().enumerate() {
            let mut center = column.decode();
            let offset = center
                .storage
                .iter()
                .take(self.ring)
                .map(Vec::len)
                .sum::<usize>();
            let slot = center
                .storage
                .get_mut(self.ring)
                .ok_or(HnnError::CountOverflow)?;
            let reflected = stage
                .reflected_columns()
                .get(j)
                .ok_or(HnnError::CountOverflow)?;
            let error = stage
                .reflected_radii()
                .get(j)
                .ok_or(HnnError::CountOverflow)?;
            if slot.len() != reflected.len() || slot.len() != error.len() {
                return refuse(
                    "the returned Robin wave has the actual native source coordinate width",
                );
            }
            slot.clone_from(reflected);
            let mut radius = column.decoded_radius();
            let end = offset
                .checked_add(error.len())
                .ok_or(HnnError::CountOverflow)?;
            radius
                .get_mut(offset..end)
                .ok_or(HnnError::CountOverflow)?
                .clone_from_slice(error);
            returned.push(column.reencoded_finite(&center, &radius)?);
        }
        let future = stage.finish_on_actual_world(world, step)?;
        self.next.columns.set(returned)?;
        self.next.world_future = Some(future);
        if let Some(observer)=&mut self.observer {observer.after_return(self.ring)?;}
        self.next.reading.column_ticks = self
            .next
            .reading
            .column_ticks
            .checked_add(self.next.coordinates().len())
            .ok_or(HnnError::CountOverflow)?;
        if self.next.reading.column_ticks > self.next.budget.column_ticks {
            return refuse(
                "the actual coupled applications exceed their fixed column-work admission",
            );
        }
        self.read_bits()
    }
}

impl CoupledColumns<'_> {
    fn read_bits(&mut self)->Result<(),HnnError> {
        if self.next.reading.column_ticks>self.next.budget.column_ticks {
            return refuse("actual coupled held and observer attempts fit their declared work");
        }
        self.read_bits_with_native_extra(self.law.operator.stored_bits()?,false)
    }

    fn read_bits_with_native_extra(&mut self,native_extra:u64,opening:bool)->Result<(),HnnError> {
        // Genuine native/J/Xi/operator/stage resource failures remain outer errors.
        // The optional observer is tried only after this same native population fits.
        self.next.read_bits_with_extra(native_extra)?;
        let observer=self.observer.as_ref().map_or(Ok(0),|observer|observer.stored_bits())?;
        if observer==0 {return Ok(());}
        let extra=native_extra.checked_add(observer).ok_or(HnnError::CountOverflow)?;
        let reading=self.next.reading.clone();
        match self.next.read_bits_with_extra(extra) {
            Ok(())=>Ok(()),
            Err(HnnError::Unadmitted {reason:"the held contact variation exceeded its fixed exact-bit budget"})=>{
                // read_bits changes only numerical reading metadata. Restore that
                // reading, retain the attempted peak as an integer, and release O;
                // no native column, World frame or actual anchor is reset/replayed.
                self.next.reading=reading;
                self.next.reading.operator_cache_bits_peak=self.next.reading.operator_cache_bits_peak.max(extra);
                self.observer.as_mut().expect("an active optional population").refuse_shared_bits(opening);
                self.next.read_bits_with_extra(native_extra)
            },
            Err(error)=>Err(error),
        }
    }
}
