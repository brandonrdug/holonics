//! One coupled opening population, read at the actual INCOMING native station.
//! Native axes precede World axes. Each axis uses the same signed native T and
//! actual pre-return Robin F/G/P/Q, with no material forcing or codec rounding.
//! This transient population is released with the comparison; it retains no passage.
use super::*;
use crate::hnn::word::variation::gain::{CoupledRunParts, HeldRun, OpeningColumns, StationResponseBudget};
use crate::hnn::field::FieldMaterial;
use crate::hnn::receiving::ReceivingCarrier;
use std::cell::Cell;
use num_traits::One;

struct ActiveCoupledStation {
    parts: CoupledRunParts,
    law: OpeningColumns,
    native: TickColumns<usize, EndChange>,
    xi: Vec<Vec<Rat>>,
    staged: Option<(Vec<Vec<Rat>>, Vec<Vec<Rat>>)>,
    phases: ReceivingPhases,
    map: ExactRatMatrix,
    current: Current,
    diamond: Diamond,
    budget: StationResponseBudget,
    error: Option<HnnError>,
    work: usize,
    workspace_peak: u64,
}

impl ActiveCoupledStation {
    pub(super) fn prepare(
        held: &HeldContactVariation, word: &mut Word<'_>, phases: &ReceivingPhases,
        budget: StationResponseBudget,
    ) -> Result<Self, HnnError> {
        let future = held.world_future.as_ref().ok_or(HnnError::Unadmitted {
            reason:"a coupled observer consumes the actual declared World future"})?;
        let opened = held.opened(word)?;
        let packed = held.opened_packed(word)?;
        let native_count = values(opened.first().ok_or(HnnError::CountOverflow)?).count();
        let world_count = future.charts().state_extent();
        let count = native_count.checked_add(world_count).ok_or(HnnError::CountOverflow)?;
        let parameters = held.coordinates().len();
        let (theta,current,_,support)=word.native_source.as_ref().ok_or(HnnError::Unadmitted {
            reason:"a coupled observer retains its actual native source/current"})?;
        if word.ticks()!=0 || word.station_execution_issuance().is_some()
            || FieldMaterial::receiving_carrier(theta, phases.ring())!=ReceivingCarrier::Anchor
            || !phases.is_declared_restriction(word.field)?
        { return refuse("the coupled station observer begins on its actual full native opening"); }
        let map = FieldMaterial::receiving_map(theta,phases.ring()).ok_or(HnnError::MissingReceivingMap {ring:phases.ring()})?.clone();
        if map.columns()!=word.field.ring(phases.ring()).width() || map.rows()!=word.field.alphabet().checked_mul(2).ok_or(HnnError::CountOverflow)?
        {return refuse("the coupled observer preserves the complete actual receiving map");}
        let current=current.clone();let support=support.clone();
        let rows = phases.aperture().checked_mul(map.rows()).ok_or(HnnError::CountOverflow)?;
        let held_columns = parameters.checked_mul(if held.finite_error_future.is_some(){2}else{1}).ok_or(HnnError::CountOverflow)?;
        let extent = rows.checked_mul(held_columns.checked_add(count).ok_or(HnnError::CountOverflow)?).ok_or(HnnError::CountOverflow)?;
        if extent>budget.ratios { return refuse("the coupled station matrices exceed their declared complete native and World extent"); }
        let work = parameters.checked_add(count).and_then(|n|n.checked_mul(2))
            .and_then(|n|n.checked_mul(phases.junction_steps()))
            .and_then(|n|n.checked_add(held.reading.column_ticks)).ok_or(HnnError::CountOverflow)?;
        if work>held.budget.column_ticks { return refuse("the coupled held and opening populations exceed their declared work"); }
        let zero = zeroed(&opened[0]);
        let mut units = gain::unit_columns(&opened[0]);
        units.extend((0..world_count).map(|_|zero.clone()));
        let mut xi = vec![vec![Rat::zero();world_count];count];
        for j in 0..world_count {xi[native_count+j][j]=Rat::one();}
        let execution=word.issue_station_execution(phases)?;
        let observer=Self {
            parts:CoupledRunParts {
                execution,rides:super::super::super::continuation::Rides::of(word)?,
                opened,opened_radius:packed.iter().map(IntegralEndChange::decoded_radius).collect(),future:future.clone(),
                matrix:vec![vec![Rat::zero();parameters];rows],
                radius:held.finite_error_future.as_ref().map(|_|vec![vec![Rat::zero();parameters];rows]),
                opening:vec![vec![Rat::zero();count];rows],anchors:Vec::with_capacity(phases.aperture()),
                window_energies:vec![None;word.field.contacts().len()],
            },
            law:OpeningColumns {operands:word.operands.clone().unsplit()?,work:Cell::new(0)},
            native:TickColumns::new((0..count).collect(),units)?,xi,staged:None,
            phases:phases.clone(),map,current,diamond:Diamond::opened(word.field,phases,&support),
            budget,error:None,work:0,workspace_peak:0,
        };
        if observer.stored_bits()?>budget.bits {return refuse("the coupled observer opening workspace exceeds its declared exact bits");}
        Ok(observer)
    }

    fn fail(&mut self,error:HnnError) {
        if self.error.is_none(){self.error=Some(error);}
        self.staged=None;
        // The already charged attempts remain; no later station decoding or O work
        // occurs after an observer refusal. J/Xi and the actual primal continue once.
    }

    pub(super) fn native_tick(&mut self,tick:&ExecutedTick<'_>,held:&HeldContactVariation)->Result<usize,HnnError> {
        let station=tick.index>=self.phases.first_epoch() && tick.index<=self.phases.last_epoch();
        if station {
            self.parts.anchors.push(tick.anchors.get(self.phases.ring()).cloned().ok_or(HnnError::Unadmitted {
                reason:"a coupled actual station retains the receiving ring anchor"})?);
        }
        if self.error.is_some(){return Ok(0);}
        let before=self.work;
        let result=(|| {
            let half_h=tick.field.step()/integer(2);
            for (a,sum) in self.parts.window_energies.iter_mut().enumerate() {
                if !self.diamond.channel_window(tick.field,a,tick.index){continue;}
                let [u,w]=&tick.contact_states[a];let omega=&tick.contact_midpoints[a];
                let slip=sub(w,omega);let strain=add(u,&omega.iter().map(|x|x*&half_h).collect::<Vec<_>>());
                let terms=[dot(&slip,&slip),dot(&strain,&strain),dot(omega,omega)];
                let total=sum.get_or_insert_with(||[Rat::zero(),Rat::zero(),Rat::zero()]);
                for (x,y) in total.iter_mut().zip(terms){*x+=y;}
            }
            if station {
                let start=(tick.index-self.phases.first_epoch())*self.map.rows();
                for (j,packed) in held.columns.columns().iter().enumerate() {
                    let center=packed.decode();let error=packed.decoded_radius();
                    let read=gain::station_read(tick.field,tick.operands,self.phases.ring(),&self.map,&self.current,&center)?;
                    for (i,x) in read.into_iter().enumerate(){self.parts.matrix[start+i][j]=x;}
                    if let Some(rows)=&mut self.parts.radius {
                        let read=gain::station_radius_values_read(tick.field,tick.operands,self.phases.ring(),&self.map,&self.current,&center,&error)?;
                        for (i,x) in read.into_iter().enumerate(){rows[start+i][j]=x;}
                    }
                    let center_bits=bits(values(&center))?;let error_bits=bits(error.iter())?;
                    let temporary=integral::shape_bits(&center)?.checked_add(center_bits)
                        .and_then(|b|b.checked_add(error_bits)).ok_or(HnnError::CountOverflow)?;
                    self.workspace_peak=self.workspace_peak.max(temporary);
                }
                for (j,column) in self.native.columns().iter().enumerate() {
                    let read=gain::station_read(tick.field,tick.operands,self.phases.ring(),&self.map,&self.current,column)?;
                    for (i,x) in read.into_iter().enumerate(){self.parts.opening[start+i][j]=x;}
                }
            }
            let attempt=self.law.work.get();
            let advanced=self.native.advance(&self.law,tick);
            self.work=self.work.checked_add(self.law.work.get()-attempt).ok_or(HnnError::CountOverflow)?;
            advanced?;
            if self.stored_bits()?>self.budget.bits {return refuse("the coupled station workspace exceeds its declared exact bits");}
            Ok(())
        })();
        if let Err(error)=result {self.fail(error);}
        Ok(self.work-before)
    }

    pub(super) fn before_return(&mut self,charts:&crate::hnn::physical::action::WaveTangentCharts,ring:usize)->Result<usize,HnnError> {
        if self.error.is_some(){return Ok(0);}
        let before=self.work;
        let result=(|| {
            if self.staged.is_some() || self.xi.len()!=self.native.columns().len(){return refuse("the coupled opening population has one current World axis per native axis");}
            let mut next=Vec::with_capacity(self.xi.len());let mut reflected=Vec::with_capacity(self.xi.len());
            for (column,xi) in self.native.columns().iter().zip(&self.xi) {
                self.work=self.work.checked_add(1).ok_or(HnnError::CountOverflow)?;
                let da=column.storage.get(ring).ok_or(HnnError::CountOverflow)?;
                let image=charts.apply(xi,da,&vec![Rat::zero();xi.len()],&vec![Rat::zero();da.len()])?;
                self.workspace_peak=self.workspace_peak.max(image.workspace_bits_peak);
                next.push(image.next);reflected.push(image.reflected);
            }
            self.staged=Some((next,reflected));
            if self.stored_bits()?>self.budget.bits {return refuse("the coupled opening Robin workspace exceeds its declared exact bits");}
            Ok(())
        })();
        if let Err(error)=result{self.fail(error);}
        Ok(self.work-before)
    }

    pub(super) fn after_return(&mut self,ring:usize)->Result<(),HnnError> {
        if self.error.is_some(){return Ok(());}
        let result=(|| {
            let (xi,reflected)=self.staged.take().ok_or(HnnError::Unadmitted {reason:"an actual coupled opening return consumes its own current stage"})?;
            let mut native=self.native.columns().to_vec();
            if native.len()!=reflected.len(){return refuse("the coupled opening return keeps every axis");}
            for (column,returned) in native.iter_mut().zip(reflected) {
                let slot=column.storage.get_mut(ring).ok_or(HnnError::CountOverflow)?;
                if slot.len()!=returned.len(){return refuse("the coupled opening return has the actual source wave width");}
                *slot=returned;
            }
            self.native.set(native)?;self.xi=xi;Ok(())
        })();
        if let Err(error)=result{self.fail(error);}
        Ok(())
    }

    pub(super) fn stored_bits(&self)->Result<u64,HnnError> {
        let map_bits=bits(self.map.entries().iter())?;
        let mut b=self.parts.future.stored_bits()?.checked_add(integral::operand_bits(&self.law.operands)?)
            .and_then(|b|b.checked_add(map_bits))
            .ok_or(HnnError::CountOverflow)?;
        for column in self.native.columns().iter().chain(&self.parts.opened) {
            let column_bits=bits(values(column))?;
            b=b.checked_add(integral::shape_bits(column)?).and_then(|b|b.checked_add(column_bits)).ok_or(HnnError::CountOverflow)?;
        }
        for panel in [&self.xi,&self.parts.opened_radius,&self.parts.matrix,&self.parts.opening,&self.parts.anchors] {
            b=b.checked_add(bits(panel.iter().flatten())?).ok_or(HnnError::CountOverflow)?;
        }
        if let Some(rows)=&self.parts.radius{b=b.checked_add(bits(rows.iter().flatten())?).ok_or(HnnError::CountOverflow)?;}
        if let Some((xi,returned))=&self.staged {
            let xb=bits(xi.iter().flatten())?;let rb=bits(returned.iter().flatten())?;
            b=b.checked_add(xb).and_then(|b|b.checked_add(rb)).ok_or(HnnError::CountOverflow)?;
        }
        b=b.checked_add(bits(self.parts.window_energies.iter().flatten().flatten())?)
            .and_then(|b|b.checked_add(self.workspace_peak)).ok_or(HnnError::CountOverflow)?;
        Ok(b)
    }

    pub(super) fn finish(self,held:&HeldContactVariation,word:&Word<'_>)->Result<Box<HeldRun>,HnnError> {
        if let Some(error)=self.error{return Err(error);}
        if self.staged.is_some(){return refuse("a completed coupled observer has no unacknowledged Robin stage");}
        gain::finish_coupled_run(held,word,&self.phases,self.budget,self.parts).map(Box::new)
    }
}

/// Optional comparison population. An observer refusal drops every O/opening/
/// matrix allocation immediately; the actual Word still owns its primal anchors,
/// and the held reading has already charged each attempted column application.
pub(super) struct CoupledStationObserver {
    active: Option<Box<ActiveCoupledStation>>,
    error: Option<HnnError>,
}

impl CoupledStationObserver {
    pub(super) fn prepare(
        held:&HeldContactVariation, word:&mut Word<'_>, phases:&ReceivingPhases,
        budget:StationResponseBudget,
    )->Result<Self,HnnError> {
        Ok(Self {active:Some(Box::new(ActiveCoupledStation::prepare(held,word,phases,budget)?)),error:None})
    }

    pub(super) fn refuse_shared_bits(&mut self, opening:bool) {
        self.active=None;
        if self.error.is_none() {
            self.error=Some(HnnError::Unadmitted {reason:if opening {
                "the coupled observer opening exceeds the shared held exact-bit budget"
            } else {
                "the coupled observer workspace exceeds the shared held exact-bit budget"
            }});
        }
    }

    fn release_failed_population(&mut self) {
        if let Some(error)=self.active.as_mut().and_then(|active|active.error.take()) {
            self.active=None;
            self.error=Some(error);
        }
    }

    pub(super) fn native_tick(&mut self,tick:&ExecutedTick<'_>,held:&HeldContactVariation)->Result<usize,HnnError> {
        let work=match &mut self.active {Some(active)=>active.native_tick(tick,held)?,None=>0};
        self.release_failed_population();
        Ok(work)
    }

    pub(super) fn before_return(&mut self,charts:&crate::hnn::physical::action::WaveTangentCharts,ring:usize)->Result<usize,HnnError> {
        let work=match &mut self.active {Some(active)=>active.before_return(charts,ring)?,None=>0};
        self.release_failed_population();
        Ok(work)
    }

    pub(super) fn after_return(&mut self,ring:usize)->Result<(),HnnError> {
        if let Some(active)=&mut self.active {active.after_return(ring)?;}
        self.release_failed_population();
        Ok(())
    }

    pub(super) fn stored_bits(&self)->Result<u64,HnnError> {
        self.active.as_ref().map_or(Ok(0),|active|active.stored_bits())
    }

    pub(super) fn finish(self,held:&HeldContactVariation,word:&Word<'_>)->Result<Box<HeldRun>,HnnError> {
        match (self.active,self.error) {
            (Some(active),None)=>active.finish(held,word),
            (_,Some(error))=>Err(error),
            _=>refuse("a coupled observer has an active population or its actual refusal"),
        }
    }
}

fn bits<'a>(mut xs:impl Iterator<Item=&'a Rat>)->Result<u64,HnnError> {
    xs.try_fold(0u64,|b,x|b.checked_add(x.numer().bits())
        .and_then(|b|b.checked_add(x.denom().bits())).ok_or(HnnError::CountOverflow))
}
