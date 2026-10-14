//! The actual section's selected incoming station carriers, not a final-J surrogate.
//! The native homogeneous opening response is computed from the SAME admitted T family;
//! this is coefficient work, never a future primal Word, a target or backend replay.

use super::*;
use crate::hnn::word::realization::PhysicalSectionPacket;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StationIncomingColumns {
    /// Station, parameter, then the plan's native supported input coordinates.
    pub centers: Vec<Vec<Vec<Rat>>>,
    pub radii: Vec<Vec<Vec<Rat>>>,
}

/// Numerical selected crossings of this one actual physical section. No previous ticks
/// are reconstructed. Native issuance and comparison authority remain private owners.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StationSectionSamples {
    pub station_ticks: Vec<usize>,
    pub anchors: Vec<Vec<Rat>>,
    pub columns: Option<StationIncomingColumns>,
    pub window_energies: Vec<Option<[Rat;3]>>,
}
impl StationSectionSamples {
    pub fn stored_bits(&self) -> Result<u64,HnnError> {
        let mut bits=0u64;
        for value in self.anchors.iter().flatten()
            .chain(self.columns.iter().flat_map(|c|c.centers.iter().chain(&c.radii).flatten().flatten()))
            .chain(self.window_energies.iter().flatten().flatten()) {
            bits=bits.checked_add(value.numer().bits()).and_then(|n|n.checked_add(value.denom().bits()))
                .ok_or(HnnError::CountOverflow)?;
        }
        for tick in &self.station_ticks { bits=bits.checked_add(u64::from(usize::BITS-tick.leading_zeros())+1)
            .ok_or(HnnError::CountOverflow)?; }
        Ok(bits)
    }
}

/// Native numerical declaration. Only this owner constructs it from the actual unrun
/// Word/opening/receiving map. It contains no target or comparison covector.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StationSectionPlan {
    issuance: crate::hnn::word::realization::PhysicalSectionPreparationKey,
    current: Current,
    phases: ReceivingPhases,
    opened_at: usize,
    station_ticks: Vec<usize>,
    input_coordinates: Vec<usize>,
    read: ExactRatMatrix,
    radius_read: ExactRatMatrix,
    opening: Option<ExactRatMatrix>,
    opening_work: usize,
    window_masks: Vec<Vec<bool>>,
    setup_peak_bits: u64,
}
impl StationSectionPlan {
    pub fn receiver(&self)->usize { self.phases.ring() }
    pub fn phases(&self)->&ReceivingPhases { &self.phases }
    pub fn station_ticks(&self)->&[usize] { &self.station_ticks }
    pub fn input_coordinates(&self)->&[usize] { &self.input_coordinates }
    pub fn read(&self)->&ExactRatMatrix { &self.read }
    pub fn radius_read(&self)->&ExactRatMatrix { &self.radius_read }
    pub fn observes_columns(&self)->bool { self.opening.is_some() }
    pub fn opening_work(&self)->usize { self.opening_work }
    pub fn window_masks(&self)->&[Vec<bool>] { &self.window_masks }
    pub fn stored_bits(&self)->Result<u64,HnnError> {
        let mut bits=self.setup_peak_bits;
        for matrix in [&self.read,&self.radius_read].into_iter().chain(self.opening.iter()) {
            for value in matrix.entries() { bits=bits.checked_add(value.numer().bits())
                .and_then(|n|n.checked_add(value.denom().bits())).ok_or(HnnError::CountOverflow)?; }
        }
        for value in self.current.lift() { bits=bits.checked_add(value.bits()+1).ok_or(HnnError::CountOverflow)?; }
        for value in self.station_ticks.iter().chain(&self.input_coordinates).chain([&self.opened_at,&self.opening_work]) {
            bits=bits.checked_add(u64::from(usize::BITS-value.leading_zeros())+1).ok_or(HnnError::CountOverflow)?;
        }
        for value in [self.phases.ring(),self.phases.first_epoch(),self.phases.aperture(),
            self.phases.depth(),self.phases.rank()] {
            bits=bits.checked_add(u64::from(usize::BITS-value.leading_zeros())+1).ok_or(HnnError::CountOverflow)?;
        }
        bits=bits.checked_add(u64::from(u64::BITS-self.phases.grain().leading_zeros())+1)
            .and_then(|n|n.checked_add(self.phases.tolerance().numer().bits()))
            .and_then(|n|n.checked_add(self.phases.tolerance().denom().bits()))
            .and_then(|n|n.checked_add(1)).ok_or(HnnError::CountOverflow)?;
        let request_bits=[self.phases.ring(),self.phases.first_epoch(),self.phases.aperture(),
            self.phases.depth(),self.phases.rank()].into_iter().try_fold(0u64,|n,x|
                n.checked_add(u64::from(usize::BITS-x.leading_zeros())+1).ok_or(HnnError::CountOverflow))?
            .checked_add(u64::from(u64::BITS-self.phases.grain().leading_zeros())+1)
            .and_then(|n|n.checked_add(self.phases.tolerance().numer().bits()))
            .and_then(|n|n.checked_add(self.phases.tolerance().denom().bits()))
            .and_then(|n|n.checked_add(1)).ok_or(HnnError::CountOverflow)?;
        bits=bits.checked_add(request_bits).ok_or(HnnError::CountOverflow)?;
        for mask in &self.window_masks { bits=bits.checked_add(u64::try_from(mask.len()).map_err(|_|HnnError::CountOverflow)?)
            .ok_or(HnnError::CountOverflow)?; }
        Ok(bits)
    }
    pub(crate) fn matches(&self,packet:&PhysicalSectionPacket<'_>)->bool {
        self.issuance.matches(packet) && self.current==*packet.current() && self.opened_at==packet.opened_at()
            && self.phases.junction_steps()==packet.ticks()
            && self.station_ticks.len()==self.phases.aperture()
            && self.phases.is_declared_restriction(packet.field()).unwrap_or(false)
    }
    pub(crate) fn validate(&self,packet:&PhysicalSectionPacket<'_>,samples:&StationSectionSamples)->Result<(),HnnError> {
        let parameters=packet.panel().directions().len();let width=packet.field().ring(self.receiver()).width();
        if !self.matches(packet) || samples.station_ticks!=self.station_ticks
            || samples.anchors.len()!=self.station_ticks.len() || samples.anchors.iter().any(|x|x.len()!=width)
            || samples.columns.is_some()!=self.observes_columns()
            || samples.window_energies.len()!=self.window_masks.len() {
            return refuse("a station section retains its actual declared incoming crossings and complete native shapes");
        }
        if let Some(columns)=&samples.columns {
            if columns.centers.len()!=self.station_ticks.len() || columns.radii.len()!=self.station_ticks.len() {
                return refuse("a station section supplies every actual incoming J/E sample");
            }
            for (centers,radii) in columns.centers.iter().zip(&columns.radii) {
                if centers.len()!=parameters || radii.len()!=parameters {
                    return refuse("a station section supplies each admitted parameter at every crossing");
                }
                for (j,(center,radius)) in centers.iter().zip(radii).enumerate() {
                    if center.len()!=self.input_coordinates.len() || radius.len()!=self.input_coordinates.len() {
                        return refuse("a station sample preserves its exact supported coordinate partition");
                    }
                    for ((c,e),&index) in center.iter().zip(radius).zip(&self.input_coordinates) {
                        if !(c/&packet.panel().center_meshes()[j][index]).is_integer()
                            || e.is_negative() || !(e/&packet.panel().radius_meshes()[j][index]).is_integer()
                            || e>&packet.panel().envelopes()[j][index] {
                            return refuse("station incoming J/E keeps its actual mesh and error-only envelope");
                        }
                    }
                }
            }
        }
        for (mask,sum) in self.window_masks.iter().zip(&samples.window_energies) {
            if sum.is_some()!=mask.iter().any(|x|*x) || sum.as_ref().is_some_and(|x|x.iter().any(Rat::is_negative)) {
                return refuse("a station section carries its exact admitted channel windows and nonnegative energy sums");
            }
        }
        Ok(())
    }

    pub(crate) fn validate_output(&self,packet:&PhysicalSectionPacket<'_>,
        samples:&StationSectionSamples,output:&crate::hnn::word::realization::PhysicalSectionOutput)
        ->Result<(),HnnError> {
        self.validate(packet,samples)?;
        let last=packet.opened_at().checked_add(packet.ticks()).and_then(|t|t.checked_sub(1));
        if self.station_ticks.last().copied()!=last
            || samples.anchors.last()!=output.last_crossing.anchors.get(self.receiver()) {
            return refuse("the final sampled station anchor is the same actual native last crossing");
        }
        // A declared station at the opening has not advanced J/E. Its selected incoming
        // coordinates can be joined directly to the already-admitted opening panel.
        // Later incoming J is deliberately NOT equated with the final advanced panel.
        if self.station_ticks.first()==Some(&packet.opened_at()) {
            if let Some(incoming)=&samples.columns {
                for (j,(center,radius)) in incoming.centers[0].iter().zip(&incoming.radii[0]).enumerate() {
                    for ((value,error),&i) in center.iter().zip(radius).zip(&self.input_coordinates) {
                        if value!=&packet.panel().centers()[j][i] || error!=&packet.panel().radii()[j][i] {
                            return refuse("an opening station samples the actual admitted incoming J/E panel");
                        }
                    }
                }
            }
        }
        Ok(())
    }

    pub(crate) fn empty_samples(&self)->StationSectionSamples {
        StationSectionSamples {station_ticks:self.station_ticks.clone(),anchors:Vec::new(),
            columns:self.observes_columns().then(||StationIncomingColumns {centers:Vec::new(),radii:Vec::new()}),
            window_energies:vec![None;self.window_masks.len()]}
    }
    pub(in crate::hnn::word::variation) fn sample_reference_tick(&self,samples:&mut StationSectionSamples,
        tick:&ExecutedTick<'_>,columns:&[integral::IntegralEndChange])->Result<(),HnnError> {
        let clock=self.opened_at.checked_add(tick.index).ok_or(HnnError::CountOverflow)?;
        if self.station_ticks.contains(&clock) {
            samples.anchors.push(tick.anchors.get(self.receiver()).cloned().ok_or(HnnError::CountOverflow)?);
            if let Some(incoming)=samples.columns.as_mut() {
                let mut centers=Vec::with_capacity(columns.len());let mut radii=Vec::with_capacity(columns.len());
                for column in columns {
                    let center=values(&column.decode()).cloned().collect::<Vec<_>>();let radius=column.decoded_radius();
                    centers.push(self.input_coordinates.iter().map(|&i|center.get(i).cloned()
                        .ok_or(HnnError::CountOverflow)).collect::<Result<Vec<_>,_>>()?);
                    radii.push(self.input_coordinates.iter().map(|&i|radius.get(i).cloned()
                        .ok_or(HnnError::CountOverflow)).collect::<Result<Vec<_>,_>>()?);
                }
                incoming.centers.push(centers);incoming.radii.push(radii);
            }
        }
        let half_h=tick.operands.step()/integer(2);
        for (a,(mask,sum)) in self.window_masks.iter().zip(&mut samples.window_energies).enumerate() {
            if !mask.get(tick.index).copied().unwrap_or(false) {continue;}
            let [u,w]=&tick.contact_states[a];let omega=&tick.contact_midpoints[a];
            let slip=sub(w,omega);let strain=add(u,&omega.iter().map(|x|x*&half_h).collect::<Vec<_>>());
            let terms=[dot(&slip,&slip),dot(&strain,&strain),dot(omega,omega)];
            let sum=sum.get_or_insert_with(||[Rat::zero(),Rat::zero(),Rat::zero()]);
            for (sum,term) in sum.iter_mut().zip(terms) {*sum+=term;}
        }
        Ok(())
    }

    /// Largest simultaneous observer matrix population: the homogeneous prelude owns
    /// S-by-S O plus opening rows; the completed read owns actual selected J/E samples,
    /// response/radius/opening rows, and the two signed/conservative read maps.
    pub(crate) fn matrix_extent(stations:usize,rows_per_station:usize,support:usize,
        parameters:usize,coordinates:usize)->Option<usize> {
        let rows=stations.checked_mul(rows_per_station)?;
        let maps=rows_per_station.checked_mul(support)?.checked_mul(2)?;
        let prelude=coordinates.checked_mul(coordinates)?.checked_add(rows.checked_mul(coordinates)?)?
            .checked_add(maps)?;
        let samples=stations.checked_mul(parameters)?.checked_mul(support)?.checked_mul(2)?;
        let returned=parameters.checked_mul(2)?.checked_add(coordinates)?.checked_mul(rows)?
            .checked_add(samples)?.checked_add(maps)?;
        Some(prelude.max(returned))
    }

    pub(in crate::hnn::word::variation) fn prepare(held:&HeldContactVariation,word:&Word<'_>,opened:&[EndChange],
        phases:&ReceivingPhases,budget:StationResponseBudget,packet:&PhysicalSectionPacket<'_>)
        ->Result<(Self,Option<HnnError>),HnnError> {
        if phases.ring()>=word.field.rings().len() || !phases.is_declared_restriction(word.field)?
            || word.field.first_epoch(phases.ring())!=Some(phases.first_epoch())
            || opened.is_empty() || opened!=held.opened(word)?.as_slice()
            || FieldMaterial::receiving_carrier(&held.producing,phases.ring())!=ReceivingCarrier::Anchor {
            return refuse("a station section binds the actual complete native opening and Anchor receiver");
        }
        let map=FieldMaterial::receiving_map(&held.producing,phases.ring()).ok_or(HnnError::MissingReceivingMap {ring:phases.ring()})?;
        if map.columns()!=word.field.ring(phases.ring()).width()
            || map.rows()!=word.field.alphabet().checked_mul(2).ok_or(HnnError::CountOverflow)? {
            return refuse("a station section binds the actual producing receiving map shape");
        }
        let current=packet.current().clone();let shape=zeroed(&opened[0]);let dimension=values(&shape).count();
        let mut input_coordinates=Vec::new();let mut offset=0usize;
        for (g,xs) in shape.storage.iter().enumerate() {
            let end=offset.checked_add(xs.len()).ok_or(HnnError::CountOverflow)?;
            if g==phases.ring() { input_coordinates.extend(offset..end); }
            offset=end;
        }
        for (a,pair) in shape.arrivals.iter().enumerate() { for (end,xs) in pair.iter().enumerate() {
            let next=offset.checked_add(xs.len()).ok_or(HnnError::CountOverflow)?;
            if word.operands.incident(phases.ring()).contains(&a) && word.operands.end_slot(a,phases.ring())==end {
                input_coordinates.extend(offset..next);
            }
            offset=next;
        } }
        let station_ticks=phases.epochs().map(|t|word.opened_at.checked_add(t).ok_or(HnnError::CountOverflow))
            .collect::<Result<Vec<_>,_>>()?;
        let support=&word.native_source.as_ref().ok_or(HnnError::Unadmitted {
            reason:"a station section retains its actual source opening support" })?.3;
        let diamond=Diamond::opened(word.field,phases,support);
        let masks=(0..word.field.contacts().len()).map(|a|(0..phases.junction_steps()).map(|t|
            diamond.retains(word.field,Locus::Channel(a))&&diamond.channel_window(word.field,a,t)).collect()).collect();
        let parameters=held.coordinates().len();
        let extent=Self::matrix_extent(phases.aperture(),map.rows(),input_coordinates.len(),parameters,dimension);
        let both=dimension.checked_add(parameters).and_then(|n|n.checked_mul(phases.junction_steps()))
            .and_then(|n|n.checked_add(held.reading.column_ticks));
        let refusal=match (extent,both) {
            (None,_)|(_,None)=>Some(HnnError::CountOverflow),
            (Some(n),_) if n>budget.ratios=>Some(HnnError::Unadmitted {
                reason:"the realized response exceeds its predeclared transient matrix extent" }),
            (_,Some(n)) if n>held.budget.column_ticks=>Some(HnnError::Unadmitted {
                reason:"the held and opening-state columns exceed their fixed column-tick budget" }),
            _=>None,
        };
        // Matrix admission precedes O/read/sample allocation. The native physical packet
        // still has its common execution witness; no transient HeldRun is issued here.
        let mut plan=Self {issuance:packet.preparation_key(),current,phases:phases.clone(),opened_at:word.opened_at,station_ticks,input_coordinates,
            read:ExactRatMatrix::shaped(0,0,Vec::new())?,radius_read:ExactRatMatrix::shaped(0,0,Vec::new())?,
            opening:None,opening_work:0,window_masks:masks,setup_peak_bits:0};
        if let Some(error)=refusal {
            plan.input_coordinates.clear();plan.window_masks.iter_mut().flatten().for_each(|x|*x=false);
            return Ok((plan,Some(error)));
        }
        let mut read=vec![vec![Rat::zero();plan.input_coordinates.len()];map.rows()];let mut radius=read.clone();
        for (column,&index) in plan.input_coordinates.iter().enumerate() {
            let mut basis=shape.clone();*rebase::values_mut(&mut basis).nth(index).ok_or(HnnError::CountOverflow)?=integer(1);
            let read_column=station_read(word.field,&word.operands,phases.ring(),map,&plan.current,&basis)?;
            let error=station_radius_values_read(word.field,&word.operands,phases.ring(),map,&plan.current,&shape,
                &values(&basis).cloned().collect::<Vec<_>>())?;
            for row in 0..map.rows() { read[row][column]=read_column[row].clone();radius[row][column]=error[row].clone(); }
        }
        plan.read=ExactRatMatrix::new(read)?;plan.radius_read=ExactRatMatrix::new(radius)?;
        let rows=phases.aperture().checked_mul(map.rows()).ok_or(HnnError::CountOverflow)?;
        let mut columns=unit_columns(&shape);let mut opening=vec![vec![Rat::zero();dimension];rows];
        for t in 0..phases.junction_steps() {
            let clock=word.opened_at.checked_add(t).ok_or(HnnError::CountOverflow)?;
            if let Some(station)=plan.station_ticks.iter().position(|x|*x==clock) {
                for (j,column) in columns.iter().enumerate() {
                    let read=station_read(word.field,&word.operands,phases.ring(),map,&plan.current,column)?;
                    for (i,value) in read.into_iter().enumerate() { opening[station*map.rows()+i][j]=value; }
                }
            }
            let operator=packet.panel().operator_at(clock)?;
            for column in &mut columns {
                plan.opening_work=plan.opening_work.checked_add(1).ok_or(HnnError::CountOverflow)?;
                let next=operator.signed().apply(&values(column).cloned().collect::<Vec<_>>())?;
                *column=operator.output_shape().clone();
                for (slot,value) in rebase::values_mut(column).zip(next) { *slot=value; }
            }
            let mut bits=0u64;
            for value in columns.iter().flat_map(values).chain(opening.iter().flatten()) {
                bits=bits.checked_add(value.numer().bits()).and_then(|n|n.checked_add(value.denom().bits())).ok_or(HnnError::CountOverflow)?;
            }
            plan.setup_peak_bits=plan.setup_peak_bits.max(bits);
        }
        let opening=ExactRatMatrix::new(opening)?;
        let opening_bits=opening.entries().iter().try_fold(0u64,|n,x|n.checked_add(x.numer().bits())
            .and_then(|n|n.checked_add(x.denom().bits())).ok_or(HnnError::CountOverflow))?;
        if opening_bits>budget.bits {
            plan.window_masks.iter_mut().flatten().for_each(|x|*x=false);
            return Ok((plan,Some(HnnError::Unadmitted {reason:"the realized response exceeds its predeclared exact matrix bit budget"})));
        }
        plan.opening=Some(opening);Ok((plan,None))
    }
    pub(super) fn response(&self,held:&HeldContactVariation,budget:StationResponseBudget,
        samples:&StationSectionSamples)->Result<ContactStationResponse,HnnError> {
        let opening=self.opening.as_ref().ok_or(HnnError::Unadmitted {reason:"the station observer was not admitted before motion"})?;
        let columns=samples.columns.as_ref().ok_or(HnnError::Unadmitted {reason:"the station observer has actual incoming columns"})?;
        let rows=self.read.rows().checked_mul(self.station_ticks.len()).ok_or(HnnError::CountOverflow)?;
        let parameters=held.coordinates().len();let mut matrix=vec![vec![Rat::zero();parameters];rows];let mut radius=matrix.clone();
        for (s,(centers,radii)) in columns.centers.iter().zip(&columns.radii).enumerate() {
            for (j,(center,error)) in centers.iter().zip(radii).enumerate() {
                let a=self.read.apply(center)?;let e=self.radius_read.apply(error)?;
                for i in 0..self.read.rows() {matrix[s*self.read.rows()+i][j]=a[i].clone();radius[s*self.read.rows()+i][j]=e[i].clone();}
            }
        }
        let matrix=ExactRatMatrix::new(matrix)?;let radius=ExactRatMatrix::new(radius)?;
        let matrix_bits=matrix.entries().iter().chain(radius.entries()).chain(opening.entries()).try_fold(0u64,|n,x|
            n.checked_add(x.numer().bits()).and_then(|n|n.checked_add(x.denom().bits())).ok_or(HnnError::CountOverflow))?;
        if matrix_bits>budget.bits {return refuse("the realized response exceeds its predeclared exact matrix bit budget");}
        Ok(ContactStationResponse {producing_commit:held.producing.commit(),current:self.current.clone(),opened_at:self.opened_at,
            receiver:self.phases.ring(),grain:self.phases.grain(),station_ticks:self.station_ticks.clone(),coordinates:held.coordinates().to_vec(),
            matrix,radius_matrix:Some(radius),matrix_bits,rows_per_station:self.read.rows(),window_energies:samples.window_energies.clone(),opening:opening.clone(),opening_world_coordinates:0})
    }
}
