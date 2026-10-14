//! Actual station response of the continuing contact differential (Refs #73 #62).
//!
//! [agent-inferred] This reads A=d(receiving logits)/d(raw contact factors) at ONE
//! producing material, observer and full current. Incoming held columns and every
//! native material forcing term are retained. It is not a uniform finite-ray bound.
//! Norms use identity in the explicitly enumerated raw parameter/realified logit
//! charts; they are coordinate readings, not physical storage energies. The loaded
//! span's kappa instead maps contact RHS streams, so it cannot be compared to A
//! without its actual feature/forcing map. No observed gain authorizes a step.

use super::*;
use crate::hnn::field::FieldMaterial;
use crate::hnn::propagation::participation;
use crate::hnn::ratio::RatioCovector;
use crate::hnn::receiving::{ReceivingCarrier, ReceivingPhases};
use crate::holon::deposition::{schur_norms, spectral_norm};
use std::cell::Cell;

mod section;
mod cohort;
mod coupled;
pub(super) use coupled::{CoupledRunParts, finish_coupled_run};
pub(crate) use cohort::PreparedStationCohort;
pub use section::{StationSectionPlan, StationSectionSamples, StationIncomingColumns};

/// The transient matrix's predeclared extent and exact-bit budget. Native CPU/wall
/// and all temporary workspace remain the sole queue's independently measured budget.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StationResponseBudget {
    pub ratios: usize,
    pub bits: u64,
}

/// The opening pairing series in its two actual coordinate families. The World
/// entries are empty on native-only runs; no global or historical gradient is implied.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpeningContactReturn {
    pub native_costate: Vec<Rat>,
    pub world_costate: Vec<Rat>,
    pub native_carried: Vec<Rat>,
    pub world_carried: Vec<Rat>,
    pub native_radius: Vec<Rat>,
    pub world_radius: Vec<Rat>,
}

/// Full station response at the same producing Word; never installed in the Resident.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContactStationResponse {
    pub producing_commit: u64,
    pub current: Current,
    pub opened_at: usize,
    pub receiver: usize,
    pub grain: u64,
    pub station_ticks: Vec<usize>,
    pub coordinates: Vec<ContactCoordinate>,
    /// Rows: all actual stations, then all realified receiving coordinates.
    pub matrix: ExactRatMatrix,
    /// Componentwise station enclosure due to the carried column radii.
    pub radius_matrix: Option<ExactRatMatrix>,
    pub matrix_bits: u64,
    rows_per_station: usize,
    /// [definition; agent-inferred, October 12; the held comparison's live-columns record §3] **Each
    /// contact's within-Word feature energies**, summed in the live tick over the ticks of its channel
    /// window (`Diamond::channel_window`, decided at the opening): `[Σ|w − ω|², Σ|u + ½hω|², Σ|ω|²]`
    /// from the tick's own executed state and midpoint, the terms the reverse reading summed. `None`
    /// where the channel is not retained or no tick lies in its window: there the reverse reading
    /// carried no factor step either.
    pub window_energies: Vec<Option<[Rat; 3]>>,
    /// [definition; agent-inferred, October 12; the held comparison's live-columns record §3] **The
    /// opening state's station response** `A(O)`: the same rows from the opening-state population, one
    /// homogeneous unit column per coordinate of the Word's opening (in [`super::values`] order),
    /// advanced by the Word's own signed tick and no forcing. `A(O)ᵀg` is the comparison's opening
    /// costate `μ_open`, read forward.
    opening: ExactRatMatrix,
    /// Additional opening axes of the SAME actual participating World, following
    /// the native EndChange axes. Ordinary native runs have zero World axes.
    pub opening_world_coordinates: usize,
}

/// [definition; agent-inferred, October 12; the held comparison's live-columns record §4] **The held
/// run's issued return**: what one Word's live run with the held and opening-state populations
/// ([`HeldContactVariation::run_with_station_response`]) issues to that Word's own comparison
/// ([`Word::compare_contacts_held`], which consumes it). It is neither `Clone` nor constructible
/// outside this module, its response is readable but not writable, and it binds by identity: to the
/// Word's source moment (the `Arc` the Word was opened on, never an equal one) and to the held
/// population's opening columns it ran from. An exported [`ContactStationResponse`] is a reading of it,
/// and confers nothing. The common issuance witness also binds the actual Word's execution,
/// captured on its complete physical opening BEFORE any tick, so equal source/context/input values
/// cannot substitute a foreign opening in a null receiving mode.
#[derive(Debug)]
pub struct HeldRun {
    response: ContactStationResponse,
    execution: super::super::StationExecutionWitness,
    /// The Word's full producing context: its Field, exact operands (the producing material's values,
    /// not only its commit), commit, current, the opening it was entered on and its source moment by
    /// identity.
    rides: super::super::continuation::Rides,
    /// The Word's receiving anchor at each station, read in the live tick (one per receiving epoch).
    station_anchors: Vec<Vec<Rat>>,
    /// The producing constitution itself: its raw factors and receiving map, which the executed operands
    /// do not determine (a factor `F` and `−F` give the same `C = FFᵀ`, and the receiving map is not an
    /// operand).
    producing: Constitution,
    opened: Vec<EndChange>,
    opened_radius: Vec<Vec<Rat>>,
    /// Transient input binding of this one producing Word, released with the comparison. This is
    /// never retained by HeldContactVariation or replayed as a source/history carrier.
    recorded_input: Option<super::super::recording::RecordedInputBinding>,
    coupled_opening: Option<crate::hnn::physical::action::ProspectiveWorldFuture>,
}

/// A completed native passage with its admitted current differential, independently of whether
/// the transient station observer could issue a comparison. An outer error is native/J domain,
/// input or admission failure. An observer-only preflight refusal chooses one J-only passage,
/// while a later observer refusal lets the already admitted passage complete; `response: Err`
/// retains the lawful completed motion and J in either case.
/// Actual primal anchors remain available to the blind publication consumer, without replay.
#[derive(Debug)]
pub(crate) struct CompletedStationPassage {
    pub(crate) next: HeldContactVariation,
    pub(crate) response: Result<HeldRun, HnnError>,
    pub(crate) station_anchors: Vec<Vec<Rat>>,
}

impl HeldRun {
    pub(super) fn coupled_opening(&self) -> bool { self.coupled_opening.is_some() }

    /// Full delayed return; validate every extent before pairing. A coupled run
    /// binds the actual retained opening Xi/E, never a numerically authored panel.
    pub(super) fn carried_return(
        &self, held: &HeldContactVariation, opened: &[EndChange], costate: &[Rat],
    ) -> Result<OpeningContactReturn, HnnError> {
        let native = opened.first().map_or(0, |x| values(x).count());
        let world = self.response.opening_world_coordinates;
        if opened.len() != held.coordinates().len()
            || self.opened_radius.len() != opened.len()
            || costate.len() != native.checked_add(world).ok_or(HnnError::CountOverflow)?
            || opened.iter().any(|x| values(x).count() != native)
            || self.opened_radius.iter().any(|x| x.len() != native)
        { return refuse("the held return pairs its entire opening population and radii"); }
        let future = match (&self.coupled_opening, &held.world_future) {
            (None, None) if world == 0 => None,
            (Some(bound), Some(actual)) if bound == actual && actual.charts().state_extent() == world => Some(actual),
            _ => return refuse("the station costate consumes its actual native and World opening future"),
        };
        let mut result=OpeningContactReturn {
            native_costate:costate[..native].to_vec(),world_costate:costate[native..].to_vec(),
            native_carried:Vec::with_capacity(opened.len()),world_carried:Vec::with_capacity(opened.len()),
            native_radius:Vec::with_capacity(opened.len()),world_radius:Vec::with_capacity(opened.len()),
        };
        for j in 0..opened.len() {
            let center: Rat = values(&opened[j]).zip(&costate[..native]).map(|(x, mu)| x*mu).sum();
            let error: Rat = self.opened_radius[j].iter().zip(&costate[..native]).map(|(e, mu)| e*mu.abs()).sum();
            let (mut world_center,mut world_error)=(Rat::zero(),Rat::zero());
            if let Some(future) = future {
                let xi = &future.columns()[j]; let radius = &future.radii()[j];
                if xi.len() != world || radius.len() != world { return refuse("a World costate retains every opening coordinate"); }
                world_center = xi.iter().zip(&costate[native..]).map(|(x, mu)| x*mu).sum::<Rat>();
                world_error = radius.iter().zip(&costate[native..]).map(|(e, mu)| e*mu.abs()).sum::<Rat>();
            }
            result.native_carried.push(center);result.native_radius.push(error);
            result.world_carried.push(world_center);result.world_radius.push(world_error);
        }
        Ok(result)
    }
    pub(super) fn opening_radius(&self) -> &[Vec<Rat>] {
        &self.opened_radius
    }
    /// The common witness captured on the actual native Word before its first station tick.
    /// It only binds provenance; the response matrix remains this owner's numerical law.
    pub(super) fn execution_witness(&self) -> &super::super::StationExecutionWitness {
        &self.execution
    }

    /// The run's station response, as a reading.
    pub fn response(&self) -> &ContactStationResponse {
        &self.response
    }

    /// The Word's receiving anchor at each station, read in the live tick, one per receiving epoch:
    /// the primal station readings of a Word that keeps no record ([`Word::without_record`]).
    pub fn station_anchors(&self) -> &[Vec<Rat>] {
        &self.station_anchors
    }

    /// Whether this run is the live run of `word` from the held opening `opened`: the Word's execution
    /// context (Field, exact operands, commit, current, opening and source moment by identity), its
    /// clock, the same producing constitution as the Word's (raw factors and receiving map included),
    /// and the same opening columns.
    pub(super) fn binds(&self, word: &Word<'_>, opened: &[EndChange]) -> bool {
        let Some((theta, _, _, _)) = &word.native_source else {
            return false;
        };
        word.station_execution_issuance()
            .is_some_and(|execution| self.execution.witnesses(execution))
            && self.rides.binds(word)
            && &self.producing == theta
            && self.response.opened_at == word.opened_at()
            && self.opened == opened
            && word.recording.as_ref().map(super::super::recording::RecordedInputBinding::of)
                .transpose().is_ok_and(|input|input==self.recorded_input)
    }
}

/// [definition; agent-inferred, October 12] **The opening-state column law**: the Word's own signed
/// tick on a state column, with no material forcing (`O_(t+1) = T_t O_t`; the homogeneous part of
/// [`super::ContactColumns`]).
pub(super) struct OpeningColumns {
    pub(super) operands: Operands,
    /// Actual direction attempts, including a partially attempted population that refuses.
    pub(super) work: Cell<usize>,
}

impl ColumnLaw<ExecutedTick<'_>> for OpeningColumns {
    type Direction = usize;
    type Column = EndChange;
    type Error = HnnError;

    fn transport(
        &self,
        tick: &ExecutedTick<'_>,
        _coordinate: &usize,
        column: &EndChange,
    ) -> Result<EndChange, HnnError> {
        self.work.set(
            self.work
                .get()
                .checked_add(1)
                .ok_or(HnnError::CountOverflow)?,
        );
        crate::hnn::prediction::physical_signed_tick_driven(
            &self.operands,
            column,
            tick.clock,
            None,
            tick.recorded,
        )
    }
}

/// One unit column per coordinate of `shape`, in [`super::values`] order, in its pump frame.
pub(super) fn unit_columns(shape: &EndChange) -> Vec<EndChange> {
    let zero = zeroed(shape);
    let count = values(&zero).count();
    (0..count)
        .map(|i| {
            let mut column = zero.clone();
            let entry = column
                .storage
                .iter_mut()
                .flatten()
                .chain(column.arrivals.iter_mut().flatten().flatten())
                .chain(column.states.iter_mut().flatten().flatten())
                .chain(column.resonators.iter_mut().flatten().flatten().flatten())
                .nth(i)
                .expect("a coordinate of the shape");
            *entry = Rat::from_integer(1.into());
            column
        })
        .collect()
}

/// [definition; agent-inferred, October 12; the ring columns record §2] **One column's station
/// reading** at the tick it enters: the receiving anchor's tangent `δv = ŵ_s δs + Σ_a ŵ_a δa` from
/// the column's storage and arrivals at the receiving ring, under the tick's own junction weights,
/// rotated by the current's lift and read through the producing receiving map. The one station
/// read of every population (held, opening-state and element columns).
pub(super) fn station_read(
    field: &Field,
    operands: &Operands,
    ring: usize,
    map: &ExactRatMatrix,
    current: &Current,
    chi: &EndChange,
) -> Result<Vec<Rat>, HnnError> {
    let incoming: Vec<_> = operands
        .incident(ring)
        .iter()
        .map(|&a| chi.arrivals[a][operands.end_slot(a, ring)].as_slice())
        .collect();
    let anchor = participation(operands.weights(ring), &chi.storage[ring], &incoming)?;
    Ok(map.apply(&field.ring(ring).rotate(&anchor, &current.lift()[ring]))?)
}

fn station_radius_read(
    field: &Field,
    operands: &Operands,
    ring: usize,
    map: &ExactRatMatrix,
    current: &Current,
    packed: &super::integral::IntegralEndChange,
) -> Result<Vec<Rat>, HnnError> {
    station_radius_values_read(field,operands,ring,map,current,&packed.shape,&packed.decoded_radius())
}

pub(super) fn station_radius_values_read(
    field:&Field, operands:&Operands, ring:usize, map:&ExactRatMatrix, current:&Current,
    shape:&EndChange, error:&[Rat],
) -> Result<Vec<Rat>,HnnError> {
    if values(shape).count()!=error.len() {
        return refuse("a station radius reads every actual state coordinate");
    }
    let mut radius = shape.clone();
    for (slot, value) in super::rebase::values_mut(&mut radius).zip(error.iter().cloned()) {
        *slot = value;
    }
    let weights = operands.weights(ring);
    let mut anchor = vec![Rat::zero(); radius.storage[ring].len()];
    for (x, w) in anchor.iter_mut().zip(&radius.storage[ring]) {
        *x += weights[0].abs() * w;
    }
    for (index, &contact) in operands.incident(ring).iter().enumerate() {
        let arrival = &radius.arrivals[contact][operands.end_slot(contact, ring)];
        for (x, w) in anchor.iter_mut().zip(arrival) {
            *x += weights[index + 1].abs() * w;
        }
    }
    let width = field.ring(ring).width();
    let mut rotation = vec![vec![Rat::zero(); width]; width];
    for j in 0..width {
        let mut basis = vec![Rat::zero(); width];
        basis[j] = integer(1);
        for (i, value) in field
            .ring(ring)
            .rotate(&basis, &current.lift()[ring])
            .into_iter()
            .enumerate()
        {
            rotation[i][j] = value.abs();
        }
    }
    let rotated = ExactRatMatrix::shaped(width, width, rotation)?.apply(&anchor)?;
    let absolute_map = ExactRatMatrix::shaped(
        map.rows(),
        map.columns(),
        (0..map.rows())
            .map(|i| {
                (0..map.columns())
                    .map(|j| map.get(i, j).map(|x| x.abs()))
                    .collect::<Result<Vec<_>, _>>()
            })
            .collect::<Result<Vec<_>, _>>()?,
    )?;
    Ok(absolute_map.apply(&rotated)?)
}

/// Exact sufficient enclosure of the squared norm in the declared coordinate metrics.
/// Both ends are ratios. This has no finite admission authority.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StationResponseReading {
    pub station_ticks: Vec<usize>,
    pub coordinates: Vec<ContactCoordinate>,
    pub matrix: ExactRatMatrix,
    pub radius_matrix: ExactRatMatrix,
    pub lower_squared: Rat,
    pub upper_squared: Rat,
    pub schur_squared: Rat,
    pub frobenius_squared: Rat,
    pub spectral_squared: Rat,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StationDirectionReading {
    pub parameter_squared: Rat,
    pub receiving_squared: Rat,
    pub gain_squared: Rat,
    pub response: Vec<Rat>,
    pub response_radius: Vec<Rat>,
}

fn squared_values(values: &[Rat]) -> Rat {
    values.iter().map(|x| x * x).sum()
}

impl StationResponseReading {
    /// Exact gain on the SUPPLIED coordinate direction, not a favorable finite trial.
    pub fn directional(&self, direction: &[Rat]) -> Result<StationDirectionReading, HnnError> {
        let response = self.matrix.apply(direction)?;
        let parameter_squared = squared_values(direction);
        if parameter_squared.is_zero() {
            return refuse("a zero parameter direction has no defined gain ratio");
        }
        let absolute = ExactRatMatrix::shaped(
            self.matrix.rows(),
            self.matrix.columns(),
            (0..self.matrix.rows())
                .map(|i| {
                    (0..self.matrix.columns())
                        .map(|j| self.matrix.get(i, j).map(|x| x.abs()))
                        .collect::<Result<Vec<_>, _>>()
                })
                .collect::<Result<Vec<_>, _>>()?,
        )?;
        let response_radius = self
            .radius_matrix
            .apply(&direction.iter().map(|x| x.abs()).collect::<Vec<_>>())?;
        let bound = absolute.apply(&direction.iter().map(|x| x.abs()).collect::<Vec<_>>())?;
        let upper_value = bound
            .iter()
            .zip(&response_radius)
            .map(|(x, e)| (x + e) * (x + e))
            .sum::<Rat>()
            / &parameter_squared;
        let receiving_squared = squared_values(&response);
        let gain_squared = &receiving_squared / &parameter_squared;
        if upper_value > self.upper_squared {
            return refuse(
                "the actual directional response stays within its certified point-operator norm",
            );
        }
        Ok(StationDirectionReading {
            parameter_squared,
            receiving_squared,
            gain_squared,
            response,
            response_radius,
        })
    }
}

impl ContactStationResponse {
    /// Independent test reading of the actual opening response, without its costate consumer.
    #[cfg(test)]
    pub(super) fn opening_matrix(&self) -> &ExactRatMatrix {
        &self.opening
    }

    /// Restrict only the observer's actual compared station partition.
    pub fn select(&self, compared: &[bool]) -> Result<StationResponseReading, HnnError> {
        if compared.len() != self.station_ticks.len() {
            return refuse("a realized response reads its complete producing station partition");
        }
        let mut rows = Vec::new();
        let mut radius_rows = Vec::new();
        let mut station_ticks = Vec::new();
        for (station, selected) in compared.iter().enumerate() {
            if !selected {
                continue;
            }
            station_ticks.push(self.station_ticks[station]);
            for coordinate in 0..self.rows_per_station {
                let row = station * self.rows_per_station + coordinate;
                rows.push(
                    (0..self.matrix.columns())
                        .map(|j| self.matrix.get(row, j).cloned())
                        .collect::<Result<Vec<_>, _>>()?,
                );
                radius_rows.push(match &self.radius_matrix {
                    Some(radius) => (0..radius.columns())
                        .map(|j| radius.get(row, j).cloned())
                        .collect::<Result<Vec<_>, _>>()?,
                    None => vec![Rat::zero(); self.matrix.columns()],
                });
            }
        }
        let matrix = ExactRatMatrix::shaped(rows.len(), self.coordinates.len(), rows)?;
        let radius_matrix =
            ExactRatMatrix::shaped(radius_rows.len(), self.coordinates.len(), radius_rows)?;
        let mut bound_rows = Vec::new();
        for i in 0..matrix.rows() {
            let mut row = Vec::new();
            for j in 0..matrix.columns() {
                row.push(matrix.get(i, j)?.abs() + radius_matrix.get(i, j)?);
            }
            bound_rows.push(row);
        }
        let bound_matrix = ExactRatMatrix::shaped(matrix.rows(), matrix.columns(), bound_rows)?;
        let (column, row) = schur_norms(&bound_matrix);
        let schur_squared = column * row;
        let frobenius_squared = squared_values(bound_matrix.entries());
        let spectral = spectral_norm(
            bound_matrix.rows(),
            bound_matrix.columns(),
            bound_matrix.entries(),
        );
        let spectral_squared = &spectral * &spectral;
        let upper_squared = schur_squared
            .clone()
            .min(frobenius_squared.clone())
            .min(spectral_squared.clone());
        // Each basis vector is unit in the declared raw coordinate chart.
        let mut lower_squared = Rat::zero();
        for j in 0..matrix.columns() {
            let mut lower = Vec::with_capacity(matrix.rows());
            for i in 0..matrix.rows() {
                lower.push((matrix.get(i, j)?.abs() - radius_matrix.get(i, j)?).max(Rat::zero()));
            }
            lower_squared = lower_squared.max(squared_values(&lower));
        }
        if lower_squared > upper_squared {
            return refuse("the realized station operator's exact norm enclosure is consistent");
        }
        Ok(StationResponseReading {
            station_ticks,
            coordinates: self.coordinates.clone(),
            matrix,
            radius_matrix,
            lower_squared,
            upper_squared,
            schur_squared,
            frobenius_squared,
            spectral_squared,
        })
    }

    /// The same receiving covector returns through ALL raw material columns.
    /// A consuming comparison checks this against its independent current+delayed adjoint.
    pub fn pullback(&self, covector: &RatioCovector) -> Result<Vec<Rat>, HnnError> {
        if covector.logits().len() != self.station_ticks.len()
            || covector
                .logits()
                .iter()
                .any(|x| x.len() != self.rows_per_station)
        {
            return refuse("the realized response and ratio use the same complete receiving chart");
        }
        Ok(self
            .matrix
            .transpose()?
            .apply(&covector.logits().concat())?)
    }

    pub fn pullback_radius(&self, covector: &RatioCovector) -> Result<Vec<Rat>, HnnError> {
        if covector.logits().len() != self.station_ticks.len()
            || covector
                .logits()
                .iter()
                .any(|x| x.len() != self.rows_per_station)
        {
            return refuse(
                "the realized radius response and ratio use the same complete receiving chart",
            );
        }
        let flat = covector
            .logits()
            .concat()
            .iter()
            .map(|x| x.abs())
            .collect::<Vec<_>>();
        match &self.radius_matrix {
            Some(radius) => Ok(radius.transpose()?.apply(&flat)?),
            None => Ok(vec![Rat::zero(); self.coordinates.len()]),
        }
    }

    /// [definition; agent-inferred, October 12] **The opening costate** `μ_open = A(O)ᵀg`: the same
    /// receiving covector through the opening-state population's rows, one entry per opening
    /// coordinate in [`super::values`] order. Its pairing with the held opening columns is the delayed
    /// return, and [`Self::pullback`] less that pairing is the within-Word return.
    pub fn opening_costate(&self, covector: &RatioCovector) -> Result<Vec<Rat>, HnnError> {
        if covector.logits().len() != self.station_ticks.len()
            || covector
                .logits()
                .iter()
                .any(|x| x.len() != self.rows_per_station)
        {
            return refuse("the realized response and ratio use the same complete receiving chart");
        }
        Ok(self
            .opening
            .transpose()?
            .apply(&covector.logits().concat())?)
    }

    /// Independent forward-tangent/adjoint consuming square, checked exactly.
    pub fn check_pullback(&self, covector: &RatioCovector, total: &[Rat]) -> Result<(), HnnError> {
        if self.pullback(covector)? != total {
            return refuse(
                "the actual station response transposes to the same current-plus-delayed material covector",
            );
        }
        Ok(())
    }
}

impl HeldContactVariation {
    /// Keep the existing declared limits; no diagnostic cap is raised after a run.
    pub(crate) fn station_response_budget(&self) -> StationResponseBudget {
        StationResponseBudget {
            ratios: self.budget.ratios,
            bits: self.budget.bits,
        }
    }

    /// [definition; agent-inferred, October 11] **The Word runs with the columns and the station
    /// observation advancing in its live tick** ([`HeldContactVariation::run_live`]): the one
    /// native producing Word, exactly the original admitted column-ticks and a declared transient
    /// matrix. At each compared station's tick the observation reads the columns entering that tick
    /// (the anchor's tangent `δv = ŵ_s δs + Σ_a ŵ_a δa` and its receiving read), before they advance
    /// through it, from the tick's own operands. Current source/preparation and observer
    /// coefficients are held fixed; differentiating action selection, observation, R updates or
    /// incoming remainders needs their own join.
    pub(crate) fn run_with_station_response(
        &self,
        word: &mut Word<'_>,
        opened: &[EndChange],
        phases: &ReceivingPhases,
        budget: StationResponseBudget,
    ) -> Result<(Self, HeldRun), HnnError> {
        let completed = self.run_with_station_response_preserving(word, opened, phases, budget)?;
        Ok((completed.next, completed.response?))
    }

    pub(crate) fn run_with_station_response_preserving(
        &self,
        word: &mut Word<'_>,
        opened: &[EndChange],
        phases: &ReceivingPhases,
        budget: StationResponseBudget,
    ) -> Result<CompletedStationPassage, HnnError> {
        self.run_with_station_response_with(word, opened, phases, budget, |word, hook| {
            word.run_live(phases.junction_steps(), hook)
        })
    }

    /// The same receiving observation and total/held columns beside actual recording pressures.
    /// Fetching input never creates a new receiver section: this runs exactly the declared Word.
    pub(crate) fn run_recorded_with_station_response(
        &self,
        word: &mut Word<'_>,
        opened: &[EndChange],
        phases: &ReceivingPhases,
        budget: StationResponseBudget,
        wave: &crate::hnn::wave::MatchedWave,
        from: usize,
    ) -> Result<(Self, HeldRun), HnnError> {
        let completed = self.run_recorded_with_station_response_preserving(
            word, opened, phases, budget, wave, from,
        )?;
        Ok((completed.next, completed.response?))
    }

    pub(crate) fn run_recorded_with_station_response_preserving(
        &self,
        word: &mut Word<'_>,
        opened: &[EndChange],
        phases: &ReceivingPhases,
        budget: StationResponseBudget,
        wave: &crate::hnn::wave::MatchedWave,
        from: usize,
    ) -> Result<CompletedStationPassage, HnnError> {
        let end = from
            .checked_add(phases.junction_steps())
            .ok_or(HnnError::CountOverflow)?;
        if end > wave.samples().len() || word.recording.is_none() {
            return refuse("a recorded station response consumes its actual bound pressure extent");
        }
        self.run_with_station_response_with(word, opened, phases, budget, |word, hook| {
            for sample in from..end {
                word.receive_recorded_with(wave, sample, Some(&mut *hook))?;
            }
            Ok(())
        })
    }

    /// A declared matched free termination advances the same recorded conditional law without
    /// constructing a pressure input or replaying a previous passage. Its boundary kind is bound
    /// before the common execution issuance, separately from numerical zero incident amplitude.
    pub(crate) fn run_recorded_free_with_station_response_preserving(
        &self,
        word: &mut Word<'_>,
        opened: &[EndChange],
        phases: &ReceivingPhases,
        budget: StationResponseBudget,
    ) -> Result<CompletedStationPassage, HnnError> {
        word.declare_recorded_free_termination()?;
        self.run_with_station_response_with(word, opened, phases, budget, |word, hook| {
            for _ in 0..phases.junction_steps() {
                word.receive_recorded_free_with(Some(&mut *hook))?;
            }
            Ok(())
        })
    }

    /// The same live observer/cut owner with the held finite population realized
    /// by its declared device. `None` is the Word's typed free termination.
    pub(crate) fn run_recorded_station_response_realized(
        &self, word: &mut Word<'_>, opened: &[EndChange], phases: &ReceivingPhases,
        budget: StationResponseBudget, input: Option<(&crate::hnn::wave::MatchedWave, usize)>,
        realization: &mut dyn super::ConditionalColumnRealization,
    ) -> Result<CompletedStationPassage, HnnError> {
        if realization.realizes_physical_sections() {
            if !realization.realizes_station_sections() {
                return refuse("this physical realization declares its actual station-section capability before motion");
            }
            return self.run_recorded_physical_station_response(word,opened,phases,budget,input,realization);
        }
        let end = input.map(|(wave, from)| {
            let end = from.checked_add(phases.junction_steps()).ok_or(HnnError::CountOverflow)?;
            if end > wave.samples().len() || word.recording.is_none() {
                return refuse("a realized recorded station response consumes its actual pressure extent");
            }
            Ok(end)
        }).transpose()?;
        if input.is_none() { word.declare_recorded_free_termination()?; }
        self.run_with_station_response_realization(word, opened, phases, budget, |word, hook| {
            if let Some((wave, from)) = input {
                for sample in from..end.expect("checked supplied span") {
                    word.receive_recorded_with(wave, sample, Some(&mut *hook))?;
                }
            } else {
                for _ in 0..phases.junction_steps() {
                    word.receive_recorded_free_with(Some(&mut *hook))?;
                }
            }
            Ok(())
        }, Some(realization))
    }

    fn run_recorded_physical_station_response(&self,word:&mut Word<'_>,opened:&[EndChange],
        phases:&ReceivingPhases,budget:StationResponseBudget,
        input:Option<(&crate::hnn::wave::MatchedWave,usize)>,realization:&mut dyn ConditionalColumnRealization)
        ->Result<CompletedStationPassage,HnnError> {
        let steps=phases.junction_steps();
        let mut packet=self.recorded_physical_packet(word,steps,phases,opened,input)?;
        let prepared=self.prepare_recorded_cohort_stations(word,&mut packet,opened,phases,budget)?;
        let (next,samples)=self.execute_recorded_physical_packet(word,steps,&packet,realization)?;
        let samples=samples.ok_or(HnnError::Unadmitted {
            reason:"an acknowledged station section returns its actual declared crossings" })?;
        self.finish_recorded_cohort_stations(word,&packet,prepared,next,samples)
    }

    /// Chosen BEFORE any movement when only the transient observer is unadmitted. The same
    /// executor advances native motion and J exactly once, reading its primal station anchors;
    /// no opening-state population, matrix or comparison issuance is allocated or attempted.
    /// Errors from the actual native/J executor remain outer errors, never observer fallback.
    fn run_without_station_observer(
        &self,
        word: &mut Word<'_>,
        opened: &[EndChange],
        phases: &ReceivingPhases,
        refusal: HnnError,
        execute: impl FnOnce(&mut Word<'_>, &mut TickHook<'_>) -> Result<(), HnnError>,
        realization: Option<&mut dyn super::ConditionalColumnRealization>,
    ) -> Result<CompletedStationPassage, HnnError> {
        let mut station_anchors = Vec::with_capacity(phases.aperture());
        let next = self.run_live_with_column_realization_work(
            word,
            phases.junction_steps(),
            opened,
            |_| false,
            |tick, _| {
                if tick.index >= phases.first_epoch() && tick.index <= phases.last_epoch() {
                    station_anchors.push(tick.anchors.get(phases.ring()).cloned().ok_or(
                        HnnError::Unadmitted {
                            reason: "the live tick reads its receiving ring's anchor",
                        },
                    )?);
                }
                Ok(0)
            },
            execute,
            realization,
        )?;
        Ok(CompletedStationPassage {
            next,
            response: Err(refusal),
            station_anchors,
        })
    }

    fn run_with_station_response_with(
        &self,
        word: &mut Word<'_>,
        opened: &[EndChange],
        phases: &ReceivingPhases,
        budget: StationResponseBudget,
        execute: impl FnOnce(&mut Word<'_>, &mut TickHook<'_>) -> Result<(), HnnError>,
    ) -> Result<CompletedStationPassage, HnnError> {
        self.run_with_station_response_realization(word, opened, phases, budget, execute, None)
    }

    fn run_with_station_response_realization(
        &self, word: &mut Word<'_>, opened: &[EndChange], phases: &ReceivingPhases,
        budget: StationResponseBudget,
        execute: impl FnOnce(&mut Word<'_>, &mut TickHook<'_>) -> Result<(), HnnError>,
        realization: Option<&mut dyn super::ConditionalColumnRealization>,
    ) -> Result<CompletedStationPassage, HnnError> {
        if word.ticks() != 0
            || word.station_execution_issuance().is_some()
            || phases.ring() >= word.field.rings().len()
            || word.field.first_epoch(phases.ring()) != Some(phases.first_epoch())
            || !phases.is_declared_restriction(word.field)?
        {
            return refuse(
                "a station response consumes the actual full opening differential and native crossings",
            );
        }
        let field = word.field;
        let opened_at = word.opened_at();
        // The Word's full producing context, read at its unrun opening.
        let rides = super::super::continuation::Rides::of(word)?;
        let (_, current, _, _) = word.native_source.as_ref().ok_or(HnnError::Unadmitted {
            reason: "a station response keeps its actual native producing material/current",
        })?;
        let current = current.clone();
        // The Word's producing material is this variation's: `run_live` refuses any other.
        let theta = &self.producing;
        if FieldMaterial::receiving_carrier(theta, phases.ring()) != ReceivingCarrier::Anchor {
            return refuse(
                "a variable/non-anchor observer supplies its own coefficient differential",
            );
        }
        let map = FieldMaterial::receiving_map(theta, phases.ring()).ok_or(
            HnnError::MissingReceivingMap {
                ring: phases.ring(),
            },
        )?;
        if map.columns() != field.ring(phases.ring()).width()
            || map.rows()
                != field
                    .alphabet()
                    .checked_mul(2)
                    .ok_or(HnnError::CountOverflow)?
        {
            return refuse("the realized station response keeps its producing receiving map shape");
        }
        let rows_per_station = map.rows();
        let rows = phases
            .aperture()
            .checked_mul(rows_per_station)
            .ok_or(HnnError::CountOverflow)?;
        let parameters = self.coordinates().len();
        // The opening-state population: one homogeneous unit column per opening coordinate, counted
        // here and allocated only after the extent and column-tick admissions below.
        if opened.is_empty() || opened != self.opened(word)?.as_slice() {
            return refuse("a station observer consumes its actual full opening differential");
        }
        let coordinates = values(&opened[0]).count();
        // Native J must be admitted independently. An unavailable O/matrix observation cannot
        // turn a native admission failure into a completed passage or silently clear J.
        self.admit_ticks(phases.junction_steps())?;
        // Two matrices: the held total's `A(J)` and the opening state's `A(O)`.
        let held_multiplier = if self.finite_error_future.is_some() {
            2
        } else {
            1
        };
        let held_columns = parameters.checked_mul(held_multiplier);
        let extent = held_columns
            .and_then(|n| n.checked_add(coordinates))
            .and_then(|n| n.checked_mul(rows));
        match extent {
            Some(extent) if extent <= budget.ratios => {}
            Some(_) => return self.run_without_station_observer(
                word,
                opened,
                phases,
                HnnError::Unadmitted {
                    reason: "the realized response exceeds its predeclared transient matrix extent",
                },
                execute,
                realization,
            ),
            None => {
                return self.run_without_station_observer(
                    word,
                    opened,
                    phases,
                    HnnError::CountOverflow,
                    execute,
                    realization,
                );
            }
        }
        // [definition; agent-inferred, October 12; the held comparison's live-columns record §3]
        // **The opening-state population** `O`: one unit column per coordinate of the Word's opening
        // (`O_0 = e_i`, `O_(t+1) = T_t O_t`, the Word's own signed tick with no material forcing),
        // advanced beside the held `J` in the same live tick, read at the same stations, and released
        // with the run. `A(O)ᵀg` is the opening costate `μ_open`, exactly, so the delayed return is
        // `⟨μ_open, J_open⟩` and the opening dual is read, not bounded. Its column-ticks are counted with
        // the held population's against the declared budget.
        let steps = phases.junction_steps();
        let both = parameters
            .checked_add(coordinates)
            .and_then(|n| n.checked_mul(steps))
            .and_then(|n| n.checked_add(self.reading.column_ticks));
        match both {
            Some(both) if both <= self.budget.column_ticks => {}
            Some(_) => return self.run_without_station_observer(word, opened, phases,
                HnnError::Unadmitted {
                    reason: "the held and opening-state columns exceed their fixed column-tick budget",
                }, execute, realization),
            None => return self.run_without_station_observer(word, opened, phases,
                HnnError::CountOverflow, execute, realization),
        }
        let law = OpeningColumns {
            operands: word.operands.clone().unsplit()?,
            work: Cell::new(0),
        };
        let mut opening_state =
            TickColumns::new((0..coordinates).collect(), unit_columns(&opened[0]))?;
        let mut entries = vec![vec![Rat::zero(); parameters]; rows];
        let mut radius_entries = self
            .finite_error_future
            .as_ref()
            .map(|_| vec![vec![Rat::zero(); parameters]; rows]);
        let mut opening_rows = vec![vec![Rat::zero(); coordinates]; rows];
        // The Word's own receiving anchor at each station, read in the live tick: what its record
        // would hold at that tick (`Word::anchor`), and the only station reading a live Word has.
        let mut station_anchors: Vec<Vec<Rat>> = Vec::with_capacity(phases.aperture());
        // The channel windows are decided at the opening, from its support (never the cut end's).
        let support = word
            .native_source
            .as_ref()
            .map(|(_, _, _, support)| support.clone())
            .ok_or(HnnError::Unadmitted {
                reason: "a station response keeps its actual native producing material/current",
            })?;
        let diamond = Diamond::opened(field, phases, &support);
        let half_h = field.step() / integer(2);
        let mut sums: Vec<Option<[Rat; 3]>> = vec![None; field.contacts().len()];
        let station_ticks = phases
            .epochs()
            .map(|t| opened_at.checked_add(t).ok_or(HnnError::CountOverflow))
            .collect::<Result<Vec<_>, _>>()?;
        let mut observer_error = None;
        let observer_live = Cell::new(true);
        // The common provenance owner captures THIS physical opening before movement. The
        // native Word installs it lazily, so a blind run does not allocate an observation
        // issuance. It names the actual opening state/remainders, not an empty ticket or a
        // context hash; the response's numerical law still comes from the live columns below.
        let execution = word.issue_station_execution(phases)?;
        let opened_radius = self
            .opened_packed(word)?
            .iter()
            .map(super::integral::IntegralEndChange::decoded_radius)
            .collect::<Vec<_>>();
        let next = self.run_live_with_column_realization_work(
            word,
            steps,
            opened,
            |tick| {
                observer_live.get()
                    && tick.index >= phases.first_epoch()
                    && tick.index <= phases.last_epoch()
            },
            |tick, columns| {
                let t = tick.index;
                // These are primal station readings, independently of the transient O/matrix
                // observer's admission. A missing native anchor remains a physical-structure error.
                if t >= phases.first_epoch() && t <= phases.last_epoch() {
                    station_anchors.push(tick.anchors.get(phases.ring()).cloned().ok_or(
                        HnnError::Unadmitted {
                            reason: "the live tick reads its receiving ring's anchor",
                        },
                    )?);
                }
                let work_before = law.work.get();
                if observer_error.is_none() {
                    let observed = (|| -> Result<(), HnnError> {
                    for (a, sum) in sums.iter_mut().enumerate() {
                        if !diamond.channel_window(field, a, t) {
                            continue;
                        }
                        let [u, w] = &tick.contact_states[a];
                        let omega = &tick.contact_midpoints[a];
                        let slip = sub(w, omega);
                        let strain = add(u, &omega.iter().map(|x| x * &half_h).collect::<Vec<_>>());
                        let terms = [dot(&slip, &slip), dot(&strain, &strain), dot(omega, omega)];
                        let total =
                            sum.get_or_insert_with(|| [Rat::zero(), Rat::zero(), Rat::zero()]);
                        for (total, term) in total.iter_mut().zip(terms) {
                            *total += term;
                        }
                    }
                    if t >= phases.first_epoch() && t <= phases.last_epoch() {
                        let packed = columns.ok_or(HnnError::Unadmitted {
                            reason: "a station response demands packed-column decoding only at an actual station tick",
                        })?;
                        let columns = packed.iter().map(super::integral::IntegralEndChange::decode).collect::<Vec<_>>();
                        let row_offset = (t - phases.first_epoch()) * rows_per_station;
                        // Each population's columns entering the station's tick, read through the anchor.
                        let read_into = |columns: &[EndChange],
                                         rows: &mut Vec<Vec<Rat>>|
                         -> Result<(), HnnError> {
                            for (j, chi) in columns.iter().enumerate() {
                                let read = station_read(
                                    tick.field,
                                    tick.operands,
                                    phases.ring(),
                                    map,
                                    &current,
                                    chi,
                                )?;
                                for (i, value) in read.into_iter().enumerate() {
                                    rows[row_offset + i][j] = value;
                                }
                            }
                            Ok(())
                        };
                        read_into(&columns, &mut entries)?;
                        if let Some(radius_rows) = radius_entries.as_mut() {
                            for (j, column) in packed.iter().enumerate() {
                                if !column.has_radius() { continue; }
                                let read = station_radius_read(
                                    tick.field,
                                    tick.operands,
                                    phases.ring(),
                                    map,
                                    &current,
                                    column,
                                )?;
                                for (i, value) in read.into_iter().enumerate() {
                                    radius_rows[row_offset + i][j] = value;
                                }
                            }
                        }
                        read_into(opening_state.columns(), &mut opening_rows)?;
                    }
                    Ok(())
                    })();
                    if let Err(error) = observed {
                        observer_live.set(false);
                        observer_error = Some(error);
                    }
                }
                // O is the station observer's native opening population. It follows every
                // actual tick, including ticks after its station reads have refused.
                if let Err(error) = opening_state.advance(&law, tick) {
                    observer_live.set(false);
                    if observer_error.is_none() {
                        observer_error = Some(error);
                    }
                }
                // Charge direction attempts preceding an observer refusal; the actual primal/J
                // tick and the opening population continue through the declared full passage.
                Ok(law.work.get() - work_before)
            },
            execute,
            realization,
        )?;
        // All actual observer work has already joined J's admitted metadata in the live ticks.
        // These remaining failures belong to the transient response, never to native/J replay.
        let response = (|| -> Result<HeldRun, HnnError> {
            if let Some(error) = observer_error {
                return Err(error);
            }
            let matrix = ExactRatMatrix::shaped(rows, parameters, entries)?;
            let radius_matrix = radius_entries
                .map(|entries| ExactRatMatrix::shaped(rows, parameters, entries))
                .transpose()?;
            let opening = ExactRatMatrix::shaped(rows, coordinates, opening_rows)?;
            let mut matrix_bits = 0u64;
            for x in matrix
                .entries()
                .iter()
                .chain(radius_matrix.iter().flat_map(|matrix| matrix.entries()))
                .chain(opening.entries())
            {
                matrix_bits = matrix_bits
                    .checked_add(x.numer().bits())
                    .and_then(|n| n.checked_add(x.denom().bits()))
                    .ok_or(HnnError::CountOverflow)?;
            }
            if matrix_bits > budget.bits {
                return refuse(
                    "the realized response exceeds its predeclared exact matrix bit budget",
                );
            }
            let window_energies = sums
                .into_iter()
                .enumerate()
                .map(|(a, sum)| sum.filter(|_| diamond.retains(field, Locus::Channel(a))))
                .collect();
            let response = ContactStationResponse {
                producing_commit: theta.commit(),
                current,
                opened_at,
                receiver: phases.ring(),
                grain: phases.grain(),
                station_ticks,
                coordinates: self.coordinates().to_vec(),
                matrix,
                radius_matrix,
                matrix_bits,
                rows_per_station,
                window_energies,
                opening,
                opening_world_coordinates: 0,
            };
            Ok(HeldRun {
                response,
                execution,
                rides,
                station_anchors: station_anchors.clone(),
                producing: self.producing.clone(),
                opened: opened.to_vec(),
                opened_radius,
                coupled_opening: None,
                recorded_input: word.recording.as_ref()
                    .map(super::super::recording::RecordedInputBinding::of).transpose()?,
            })
        })();
        Ok(CompletedStationPassage {
            next,
            response,
            station_anchors,
        })
    }
}

#[cfg(test)]
pub(super) mod tests {
    use super::*;
    use crate::compression::landmark::context::{BaseMeasure, StopPrior};
    use crate::geometry::{RatVec3, screw::ScrewGenerator};
    use crate::hnn::constitution::CAMPAIGN_ONE_BUDGET;
    use crate::hnn::field::{
        ContactDeclaration, CribDeclaration, FieldDeclaration, ReceiverDeclaration, RingDeclaration,
    };
    use crate::hnn::ratio::{Faces, TargetPhases};
    use crate::hnn::ring::{PumpDeclaration, PumpStep, ResonatorMaterial};
    use crate::hnn::wave::MatchedWave;
    use crate::holon::parametron::Carrier;
    use crate::ratio::{integer, rat};
    use num_bigint::BigInt;
    use num_traits::{One, Zero};
    use std::sync::Arc;

    /// A physical-law fixture, not an acquired task solution or a proposed admission policy.
    /// Its single complex contact has exactly twelve raw C/K/D factor coordinates.
    pub(in crate::hnn::word::variation) fn fixture() -> (Field, Constitution, Current) {
        let ring = |source| RingDeclaration {
            period: 2,
            screw: ScrewGenerator::new(RatVec3::from_i64(0, 0, 1), RatVec3::zero()),
            placements: (0..2)
                .map(|node| FieldDeclaration::quarter_turn(node, 2))
                .collect(),
            lock: if source { vec![0, 1] } else { Vec::new() },
            reflector: vec![0, 1],
            admittance: integer(2),
            initial: 0,
        };
        let field = Field::declare(
            FieldDeclaration {
                rings: vec![ring(true), ring(false)],
                contacts: vec![ContactDeclaration {
                    from: 0,
                    to: 1,
                    channel: vec![(0, 0)],
                    admittance: integer(2),
                    exponent: integer(0),
                }],
                loops: Vec::new(),
                sources: vec![0],
                offsets: Vec::new(),
                alphabet: 2,
                step: integer(1),
                exponent_grain: 1,
                receivers: vec![ReceiverDeclaration {
                    ring: 1,
                    aperture: 2,
                    tolerance: rat(1, 16),
                    depth: 2,
                    prior: StopPrior::half(),
                    mass: 1,
                    base: BaseMeasure::Even,
                    receiving_prior: 0,
                }],
                crib: CribDeclaration {
                    window: 16,
                    offset: 1,
                },
                population: 1 << 16,
                lattice: Default::default(),
            }
            .by_lattice_rule(),
        )
        .unwrap();
        let factor = ExactRatMatrix::identity(2).unwrap();
        let mut theta = Constitution::initial(&field, CAMPAIGN_ONE_BUDGET)
            .unwrap()
            .with_channel(0, factor.clone(), factor.clone(), factor)
            .unwrap()
            .with_ports(1, None, None, Some(ExactRatMatrix::identity(4).unwrap()))
            .unwrap();
        for g in 0..2 {
            theta = theta
                .with_ring_resonator(
                    &field,
                    g,
                    ResonatorMaterial::new(
                        ExactRatMatrix::identity(4).unwrap(),
                        ExactRatMatrix::identity(4).unwrap().scaled(&rat(1, 8)),
                        ExactRatMatrix::identity(4).unwrap().scaled(&rat(1, 16)),
                        Some(
                            PumpDeclaration::new(
                                rat(1, 16),
                                Carrier::at(&rat(1, 2)),
                                PumpStep::Half,
                            )
                            .unwrap(),
                        ),
                    )
                    .unwrap(),
                )
                .unwrap();
        }
        let current = Current::at(&field, vec![BigInt::from(0), BigInt::from(1)]).unwrap();
        (field, theta, current)
    }

    #[test]
    fn recorded_station_run_cannot_bind_a_word_with_different_actual_pressure() {
        let (field, theta, current) = fixture();
        let identity = ExactRatMatrix::identity(field.ring(0).width()).unwrap();
        let theta = theta
            .with_ring_resonator(
                &field,
                0,
                ResonatorMaterial::new(
                    identity.clone(),
                    identity.scaled(&rat(1, 8)),
                    identity.scaled(&rat(1, 16)),
                    None,
                )
                .unwrap(),
            )
            .unwrap();
        let source = Arc::new(SourceMoment::open(&field, &current));
        let make = || {
            let ops = Operands::at_cut(&field, &theta, &current).unwrap();
            let storage = EndChange::rest(&field, &ops).storage;
            let mut word = Word::on_operands(&field, ops, storage).unwrap();
            word.admit_recording(0, 0, Some(Lattice::new(12))).unwrap();
            let support = word.change().unwrap().support(&field);
            word.native_source = Some((theta.clone(), current.clone(), source.clone(), support));
            word
        };
        let mut produced = make();
        let mut different = make();
        let phases =
            ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
        let shape = produced.change().unwrap();
        let state_coordinates = values(&shape).count();
        let parameters = 12;
        let rows = phases.aperture() * 4;
        let held = HeldContactVariation::begin_on_word(
            &produced,
            VariationBudget {
                ratios: (parameters * state_coordinates)
                    .max((parameters + state_coordinates) * rows),
                bits: CAMPAIGN_ONE_BUDGET,
                column_ticks: (parameters + state_coordinates) * phases.junction_steps(),
            },
            ContactVariationAction::RealizedFactorTranslation,
        )
        .unwrap();
        let opened = held.opened(&produced).unwrap();
        let port = produced.operands.resonators()[0].as_ref().unwrap();
        let matched = |pressure: Rat| {
            MatchedWave::new(
                port.admittance().clone(),
                port.hop().clone(),
                vec![pressure; phases.junction_steps()],
            )
            .unwrap()
        };
        let a = matched(rat(3, 8));
        let b = matched(rat(-1, 4));
        let (_, run) = held
            .run_recorded_with_station_response(
                &mut produced,
                &opened,
                &phases,
                held.station_response_budget(),
                &a,
                0,
            )
            .unwrap();
        for sample in 0..phases.junction_steps() {
            different.receive_recorded(&b, sample).unwrap();
        }
        assert!(
            run.rides.binds(&different),
            "context/declaration identity alone is insufficient"
        );
        assert!(run.binds(&produced, &opened));
        assert!(!run.binds(&different, &opened));
    }

    #[test]
    fn a_postpassage_observer_refusal_preserves_actual_primal_recording_and_nonzero_j() {
        let (field, theta, current) = fixture();
        let loaded = ExactRatMatrix::identity(field.ring(0).width()).unwrap();
        let theta = theta
            .with_ring_resonator(
                &field,
                0,
                ResonatorMaterial::new(
                    loaded.clone(),
                    loaded.scaled(&rat(1, 8)),
                    loaded.scaled(&rat(1, 16)),
                    None,
                )
                .unwrap(),
            )
            .unwrap();
        let source = Arc::new(SourceMoment::open(&field, &current));
        let make = || {
            let ops = Operands::at_cut(&field, &theta, &current).unwrap();
            let storage = EndChange::rest(&field, &ops).storage;
            let mut word = Word::on_operands(&field, ops, storage).unwrap();
            word.admit_recording(0, 0, Some(Lattice::new(12))).unwrap();
            let support = word.change().unwrap().support(&field);
            word.native_source = Some((theta.clone(), current.clone(), source.clone(), support));
            word
        };
        let phases =
            ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
        let steps = phases.junction_steps();
        let mut successful = make();
        let states = values(&successful.change().unwrap()).count();
        let parameters = 12;
        let held = HeldContactVariation::begin_on_word(
            &successful,
            VariationBudget {
                ratios: (parameters * states).max((parameters + states) * phases.aperture() * 4),
                bits: CAMPAIGN_ONE_BUDGET * (2 * steps) as u64,
                column_ticks: (parameters + states) * 2 * steps,
            },
            ContactVariationAction::RealizedFactorTranslation,
        )
        .unwrap();
        let opened = held.opened(&successful).unwrap();
        let wave = MatchedWave::new(integer(2), integer(1), vec![rat(3, 8); 2 * steps]).unwrap();
        let complete = held
            .run_recorded_with_station_response_preserving(
                &mut successful,
                &opened,
                &phases,
                held.station_response_budget(),
                &wave,
                0,
            )
            .unwrap();
        let response_bits = complete.response.as_ref().unwrap().response().matrix_bits;
        assert!(response_bits > 0);
        let mut blind = make();
        let mut blind_anchors = Vec::new();
        let blind_j = held
            .run_recorded_live(&mut blind, &wave, 0, steps, &opened, |tick, _| {
                if tick.index >= phases.first_epoch() && tick.index <= phases.last_epoch() {
                    blind_anchors.push(tick.anchors[phases.ring()].clone());
                }
                Ok(())
            })
            .unwrap();
        let mut refused_word = make();
        let completed = held
            .run_recorded_with_station_response_preserving(
                &mut refused_word,
                &opened,
                &phases,
                StationResponseBudget {
                    ratios: held.station_response_budget().ratios,
                    bits: response_bits - 1,
                },
                &wave,
                0,
            )
            .unwrap();
        assert!(matches!(
            completed.response,
            Err(HnnError::Unadmitted {
                reason: "the realized response exceeds its predeclared exact matrix bit budget",
            })
        ));
        assert_eq!(
            refused_word.ticks(),
            steps,
            "the refused observer did not interrupt or replay motion"
        );
        assert_eq!(
            refused_word.reception_end().unwrap(),
            blind.reception_end().unwrap()
        );
        assert_eq!(
            refused_word.recording_carry().unwrap(),
            blind.recording_carry().unwrap()
        );
        assert_eq!(completed.station_anchors, blind_anchors);
        assert_eq!(completed.next.columns(), blind_j.columns());
        assert_eq!(completed.next.columns(), complete.next.columns());
        assert_eq!(completed.next.reading, complete.next.reading);
        assert_eq!(
            completed.next.reading.column_ticks - blind_j.reading.column_ticks,
            states * steps,
            "every actually consumed observer direction remains charged"
        );
        assert!(
            completed
                .next
                .columns()
                .iter()
                .flat_map(values)
                .any(|x| !x.is_zero())
        );
        let carry = refused_word.reception_end().unwrap();
        let recording = refused_word.recording_carry().unwrap();
        assert!(completed.next.matches(&theta, &carry));
        let nothing = carry
            .change
            .storage
            .iter()
            .map(|wave| zeros(wave.len()))
            .collect::<Vec<_>>();
        let mut later = Word::continuing_recorded(
            &field,
            refused_word.operands.clone(),
            &carry.change,
            &nothing,
            &recording,
        )
        .unwrap();
        later.native_source = refused_word.native_source.clone();
        let later_opening = completed.next.opened(&later).unwrap();
        let later_j = completed
            .next
            .run_recorded_live(&mut later, &wave, steps, steps, &later_opening, |_, _| {
                Ok(())
            })
            .unwrap();
        assert_eq!(later.recording_carry().unwrap().ticks(), 2 * steps);
        assert!(
            later_j
                .columns()
                .iter()
                .flat_map(values)
                .any(|x| !x.is_zero()),
            "completed J remains available to an actual later reception"
        );

        // An observer-only extent refusal selects ONE J-only passage before movement. There
        // is no O work/issuance, but the actual admitted motion/J and anchors still arrive.
        let mut preflight = make();
        let preflight_complete = held
            .run_recorded_with_station_response_preserving(
                &mut preflight,
                &opened,
                &phases,
                StationResponseBudget { ratios: 0, bits: 0 },
                &wave,
                0,
            )
            .unwrap();
        assert!(matches!(
            preflight_complete.response,
            Err(HnnError::Unadmitted {
                reason: "the realized response exceeds its predeclared transient matrix extent",
            })
        ));
        assert_eq!(
            preflight.reception_end().unwrap(),
            blind.reception_end().unwrap()
        );
        assert_eq!(
            preflight.recording_carry().unwrap(),
            blind.recording_carry().unwrap()
        );
        assert_eq!(preflight_complete.next.columns(), blind_j.columns());
        assert_eq!(preflight_complete.next.reading, blind_j.reading);
        assert_eq!(preflight_complete.station_anchors, blind_anchors);
        assert_eq!(preflight.ticks(), steps);
        assert!(preflight.station_execution_issuance().is_none());

        let mut j_only = held.clone();
        j_only.budget.column_ticks = parameters * steps;
        let mut no_o_word = make();
        let no_o_complete = j_only
            .run_recorded_with_station_response_preserving(
                &mut no_o_word,
                &opened,
                &phases,
                j_only.station_response_budget(),
                &wave,
                0,
            )
            .unwrap();
        assert!(matches!(
            no_o_complete.response,
            Err(HnnError::Unadmitted {
                reason: "the held and opening-state columns exceed their fixed column-tick budget",
            })
        ));
        assert_eq!(no_o_complete.next.columns(), blind_j.columns());
        assert_eq!(no_o_complete.next.reading, blind_j.reading);
        assert_eq!(no_o_complete.station_anchors, blind_anchors);
        assert_eq!(
            no_o_word.reception_end().unwrap(),
            blind.reception_end().unwrap()
        );
        assert_eq!(
            no_o_word.recording_carry().unwrap(),
            blind.recording_carry().unwrap()
        );
        assert!(no_o_word.station_execution_issuance().is_none());

        // A native opening/domain failure remains zero-motion, even when the observer is
        // unavailable. No fallback may invent a complete differential from a truncated J.
        let mut wrong_native = make();
        let initial = wrong_native.reception_end().unwrap();
        let initial_recording = wrong_native.recording_carry().unwrap();
        assert!(
            held.run_recorded_with_station_response_preserving(
                &mut wrong_native,
                &opened[..opened.len() - 1],
                &phases,
                StationResponseBudget { ratios: 0, bits: 0 },
                &wave,
                0
            )
            .is_err()
        );
        assert_eq!(wrong_native.reception_end().unwrap(), initial);
        assert_eq!(wrong_native.recording_carry().unwrap(), initial_recording);
        assert_eq!(wrong_native.ticks(), 0);

        // Retained J admission remains an OUTER failure, independently of matrix rejection.
        let mut limited = held.clone();
        limited.budget.bits = limited.reading.retained_bits;
        let mut invalid_j = make();
        assert!(matches!(
            limited.run_recorded_with_station_response_preserving(
                &mut invalid_j,
                &opened,
                &phases,
                limited.station_response_budget(),
                &wave,
                0
            ),
            Err(HnnError::Unadmitted {
                reason: "the held contact variation exceeded its fixed exact-bit budget",
            })
        ));
        assert_eq!(limited.columns(), held.columns());
        assert_eq!(limited.reading, held.reading);
    }

    #[test]
    fn station_execution_refuses_an_equal_run_from_another_null_mode_opening() {
        use crate::hnn::tests::support;
        let ring = || RingDeclaration {
            period: 2,
            screw: ScrewGenerator::new(RatVec3::from_i64(0, 0, 1), RatVec3::zero()),
            placements: (0..2)
                .map(|node| FieldDeclaration::quarter_turn(node, 2))
                .collect(),
            lock: vec![0],
            reflector: vec![0, 1],
            admittance: integer(2),
            initial: 0,
        };
        let field = Field::declare(
            FieldDeclaration {
                rings: vec![ring(), ring(), ring()],
                contacts: vec![support::contact(0, 1, 1, 0)],
                loops: vec![],
                sources: vec![0, 2],
                offsets: vec![1],
                alphabet: 2,
                step: integer(1),
                exponent_grain: 1,
                receivers: vec![ReceiverDeclaration {
                    ring: 1,
                    aperture: 1,
                    tolerance: rat(1, 16),
                    depth: 2,
                    prior: StopPrior::half(),
                    mass: 1,
                    base: BaseMeasure::Even,
                    receiving_prior: 0,
                }],
                crib: CribDeclaration {
                    window: 16,
                    offset: 1,
                },
                population: 1 << 16,
                lattice: Default::default(),
            }
            .by_lattice_rule(),
        )
        .unwrap();
        let identity = ExactRatMatrix::identity(2).unwrap();
        let loaded = ExactRatMatrix::identity(field.ring(0).width()).unwrap();
        let theta = Constitution::initial(&field, CAMPAIGN_ONE_BUDGET)
            .unwrap()
            .with_channel(0, identity.clone(), identity.clone(), identity)
            .unwrap()
            .with_ports(1, None, None, Some(ExactRatMatrix::identity(4).unwrap()))
            .unwrap()
            .with_ring_resonator(
                &field,
                0,
                ResonatorMaterial::new(
                    loaded.clone(),
                    loaded.scaled(&rat(1, 8)),
                    loaded.scaled(&rat(1, 16)),
                    None,
                )
                .unwrap(),
            )
            .unwrap();
        let current = Current::at_rest(&field);
        let source = Arc::new(SourceMoment::open(&field, &current));
        let make = |amplitude: Rat| {
            let ops = Operands::at_cut(&field, &theta, &current).unwrap();
            let mut storage = EndChange::rest(&field, &ops).storage;
            storage[2][0] = amplitude;
            let mut word = Word::on_operands(&field, ops, storage).unwrap();
            word.admit_recording(0, 0, Some(Lattice::new(12))).unwrap();
            // Ring 2 is a declared source (so every ring has source reach) with no contact
            // to this receiver. Its moment is empty. Both actual openings have the SAME
            // support; only its unobserved carried amplitude differs, so the old guards agree.
            let support = word.change().unwrap().support(&field);
            word.native_source = Some((theta.clone(), current.clone(), source.clone(), support));
            assert!(word.opened_on.is_none());
            assert!(word.station_execution_issuance().is_none());
            word
        };
        let mut actual = make(rat(1, 4));
        let mut foreign = make(rat(3, 4));
        assert_ne!(actual.change().unwrap(), foreign.change().unwrap());
        let phases =
            ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
        let coordinates = values(&actual.change().unwrap()).count();
        let parameters = 12;
        let rows = phases.aperture() * 4;
        let held = HeldContactVariation::begin_on_word(
            &actual,
            VariationBudget {
                ratios: (parameters * coordinates).max((parameters + coordinates) * rows),
                bits: CAMPAIGN_ONE_BUDGET * phases.junction_steps() as u64,
                column_ticks: (parameters + coordinates) * phases.junction_steps(),
            },
            ContactVariationAction::RealizedFactorTranslation,
        )
        .unwrap();
        let opened = held.opened(&actual).unwrap();
        assert_eq!(opened, held.opened(&foreign).unwrap());
        let wave = MatchedWave::new(
            integer(2),
            integer(1),
            vec![rat(3, 8); phases.junction_steps()],
        )
        .unwrap();
        let (next, run) = held
            .run_recorded_with_station_response(
                &mut actual,
                &opened,
                &phases,
                held.station_response_budget(),
                &wave,
                0,
            )
            .unwrap();
        let (_, foreign_run) = held
            .run_recorded_with_station_response(
                &mut foreign,
                &opened,
                &phases,
                held.station_response_budget(),
                &wave,
                0,
            )
            .unwrap();
        assert!(
            run.rides.binds(&foreign),
            "equal producer context does not bind its physical opening"
        );
        assert_eq!(run.recorded_input, foreign_run.recorded_input);
        assert_eq!(
            actual.recording_carry().unwrap(),
            foreign.recording_carry().unwrap()
        );
        assert_eq!(run.station_anchors(), foreign_run.station_anchors());
        assert_eq!(
            run.response(),
            foreign_run.response(),
            "the isolated mode is in the executed receiving kernel"
        );
        assert!(run.binds(&actual, &opened));
        assert!(foreign_run.binds(&foreign, &opened));
        assert!(
            !run.binds(&foreign, &opened),
            "the common pre-run execution issuance refuses the substituted Word"
        );
        assert!(!foreign_run.binds(&actual, &opened));
        let before_columns = held.columns().to_vec();
        let targets = support::encoded(&field, &[1]);
        assert!(
            matches!(
                foreign.compare_contacts_held(
                    0,
                    &targets,
                    &[true],
                    &held,
                    &opened,
                    run,
                    next.reading().clone()
                ),
                Err(HnnError::Unadmitted {
                    reason: "the held comparison consumes the live run of its own Word and held opening",
                })
            ),
            "a foreign opening is refused before comparison or material publication"
        );
        assert_eq!(held.columns(), before_columns);
    }

    #[test]
    fn opening_column_work_metadata_is_charged_before_a_response_can_be_issued() {
        let (field, mut theta, current) = fixture();
        let field = field.with_exact_word();
        // With no inflow at an unpumped rest point the contact columns remain zero. This
        // isolates actual work metadata from a growing numerical column or pump-tag change.
        for ring in 0..field.rings().len() {
            let identity = ExactRatMatrix::identity(field.ring(ring).width()).unwrap();
            theta = theta
                .with_ring_resonator(
                    &field,
                    ring,
                    ResonatorMaterial::new(
                        identity.clone(),
                        identity.scaled(&rat(1, 8)),
                        identity.scaled(&rat(1, 16)),
                        None,
                    )
                    .unwrap(),
                )
                .unwrap();
        }
        let source = Arc::new(SourceMoment::open(&field, &current));
        let make = || {
            Word::open_source_exact_received(
                &field,
                &theta,
                &current,
                source.clone(),
                &WordOpening::Rest,
            )
            .unwrap()
            .0
        };
        let phases =
            ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
        let mut full_word = make();
        let states = values(&full_word.change().unwrap()).count();
        let parameters = 12;
        let held = HeldContactVariation::begin_on_word(
            &full_word,
            VariationBudget {
                ratios: (parameters * states).max((parameters + states) * phases.aperture() * 4),
                bits: CAMPAIGN_ONE_BUDGET,
                column_ticks: (parameters + states) * phases.junction_steps(),
            },
            ContactVariationAction::FixedMaterial,
        )
        .unwrap();
        let opened = held.opened(&full_word).unwrap();
        let mut contact_word = make();
        let contact = held
            .run_live(
                &mut contact_word,
                phases.junction_steps(),
                &opened,
                |_, _| Ok(()),
            )
            .unwrap();
        let (complete, _) = held
            .run_with_station_response(
                &mut full_word,
                &opened,
                &phases,
                held.station_response_budget(),
            )
            .unwrap();
        assert_eq!(contact.columns(), complete.columns());
        assert!(
            complete
                .columns()
                .iter()
                .flat_map(values)
                .all(Zero::is_zero)
        );
        let bits_of = |count: usize| u64::from(usize::BITS - count.leading_zeros());
        let added_bits =
            bits_of(complete.reading.column_ticks) - bits_of(contact.reading.column_ticks);
        assert!(added_bits > 0);
        let contact_max_admission = contact
            .reading
            .retained_bits
            .checked_add(contact.reading.operator_cache_bits_peak)
            .unwrap();
        let complete_max_admission = complete
            .reading
            .retained_bits
            .checked_add(complete.reading.operator_cache_bits_peak)
            .unwrap();
        assert_eq!(
            complete.reading.operator_cache_bits_peak,
            contact.reading.operator_cache_bits_peak
        );
        assert_eq!(complete_max_admission - contact_max_admission, added_bits);

        // The successful native read derives the boundary: one bit below its complete work
        // metadata still admits the contact-only transport, but may issue no full response.
        let mut limited = held.clone();
        limited.budget.bits = complete_max_admission - 1;
        limited.read_bits().unwrap();
        let original_columns = limited.columns().to_vec();
        let original_reading = limited.reading.clone();
        let mut admitted_word = make();
        limited
            .run_live(
                &mut admitted_word,
                phases.junction_steps(),
                &opened,
                |_, _| Ok(()),
            )
            .unwrap();
        let mut refused_word = make();
        let refused = limited.run_with_station_response(
            &mut refused_word,
            &opened,
            &phases,
            StationResponseBudget {
                ratios: limited.budget.ratios,
                bits: CAMPAIGN_ONE_BUDGET,
            },
        );
        assert!(matches!(
            refused,
            Err(HnnError::Unadmitted {
                reason: "the held contact variation exceeded its fixed exact-bit budget"
            })
        ));
        assert_eq!(limited.columns(), original_columns);
        assert_eq!(limited.reading, original_reading);
        assert_eq!(limited.producing, theta);
    }

    #[test]
    fn forward_station_rows_match_the_full_current_and_delayed_adjoint() {
        let (field, theta, current) = fixture();
        let phases =
            ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
        let source = Arc::new(
            SourceMoment::open(&field, &current)
                .continued(&field, &current, 0, &[Some(0)])
                .unwrap(),
        );
        let ops = Operands::exact_at_cut(&field, &theta, &current).unwrap();
        let parameters = (0..field.contacts().len())
            .map(|a| {
                factors(&theta, a)
                    .iter()
                    .map(|f| f.rows() * f.columns())
                    .sum::<usize>()
            })
            .sum::<usize>();
        assert_eq!(parameters, 12);
        let budget = VariationBudget {
            ratios: parameters * values(&EndChange::rest(&field, &ops)).count(),
            bits: CAMPAIGN_ONE_BUDGET,
            // Two Words, each with the held population (P) and the opening state's (n coordinates).
            column_ticks: (parameters + values(&EndChange::rest(&field, &ops)).count())
                * phases.junction_steps()
                * 2,
        };
        let held = HeldContactVariation::begin(&field, &theta, &current, None, budget).unwrap();
        let mut first = Word::open_source_exact_received(
            &field,
            &theta,
            &current,
            source.clone(),
            &WordOpening::Rest,
        )
        .unwrap()
        .0;
        let opening = held.opened(&first).unwrap();
        let (held, _) = held
            .run_with_station_response(
                &mut first,
                &opening,
                &phases,
                held.station_response_budget(),
            )
            .unwrap();
        assert!(first.field_balances().unwrap().iter().all(|b| b.closes()));
        let carry = first.reception_end().unwrap();
        drop(first);

        let mut second = Word::open_source_exact_received(
            &field,
            &theta,
            &current,
            source,
            &WordOpening::Received {
                carry,
                absorption: Absorption::Nothing,
            },
        )
        .unwrap()
        .0;
        let opening = held.opened(&second).unwrap();
        let actual_opening = second.change().unwrap();
        let actual_operands = second.operands.clone();
        let actual_clock = second.opened_at();
        assert!(opening.iter().flat_map(values).any(|x| !x.is_zero()));
        assert!(
            opening
                .iter()
                .flat_map(|c| c.resonators.iter().flatten().flatten().flatten())
                .any(|x| !x.is_zero())
        );
        let (next, run) = held
            .run_with_station_response(
                &mut second,
                &opening,
                &phases,
                held.station_response_budget(),
            )
            .unwrap();
        let response = run.response();
        assert!(second.field_balances().unwrap().iter().all(|b| b.closes()));
        assert_eq!(next.reading().column_ticks, budget.column_ticks);
        assert_eq!(
            response.station_ticks,
            phases
                .epochs()
                .map(|t| second.opened_at() + t)
                .collect::<Vec<_>>()
        );

        // Actual receiving reads form the covector. The targets are only a declared
        // algebraic test comparison; this fixture claims no actual-world observation.
        let reads = phases
            .epochs()
            .map(|t| {
                phases
                    .read(
                        &field,
                        &theta,
                        &current,
                        second.anchor(t, phases.ring()).unwrap(),
                    )
                    .unwrap()
            })
            .collect::<Vec<_>>();
        let compared = [false, true];
        let ratio = HolonRatio::compare_partition(
            Faces::of_reads(&reads, phases.grain()).unwrap(),
            &[0, 1],
            &TargetPhases {
                branch: BigInt::from(0),
                phases: vec![Rat::zero(), rat(1, 2)],
            },
            &compared,
        )
        .unwrap();
        let covector = ratio.covector().unwrap();
        let support = second.native_source.as_ref().unwrap().3.clone();
        let diamond = Diamond::opened(&field, &phases, &support);
        // Check EVERY station row through independent native reverse-law controls.
        // These eight extra three-tick fixture passages are explicitly costed tests,
        // not copies installed as runtime state or purported World trial branches.
        for (station, epoch) in phases.epochs().enumerate() {
            for component in 0..response.rows_per_station {
                let map = FieldMaterial::receiving_map(&theta, phases.ring()).unwrap();
                let row = (0..map.columns())
                    .map(|j| map.get(component, j).unwrap().clone())
                    .collect::<Vec<_>>();
                let mut anchors = vec![None; phases.junction_steps()];
                anchors[epoch] = Some(
                    field
                        .ring(phases.ring())
                        .rotate(&row, &(-current.lift()[phases.ring()].clone())),
                );
                let mut control = Word::on_change(
                    &field,
                    actual_operands.clone(),
                    actual_opening.clone(),
                    actual_clock,
                )
                .unwrap();
                control.run(phases.junction_steps()).unwrap();
                let (back, dual) = control
                    .pull_back_continuing(anchors, phases.ring(), None)
                    .unwrap();
                let (_, pull) = crate::hnn::reference::compose_contact(
                    &field,
                    &theta,
                    &back,
                    &diamond,
                    &|locus| diamond.retains(&field, locus),
                    current.lift(),
                    field.step(),
                    0,
                )
                .unwrap();
                let matrix_row = station * response.rows_per_station + component;
                for (j, coordinate) in response.coordinates.iter().enumerate() {
                    let factor =
                        [&pull.storage, &pull.stiffness, &pull.dissipation][coordinate.family];
                    let returned = factor.get(coordinate.row, coordinate.column).unwrap()
                        + dual.pairing(&opening[j]);
                    assert_eq!(response.matrix.get(matrix_row, j).unwrap(), &returned);
                }
            }
        }
        // Independent reverse-law owner: it reads the actual native primal Word;
        // it neither transposes the new matrix nor repeats its forward column loop.
        let (back, dual) = second
            .pull_back_full(
                &covector,
                FieldMaterial::receiving_map(&theta, phases.ring()).unwrap(),
                &current.lift()[phases.ring()],
                &phases,
            )
            .unwrap();
        let (_, pull) = crate::hnn::reference::compose_contact(
            &field,
            &theta,
            &back,
            &diamond,
            &|locus| diamond.retains(&field, locus),
            current.lift(),
            field.step(),
            0,
        )
        .unwrap();
        let carried = opening
            .iter()
            .map(|chi| dual.pairing(chi))
            .collect::<Vec<_>>();
        assert!(carried.iter().any(|x| !x.is_zero()));
        let total = response
            .coordinates
            .iter()
            .zip(&carried)
            .map(|(coordinate, past)| {
                let factor = [&pull.storage, &pull.stiffness, &pull.dissipation][coordinate.family];
                factor.get(coordinate.row, coordinate.column).unwrap() + past
            })
            .collect::<Vec<Rat>>();
        response.check_pullback(&covector, &total).unwrap();
        // The opening state's population returns the opening costate, equal to the reverse law's
        // entry by entry; its pairing with the held opening is the delayed part, and the held total
        // less it the within-Word part.
        let costate = response.opening_costate(&covector).unwrap();
        let reverse: Vec<Rat> = dual
            .storage
            .iter()
            .flatten()
            .chain(dual.arrivals.iter().flatten().flatten())
            .chain(dual.states.iter().flatten().flatten())
            .chain(dual.resonators.iter().flatten().flatten().flatten())
            .cloned()
            .collect();
        assert_eq!(
            costate, reverse,
            "the opening costate, read forward, is the reverse law's"
        );
        assert!(costate.iter().any(|x| !x.is_zero()));
        let forward = response.pullback(&covector).unwrap();
        for (j, coordinate) in response.coordinates.iter().enumerate() {
            let paired: Rat = values(&opening[j])
                .zip(&costate)
                .map(|(x, mu)| x * mu)
                .sum();
            assert_eq!(paired, carried[j]);
            let factor = [&pull.storage, &pull.stiffness, &pull.dissipation][coordinate.family];
            assert_eq!(
                &(&forward[j] - &paired),
                factor.get(coordinate.row, coordinate.column).unwrap()
            );
        }

        let selected = response.select(&compared).unwrap();
        assert_eq!(selected.station_ticks.len(), 1);
        assert_eq!(selected.matrix.rows(), 4);
        assert_eq!(selected.matrix.columns(), parameters);
        assert!(selected.lower_squared > Rat::zero());
        let directional = selected.directional(&vec![Rat::one(); parameters]).unwrap();
        assert_eq!(directional.parameter_squared, integer(12));
        assert!(directional.gain_squared <= selected.upper_squared);
        assert!(
            selected
                .directional(&vec![Rat::zero(); parameters])
                .is_err()
        );
        assert!(response.select(&[true]).is_err());
    }
    /// **The within-Word return is the forward response from zero columns, entry by entry** (the
    /// return-columns record, pin 1). At each actual opening of the fixture (the Rest opening, then
    /// the first Word's carry received under no absorption, which holds its momentum, and under
    /// complete absorption, with the pumped resonators at their carried phases), a held variation
    /// begun there has zero columns ([`HeldContactVariation::begin`]). Its live station response,
    /// transposed onto the comparison's covector, must equal the reverse law's factor pullback
    /// ([`crate::hnn::reference::compose_contact`] over [`Word::pull_back_full`]) at every raw C/K/D
    /// coordinate of every unreleased contact, as exact rationals, with the same compared partition,
    /// target phases, current and clock, under each nonempty compared partition of the stations. The
    /// nonzero entries are counted so that the equality is not between zero returns. Equality at the
    /// factor coordinates does not recover a form covector on a rank-deficient factor, and is not
    /// claimed to.
    #[test]
    fn zero_columns_return_the_within_word_factor_pullback_entry_by_entry() {
        let (field, theta, current) = fixture();
        let phases =
            ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
        let source = Arc::new(
            SourceMoment::open(&field, &current)
                .continued(&field, &current, 0, &[Some(0)])
                .unwrap(),
        );
        let ops = Operands::exact_at_cut(&field, &theta, &current).unwrap();
        let parameters = 12;
        let budget = VariationBudget {
            ratios: parameters * values(&EndChange::rest(&field, &ops)).count(),
            bits: CAMPAIGN_ONE_BUDGET,
            // One Word with the held population (here zero) and the opening state's.
            column_ticks: (parameters + values(&EndChange::rest(&field, &ops)).count())
                * phases.junction_steps(),
        };
        let map = FieldMaterial::receiving_map(&theta, phases.ring()).unwrap();
        // One Word from zero columns at `opening`: its forward pullback against the reverse law's,
        // every coordinate; returns the Word's carry and the count of nonzero returned entries.
        let check = |opening: WordOpening, carry: Option<&ReceptionCarry>, compared: [bool; 2]| {
            let zero =
                HeldContactVariation::begin(&field, &theta, &current, carry, budget).unwrap();
            let mut word = Word::open_source_exact_received(
                &field,
                &theta,
                &current,
                source.clone(),
                &opening,
            )
            .unwrap()
            .0;
            let opened = zero.opened(&word).unwrap();
            assert!(
                opened.iter().flat_map(values).all(Zero::is_zero),
                "zero columns at the opening"
            );
            let (_, run) = zero
                .run_with_station_response(
                    &mut word,
                    &opened,
                    &phases,
                    zero.station_response_budget(),
                )
                .unwrap();
            let response = run.response();
            let reads = phases
                .epochs()
                .map(|t| {
                    phases
                        .read(
                            &field,
                            &theta,
                            &current,
                            word.anchor(t, phases.ring()).unwrap(),
                        )
                        .unwrap()
                })
                .collect::<Vec<_>>();
            let ratio = HolonRatio::compare_partition(
                Faces::of_reads(&reads, phases.grain()).unwrap(),
                &[0, 1],
                &TargetPhases {
                    branch: BigInt::from(0),
                    phases: vec![Rat::zero(), rat(1, 2)],
                },
                &compared,
            )
            .unwrap();
            let covector = ratio.covector().unwrap();
            let forward = response.pullback(&covector).unwrap();
            let support = word.native_source.as_ref().unwrap().3.clone();
            let diamond = Diamond::opened(&field, &phases, &support);
            let carry_out = word.reception_end().unwrap();
            let (back, _) = word
                .pull_back_full(&covector, map, &current.lift()[phases.ring()], &phases)
                .unwrap();
            let pulls = (0..field.contacts().len())
                .map(|a| {
                    crate::hnn::reference::compose_contact(
                        &field,
                        &theta,
                        &back,
                        &diamond,
                        &|locus| diamond.retains(&field, locus),
                        current.lift(),
                        field.step(),
                        a,
                    )
                    .unwrap()
                    .1
                })
                .collect::<Vec<_>>();
            assert_eq!(response.coordinates.len(), parameters);
            for (j, coordinate) in response.coordinates.iter().enumerate() {
                let pull = &pulls[coordinate.contact];
                let factor = [&pull.storage, &pull.stiffness, &pull.dissipation][coordinate.family];
                assert_eq!(
                    &forward[j],
                    factor.get(coordinate.row, coordinate.column).unwrap(),
                    "coordinate {coordinate:?} at {opening:?} under {compared:?}"
                );
            }
            let nonzero = forward.iter().filter(|x| !x.is_zero()).count();
            let kind = match &opening {
                WordOpening::Rest => "Rest".to_string(),
                WordOpening::Received { absorption, .. } => format!("Received ({absorption:?})"),
            };
            println!(
                "within-Word return at {kind} under {compared:?}: {nonzero} of {parameters} entries nonzero"
            );
            (carry_out, nonzero)
        };
        // Every nonempty compared partition of the two stations, at every opening.
        let masks = [[true, false], [false, true], [true, true]];
        let carry = check(WordOpening::Rest, None, [true, true]).0;
        for compared in masks {
            let (_, rest) = check(WordOpening::Rest, None, compared);
            assert!(
                rest > 0,
                "the Rest opening returns a nonzero within-Word covector"
            );
            for absorption in [Absorption::Nothing, Absorption::Complete] {
                let opening = WordOpening::Received {
                    carry: carry.clone(),
                    absorption,
                };
                let (_, received) = check(opening, Some(&carry), compared);
                assert!(
                    received > 0,
                    "the received opening returns a nonzero within-Word covector"
                );
            }
        }
    }

    /// `−I`: the storage factor whose Gram is the identity's.
    fn factor_negated() -> ExactRatMatrix {
        ExactRatMatrix::identity(2).unwrap().scaled(&(-integer(1)))
    }

    /// **A held run binds only its own Word's producing context** (the API review's case, and the math
    /// review's `F` against `−F` and the receiving map alone). A run issued
    /// on one Word binds that Word and its opening columns. It does not bind a Word on another founding
    /// material with the same commit, equal coordinates and zero columns, where `A(θ₀)ᵀg(θ₁)` would not
    /// be the derivative. It does not bind a Word on an equal, separately opened source, or other
    /// opening columns.
    #[test]
    fn a_held_run_binds_only_its_own_words_producing_context() {
        let (field, theta, current) = fixture();
        let phases =
            ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
        let moment = || {
            Arc::new(
                SourceMoment::open(&field, &current)
                    .continued(&field, &current, 0, &[Some(0)])
                    .unwrap(),
            )
        };
        let source = moment();
        let ops = Operands::exact_at_cut(&field, &theta, &current).unwrap();
        let parameters = 12;
        let budget = VariationBudget {
            ratios: parameters * values(&EndChange::rest(&field, &ops)).count(),
            bits: CAMPAIGN_ONE_BUDGET,
            column_ticks: (parameters + values(&EndChange::rest(&field, &ops)).count())
                * phases.junction_steps(),
        };
        let open = |theta: &Constitution, source: &Arc<SourceMoment>| {
            Word::open_source_exact_received(
                &field,
                theta,
                &current,
                source.clone(),
                &WordOpening::Rest,
            )
            .unwrap()
            .0
        };
        let held = HeldContactVariation::begin(&field, &theta, &current, None, budget).unwrap();
        let mut word = open(&theta, &source);
        let opened = held.opened(&word).unwrap();
        let (_, run) = held
            .run_with_station_response(&mut word, &opened, &phases, held.station_response_budget())
            .unwrap();
        assert!(run.binds(&word, &opened), "the run binds its own Word");
        // Another founding material at the same commit: contact 0's storage factor doubled.
        let factor = ExactRatMatrix::identity(2).unwrap();
        let other = theta
            .clone()
            .with_channel(0, factor.scaled(&integer(2)), factor.clone(), factor)
            .unwrap();
        assert_eq!(
            other.commit(),
            theta.commit(),
            "the commit alone does not stamp the material"
        );
        let mut foreign = open(&other, &source);
        foreign.run(phases.junction_steps()).unwrap();
        assert!(
            !run.binds(&foreign, &opened),
            "another material at the same commit"
        );
        // The same executed operands, commit and coordinates from another raw factor: contact 0's
        // storage factor `−I` gives the same `C = FFᵀ`, but the factor coordinates' response changes sign.
        let negated = theta
            .clone()
            .with_channel(
                0,
                factor_negated(),
                ExactRatMatrix::identity(2).unwrap(),
                ExactRatMatrix::identity(2).unwrap(),
            )
            .unwrap();
        assert_eq!(negated.commit(), theta.commit());
        let mut mirrored = open(&negated, &source);
        assert_eq!(
            mirrored.operands(),
            word.operands(),
            "equal executed operands"
        );
        mirrored.run(phases.junction_steps()).unwrap();
        assert!(
            !run.binds(&mirrored, &opened),
            "another raw factor with the same operands"
        );
        // Another receiving map at the same commit: the observer is not an executed operand.
        let observer = theta
            .clone()
            .with_ports(
                1,
                None,
                None,
                Some(ExactRatMatrix::identity(4).unwrap().scaled(&integer(2))),
            )
            .unwrap();
        assert_eq!(observer.commit(), theta.commit());
        let mut observed = open(&observer, &source);
        assert_eq!(
            observed.operands(),
            word.operands(),
            "equal executed operands"
        );
        observed.run(phases.junction_steps()).unwrap();
        assert!(
            !run.binds(&observed, &opened),
            "another receiving map with the same operands"
        );
        let mut twin = open(&theta, &moment());
        twin.run(phases.junction_steps()).unwrap();
        assert!(
            !run.binds(&twin, &opened),
            "an equal, separately opened source"
        );
        let mut moved = opened.clone();
        moved[0].states[0][0][0] = integer(1);
        assert!(!run.binds(&word, &moved), "other opening columns");
    }

    /// **A live Word reads as the recording Word does, and keeps no record** (pin 2b; the held
    /// comparison's live-columns record §5). On the gain fixture, at the Rest opening and at its carry
    /// received with held momentum, the same Word runs twice from the same opening with the same held
    /// variation: once recording ([`Word::keeps_record`]) and once live ([`Word::without_record`]).
    /// The live run's station anchors are the recording Word's record at every station. The tick
    /// count, the change, the carry, the release's word balance, the folded field balance (each tick
    /// closing), the next columns and the station response are equal, and so is the held comparison:
    /// total, within, carried, metric and the deposit's factor steps. The live Word holds at most one
    /// record of each kind after its ticks, and every reader of an earlier tick refuses it: its
    /// anchors, the reverse sweep, a material tangent, a recording, and a second shedding.
    #[test]
    fn a_live_word_reads_as_the_recording_word_and_keeps_no_record() {
        use crate::hnn::word::WordBalance;
        use crate::hnn::word::kept::Folds;
        let (field, theta, current) = fixture();
        let phases =
            ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
        let source = Arc::new(
            SourceMoment::open(&field, &current)
                .continued(&field, &current, 0, &[Some(0)])
                .unwrap(),
        );
        let ops = Operands::exact_at_cut(&field, &theta, &current).unwrap();
        let parameters = 12;
        let coordinates = values(&EndChange::rest(&field, &ops)).count();
        let steps = phases.junction_steps();
        // The retained columns (P · n) and the two station matrices (aperture · 2·alphabet rows by
        // P + n): the workload's own count.
        let rows = phases.aperture() * 2 * field.alphabet();
        let budget = VariationBudget {
            ratios: (parameters * coordinates).max(rows * (parameters + coordinates)),
            bits: CAMPAIGN_ONE_BUDGET,
            column_ticks: (parameters + coordinates) * steps,
        };
        let targets = crate::hnn::tests::support::encoded(&field, &[0, 1]);
        let compared = [true, true];
        let open = |opening: &WordOpening| {
            Word::open_source_exact_received(&field, &theta, &current, source.clone(), opening)
                .unwrap()
                .0
        };
        let mut carry = None;
        for round in 0..2 {
            let opening = match &carry {
                None => WordOpening::Rest,
                Some(carry) => WordOpening::Received {
                    carry: Clone::clone(carry),
                    absorption: Absorption::Nothing,
                },
            };
            // Realized factor translations, so that each comparison deposits.
            let begin = || {
                HeldContactVariation::begin(&field, &theta, &current, carry.as_ref(), budget)
                    .unwrap()
                    .with_realized_translations()
                    .unwrap()
            };
            let (held_r, held_l) = (begin(), begin());
            let mut recorded = open(&opening);
            let mut live = open(&opening).without_record().unwrap();
            assert!(recorded.keeps_record() && !live.keeps_record());
            let opened_r = held_r.opened(&recorded).unwrap();
            let opened_l = held_l.opened(&live).unwrap();
            assert_eq!(opened_r, opened_l);
            let (next_r, run_r) = held_r
                .run_with_station_response(
                    &mut recorded,
                    &opened_r,
                    &phases,
                    held_r.station_response_budget(),
                )
                .unwrap();
            let (next_l, run_l) = held_l
                .run_with_station_response(
                    &mut live,
                    &opened_l,
                    &phases,
                    held_l.station_response_budget(),
                )
                .unwrap();
            // The live stations are the record's, and the live Word keeps none of its own.
            for (station, epoch) in phases.epochs().enumerate() {
                let recorded_anchor = recorded.anchor(epoch, phases.ring()).unwrap();
                assert_eq!(run_l.station_anchors()[station], recorded_anchor);
                assert_eq!(run_r.station_anchors()[station], recorded_anchor);
                assert!(
                    live.anchor(epoch, phases.ring()).is_none(),
                    "a live Word keeps no anchor"
                );
            }
            assert_eq!(live.ticks(), steps);
            assert_eq!(live.ticks(), recorded.ticks());
            assert_eq!(live.change().unwrap(), recorded.change().unwrap());
            let carry_out = recorded.reception_end().unwrap();
            assert_eq!(live.reception_end().unwrap(), carry_out);
            assert_eq!(
                WordBalance::of(&live.released().unwrap()),
                WordBalance::of(&recorded.released().unwrap())
            );
            let ticks = recorded.field_balances().unwrap();
            assert!(ticks.iter().all(|balance| balance.closes()));
            let mut folded = ticks[0].clone();
            for tick in &ticks[1..] {
                folded.fold(tick);
            }
            // The live Word's field balances are read as their count and fold, never as history.
            assert!(
                live.field_balances().is_err()
                    && live.balances().is_err()
                    && live.partings().is_err()
            );
            assert_eq!(
                live.field_record(),
                &crate::hnn::word::kept::Kept::Folded {
                    count: steps,
                    fold: Some(folded.clone())
                }
            );
            // The public record refuses history: no empty slice reads as an absent tick.
            assert!(live.field_record().whole().is_err() && live.field_record().get(0).is_none());
            assert!(live.released().unwrap().balances.whole().is_err());
            assert_eq!(live.released().unwrap().balances.len(), steps);
            assert!(folded.closes(), "the fold of closing ticks closes");
            assert_eq!(next_l.columns(), next_r.columns());
            assert_eq!(next_l.reading(), next_r.reading());
            assert_eq!(run_l.response(), run_r.response());
            assert!(
                recorded.stored_records() >= 4 * steps,
                "a recording Word keeps every tick"
            );
            assert!(
                live.stored_records() <= 4 + field.rings().len(),
                "a live Word holds one of each"
            );
            // The held comparison through each.
            let credit_r = recorded
                .compare_contacts_held(
                    0,
                    &targets,
                    &compared,
                    &held_r,
                    &opened_r,
                    run_r,
                    next_r.reading().clone(),
                )
                .unwrap();
            let credit_l = live
                .compare_contacts_held(
                    0,
                    &targets,
                    &compared,
                    &held_l,
                    &opened_l,
                    run_l,
                    next_l.reading().clone(),
                )
                .unwrap();
            assert_eq!(credit_l.total, credit_r.total);
            assert_eq!(credit_l.within_word, credit_r.within_word);
            assert_eq!(credit_l.carried, credit_r.carried);
            assert_eq!(credit_l.metric, credit_r.metric);
            assert_eq!(
                format!("{:?}", credit_l.ratio),
                format!("{:?}", credit_r.ratio)
            );
            assert!(credit_l.total.iter().any(|x| !x.is_zero()));
            let deposit = |credit: &HeldContactComparison| {
                credit.reaction.as_ref().map(|(_, deposit)| {
                    (deposit.factors().to_vec(), format!("{:?}", deposit.reach()))
                })
            };
            assert!(deposit(&credit_l).is_some(), "the comparison deposits");
            assert_eq!(deposit(&credit_l), deposit(&credit_r));
            // Every reader of an earlier tick refuses a live Word, before it changes anything.
            let mut refused = open(&opening).without_record().unwrap();
            refused.run(steps).unwrap();
            assert!(
                refused.recorded().is_err(),
                "the record is refused, not read as empty"
            );
            assert!(
                refused.without_record().is_err(),
                "a Word sheds its record only unrun"
            );
            let mut forward = open(&opening).without_record().unwrap();
            let before = (
                forward.ticks(),
                forward.clock().clone(),
                forward.change().unwrap(),
                forward.is_ended(),
            );
            assert!(
                forward.forward(&phases).is_err(),
                "the forward word reads its record"
            );
            let after = (
                forward.ticks(),
                forward.clock().clone(),
                forward.change().unwrap(),
                forward.is_ended(),
            );
            assert_eq!(
                before, after,
                "refused before any tick runs: count, clock, change and end unchanged"
            );
            // The carry of a Word ended at its last junction: the live fold keeps that crossing exactly.
            let mut ended_recorded = open(&opening);
            let mut ended_live = open(&opening).without_record().unwrap();
            for word in [&mut ended_recorded, &mut ended_live] {
                word.run(steps - 1).unwrap();
                word.last_junction().unwrap();
            }
            assert!(ended_recorded.is_ended() && ended_live.is_ended());
            assert_eq!(
                ended_live.reception_end().unwrap(),
                ended_recorded.reception_end().unwrap()
            );
            assert_eq!(
                WordBalance::of(&ended_live.released().unwrap()),
                WordBalance::of(&ended_recorded.released().unwrap())
            );
            let mut refused = open(&opening).without_record().unwrap();
            assert!(
                crate::hnn::word::continuation::MaterialTangent::held_opening(
                    &refused,
                    theta.commit(),
                    crate::hnn::word::continuation::MaterialDirection {
                        contact: 0,
                        storage: Some(ExactRatMatrix::identity(2).unwrap()),
                        stiffness: None,
                        dissipation: None,
                    },
                )
                .is_err(),
                "a material tangent follows a recording Word"
            );
            assert!(
                refused.admit_recording(0, 0, None).is_err(),
                "a recording keeps its record"
            );
            refused.run(steps).unwrap();
            let covector = credit_l.ratio.covector().unwrap();
            assert!(
                refused
                    .pull_back_full(
                        &covector,
                        FieldMaterial::receiving_map(&theta, phases.ring()).unwrap(),
                        &current.lift()[phases.ring()],
                        &phases,
                    )
                    .is_err(),
                "the reverse sweep reads a recording Word"
            );
            carry = Some(carry_out);
            let _ = round;
        }
    }

    /// **The live columns equal the columns advanced from the recorded ticks, exactly.** Each Word
    /// runs once with its columns advancing in the live tick ([`HeldContactVariation::run_live`]).
    /// The control then advances the same opening through the Word's recorded ticks
    /// (`Word::executed_at`, test only) by the same law, and the columns entering every tick and at
    /// the end must be equal as exact rationals; the nonzero entries are counted so the equality is
    /// not between zero columns. The tick the hook is handed is the recorded tick's states and
    /// midpoints (checked against the record, tick by tick).
    #[test]
    fn the_live_columns_equal_the_columns_advanced_from_the_recorded_ticks() {
        let (field, theta, current) = fixture();
        let phases =
            ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
        let source = Arc::new(
            SourceMoment::open(&field, &current)
                .continued(&field, &current, 0, &[Some(0)])
                .unwrap(),
        );
        let ops = Operands::exact_at_cut(&field, &theta, &current).unwrap();
        let parameters = 12;
        let ticks = phases.junction_steps();
        let budget = VariationBudget {
            ratios: parameters * values(&EndChange::rest(&field, &ops)).count(),
            bits: CAMPAIGN_ONE_BUDGET,
            column_ticks: parameters * ticks * 2,
        };
        let held = HeldContactVariation::begin(&field, &theta, &current, None, budget).unwrap();
        let nonzero = |columns: &[EndChange]| {
            columns
                .iter()
                .flat_map(values)
                .filter(|x| !x.is_zero())
                .count()
        };
        let mut readings = Vec::new();
        let mut held = held;
        let mut carry = None;
        for _ in 0..2 {
            let opening = match carry.take() {
                None => WordOpening::Rest,
                Some(carry) => WordOpening::Received {
                    carry,
                    absorption: Absorption::Nothing,
                },
            };
            let mut word = Word::open_source_exact_received(
                &field,
                &theta,
                &current,
                source.clone(),
                &opening,
            )
            .unwrap()
            .0;
            let opened = held.opened(&word).unwrap();
            let mut entering = Vec::new();
            let mut handed = Vec::new();
            let next = held
                .run_live(&mut word, ticks, &opened, |tick, columns| {
                    entering.push(columns.to_vec());
                    handed.push((
                        tick.index,
                        tick.clock,
                        tick.contact_states.to_vec(),
                        tick.contact_midpoints.to_vec(),
                    ));
                    Ok(())
                })
                .unwrap();
            // The hook was handed the recorded tick's own states and midpoints.
            assert_eq!(handed.len(), ticks);
            for (t, (index, clock, states, midpoints)) in handed.iter().enumerate() {
                let recorded = word.executed_at(t);
                assert_eq!((*index, *clock), (recorded.index, recorded.clock));
                assert_eq!(states.as_slice(), recorded.contact_states);
                assert_eq!(midpoints.as_slice(), recorded.contact_midpoints);
            }
            // The control: the opening advanced through the recorded ticks by the same law.
            let law = ContactColumns {
                field: &field,
                theta: &theta,
                operands: word.operands.clone().unsplit().unwrap(),
                operator: TickOperatorCache::new(),
            };
            let mut recorded: Vec<_> = opened.iter().map(IntegralEndChange::encode).collect();
            for (t, seen) in entering.iter().enumerate() {
                assert_eq!(
                    recorded
                        .iter()
                        .map(IntegralEndChange::decode)
                        .collect::<Vec<_>>()
                        .as_slice(),
                    seen.as_slice(),
                    "the columns entering tick {t}"
                );
                let tick = word.executed_at(t);
                for (coordinate, chi) in held.coordinates().iter().zip(&mut recorded) {
                    *chi = law.transport(&tick, coordinate, chi).unwrap();
                }
            }
            assert_eq!(
                recorded
                    .iter()
                    .map(IntegralEndChange::decode)
                    .collect::<Vec<_>>(),
                next.columns()
            );
            readings.push((
                nonzero(&next.columns()),
                entering
                    .iter()
                    .map(|columns| nonzero(columns))
                    .sum::<usize>(),
            ));
            carry = Some(word.reception_end().unwrap());
            held = next;
        }
        // Exact readings: (nonzero entries at the end, summed over the columns entering each tick).
        assert_eq!(readings, vec![(432, 432), (432, 1224)]);
    }
}
