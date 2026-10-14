//! Issuance of the actual coupled station population; numerical exports are only readings.
use super::*;

pub(in crate::hnn::word::variation) struct CoupledRunParts {
    pub execution: crate::hnn::word::StationExecutionWitness,
    pub rides: crate::hnn::word::continuation::Rides,
    pub opened: Vec<EndChange>,
    pub opened_radius: Vec<Vec<Rat>>,
    pub future: crate::hnn::physical::action::ProspectiveWorldFuture,
    pub matrix: Vec<Vec<Rat>>,
    pub radius: Option<Vec<Vec<Rat>>>,
    pub opening: Vec<Vec<Rat>>,
    pub anchors: Vec<Vec<Rat>>,
    pub window_energies: Vec<Option<[Rat; 3]>>,
}

pub(in crate::hnn::word::variation) fn finish_coupled_run(
    held: &HeldContactVariation, word: &Word<'_>, phases: &ReceivingPhases,
    budget: StationResponseBudget, parts: CoupledRunParts,
) -> Result<HeldRun, HnnError> {
    let (theta, current, _, _) = word.native_source.as_ref().ok_or(HnnError::Unadmitted {
        reason: "a coupled station return keeps its actual native producer",
    })?;
    let native = parts.opened.first().map_or(0, |x| values(x).count());
    let world = parts.future.charts().state_extent();
    let map = FieldMaterial::receiving_map(theta,phases.ring()).ok_or(HnnError::MissingReceivingMap {ring:phases.ring()})?;
    let rows = phases.aperture().checked_mul(map.rows()).ok_or(HnnError::CountOverflow)?;
    let parameters = held.coordinates().len();
    if held.world_future.as_ref() != Some(&parts.future)
        || parts.opened.len() != parameters || parts.opened_radius.len() != parameters
        || parts.opened.iter().any(|x| values(x).count() != native)
        || parts.opened_radius.iter().any(|x| x.len() != native || x.iter().any(Rat::is_negative))
        || parts.anchors.len() != phases.aperture()
        || parts.anchors.iter().any(|a| a.len() != word.field.ring(phases.ring()).width())
        || parts.window_energies.len() != word.field.contacts().len()
        || !parts.rides.binds(word)
        || word.station_execution_issuance().is_none_or(|x| !parts.execution.witnesses(x))
    { return refuse("the issued coupled response binds its actual opening, full populations and common execution"); }
    let matrix = ExactRatMatrix::shaped(rows, parameters, parts.matrix)?;
    let radius_matrix = parts.radius.map(|x| ExactRatMatrix::shaped(rows, parameters, x)).transpose()?;
    let opening = ExactRatMatrix::shaped(rows, native.checked_add(world).ok_or(HnnError::CountOverflow)?, parts.opening)?;
    let matrix_bits = matrix.entries().iter()
        .chain(radius_matrix.iter().flat_map(|x| x.entries())).chain(opening.entries())
        .try_fold(0u64, |bits,x| bits.checked_add(x.numer().bits())
            .and_then(|b| b.checked_add(x.denom().bits())).ok_or(HnnError::CountOverflow))?;
    if matrix_bits > budget.bits { return refuse("the coupled response exceeds its declared matrix bit budget"); }
    Ok(HeldRun {
        response: ContactStationResponse {
            producing_commit:theta.commit(), current:current.clone(), opened_at:word.opened_at(),
            receiver:phases.ring(), grain:phases.grain(),
            station_ticks:phases.epochs().map(|t| word.opened_at().checked_add(t)
                .ok_or(HnnError::CountOverflow)).collect::<Result<Vec<_>,_>>()?,
            coordinates:held.coordinates().to_vec(), matrix, radius_matrix, matrix_bits,
            rows_per_station:map.rows(), window_energies:parts.window_energies,
            opening, opening_world_coordinates:world,
        },
        execution:parts.execution, rides:parts.rides, station_anchors:parts.anchors,
        producing:held.producing.clone(), opened:parts.opened, opened_radius:parts.opened_radius,
        recorded_input:word.recording.as_ref().map(super::super::super::recording::RecordedInputBinding::of).transpose()?,
        coupled_opening:Some(parts.future),
    })
}
