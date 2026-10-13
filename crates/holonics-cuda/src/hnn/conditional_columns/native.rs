//! CUDA realization at the native full-panel contact consumer. The native owner
//! supplies units, operator, meshes, fresh forcing and publication authority.

use super::*;
use holonics::hnn::HnnError;
use holonics::hnn::word::variation::{
    ConditionalColumnImage, ConditionalColumnOperator, ConditionalColumnRealization,
    ConditionalColumnTick, ContactCoordinate,
};

#[derive(Clone, Debug, Default)]
pub struct NativeColumnCostReading {
    pub calls: usize,
    pub total_ns: u128,
    pub scale_and_decode_ns: u128,
    pub operator_remounts: usize,
    pub descriptor_reuses: usize,
    pub opening_uploads_avoided: usize,
    pub resident_bytes_peak: usize,
    pub kernel_workspace_bytes_bound: usize,
    pub scaled_copy_bits_peak: u64,
    pub descriptor_staging_bits_peak: u64,
    pub device: ColumnCostReading,
}

fn add_cost(to: &mut ColumnCostReading, from: ColumnCostReading) {
    macro_rules! add { ($($field:ident),* $(,)?) => { $(to.$field += from.$field;)* }; }
    add!(
        mount_ns,
        mount_upload_bytes,
        forcing_prepare_ns,
        opening_prepare_ns,
        opening_upload_ns,
        forcing_upload_ns,
        kernel_phase_ns,
        status_read_ns,
        panel_read_ns,
        forcing_upload_bytes,
        opening_upload_bytes,
        readback_bytes,
        advances,
        panel_reads,
        opening_refreshes
    );
}

fn rat_bits<'a>(values: impl IntoIterator<Item = &'a Rat>) -> Result<u64, HnnError> {
    values.into_iter().try_fold(0u64, |bits, value| {
        bits.checked_add(value.numer().bits())
            .and_then(|x| x.checked_add(value.denom().bits()))
            .ok_or(HnnError::CountOverflow)
    })
}

// Only the contemporary descriptor is retained. Exact native equality is checked
// before reuse; no stamp hash or collection of former producing points is used.
struct NativeDescriptor {
    units: Vec<Rat>,
    directions: Vec<ContactCoordinate>,
    center_meshes: Vec<Vec<Rat>>,
    radius_meshes: Vec<Vec<Rat>>,
    envelopes: Vec<Vec<Rat>>,
    center_mesh: Vec<Rat>,
    radius_mesh: Vec<Rat>,
    envelope: Vec<Vec<Rat>>,
}
impl NativeDescriptor {
    fn matches(&self, tick: &ConditionalColumnTick<'_>) -> bool {
        self.units == tick.raw_basis_units()
            && self.directions == tick.directions()
            && self.center_meshes == tick.center_meshes()
            && self.radius_meshes == tick.radius_meshes()
            && self.envelopes == tick.envelopes()
    }
    fn from_tick(tick: &ConditionalColumnTick<'_>) -> Result<Self, ColumnError> {
        let units = tick.raw_basis_units();
        let center_mesh: Vec<_> = tick.center_meshes()[0]
            .iter()
            .map(|q| q * &units[0])
            .collect();
        let radius_mesh: Vec<_> = tick.radius_meshes()[0]
            .iter()
            .map(|q| q * &units[0])
            .collect();
        for (meshes, common) in [
            (tick.center_meshes(), &center_mesh),
            (tick.radius_meshes(), &radius_mesh),
        ] {
            for (column, unit) in meshes.iter().zip(units) {
                if column.len() != common.len()
                    || column.iter().zip(common).any(|(q, c)| q * unit != *c)
                {
                    return Err(ColumnError::Domain(
                        "native raw-unit scaling preserves each distinct center/radius mesh exactly",
                    ));
                }
            }
        }
        let envelope = tick
            .envelopes()
            .iter()
            .zip(units)
            .map(|(column, u)| column.iter().map(|x| x * u).collect())
            .collect();
        Ok(Self {
            units: units.to_vec(),
            directions: tick.directions().to_vec(),
            center_meshes: tick.center_meshes().to_vec(),
            radius_meshes: tick.radius_meshes().to_vec(),
            envelopes: tick.envelopes().to_vec(),
            center_mesh,
            radius_mesh,
            envelope,
        })
    }
    fn stored_bits(&self) -> Result<u64, HnnError> {
        let numeric = rat_bits(
            self.units
                .iter()
                .chain(&self.center_mesh)
                .chain(&self.radius_mesh)
                .chain(self.center_meshes.iter().flatten())
                .chain(self.radius_meshes.iter().flatten())
                .chain(self.envelopes.iter().flatten())
                .chain(self.envelope.iter().flatten()),
        )?;
        let directions = u64::try_from(self.directions.len())
            .ok()
            .and_then(|n| n.checked_mul((4 * usize::BITS) as u64))
            .ok_or(HnnError::CountOverflow)?;
        numeric
            .checked_add(directions)
            .ok_or(HnnError::CountOverflow)
    }
}

fn native_counts(
    values: &[Vec<Rat>],
    meshes: &[Vec<Rat>],
    nonnegative: bool,
) -> Result<Vec<i64>, ColumnError> {
    let mut result = Vec::new();
    for (column, mesh) in values.iter().zip(meshes) {
        if column.len() != mesh.len() || mesh.iter().any(|q| !q.is_positive()) {
            return Err(ColumnError::Domain(
                "native mesh counts keep the full positive coordinate descriptor",
            ));
        }
        for (x, q) in column.iter().zip(mesh) {
            if nonnegative && x.is_negative() {
                return Err(ColumnError::Envelope);
            }
            let count = x / q;
            if !count.is_integer() {
                return Err(ColumnError::Domain(
                    "native input lies on its own exact mesh",
                ));
            }
            result.push(count.to_integer().to_i64().ok_or(ColumnError::Counter)?);
        }
    }
    Ok(result)
}

/// The native owner calls this at the tick it just executed. This first join
/// retains the checked contemporary descriptor and acknowledged integer panel.
/// Inputs are rechecked on their native meshes; equal integers omit the refresh
/// upload, and each actual output still returns to the native importing owner.
/// `invalidate` forbids implicit reuse after an unacknowledged native boundary.
pub struct NativeConditionalColumns<'c> {
    card: &'c Card,
    panel: Option<ResidentConditionalColumns<'c, ConditionalColumnOperator>>,
    descriptor: Option<NativeDescriptor>,
    acknowledged_counts: Option<(Vec<i64>, Vec<i64>)>,
    next_clock: Option<usize>,
    unavailable: bool,
    last_error: Option<ColumnError>,
    measure: bool,
    cost: NativeColumnCostReading,
}

impl<'c> NativeConditionalColumns<'c> {
    pub fn new(card: &'c Card) -> Self {
        Self {
            card,
            panel: None,
            descriptor: None,
            acknowledged_counts: None,
            next_clock: None,
            unavailable: false,
            last_error: None,
            measure: false,
            cost: NativeColumnCostReading::default(),
        }
    }

    pub fn measure_cost(&mut self) {
        self.measure = true;
        if let Some(panel) = &mut self.panel {
            panel.measure_cost();
        }
    }

    pub fn last_error(&self) -> Option<&ColumnError> {
        self.last_error.as_ref()
    }

    pub fn is_available(&self) -> bool {
        !self.unavailable && self.panel.as_ref().is_none_or(|p| p.is_available())
    }

    pub fn cost_reading(&self) -> NativeColumnCostReading {
        let mut reading = self.cost.clone();
        if let Some(panel) = &self.panel {
            add_cost(&mut reading.device, panel.cost_reading());
        }
        reading
    }

    pub fn layout_reading(&self) -> Option<&ColumnLayoutReading> {
        self.panel.as_ref().map(ResidentConditionalColumns::reading)
    }

    fn error(&mut self, error: ColumnError) -> HnnError {
        let reason = match &error {
            ColumnError::Device(_) | ColumnError::Unavailable => {
                self.unavailable = true;
                "the CUDA conditional panel is unavailable after runtime uncertainty; explicitly restore a known native point"
            }
            ColumnError::Carrier => {
                "the actual CUDA conditional operands exceed the admitted checked carrier"
            }
            ColumnError::Counter => {
                "the actual CUDA conditional coordinates exceed signed mesh counters"
            }
            ColumnError::Envelope => {
                "the actual CUDA conditional radius exceeds its native declared envelope"
            }
            ColumnError::StaleOperator => {
                "the CUDA conditional point differs from its complete native producing stamp"
            }
            ColumnError::Domain(reason) => *reason,
        };
        self.last_error = Some(error);
        HnnError::Unadmitted { reason }
    }

    fn advance_native(
        &mut self,
        tick: &ConditionalColumnTick<'_>,
    ) -> Result<ConditionalColumnImage, ColumnError> {
        if !self.is_available() {
            return Err(ColumnError::Unavailable);
        }
        if self.next_clock.is_some_and(|clock| tick.clock() != clock) {
            return Err(ColumnError::Domain(
                "a CUDA native panel follows consecutive actual source clocks",
            ));
        }
        let next_clock = tick.clock().checked_add(1).ok_or(ColumnError::Domain(
            "the actual native clock fits its carrier",
        ))?;
        let units = tick.raw_basis_units();
        let p = units.len();
        if p == 0
            || units.iter().any(|u| !u.is_positive())
            || tick.directions().len() != p
            || tick.centers().len() != p
            || tick.radii().len() != p
            || tick.center_meshes().len() != p
            || tick.radius_meshes().len() != p
            || tick.envelopes().len() != p
            || tick.forcing().len() != p
        {
            return Err(ColumnError::Domain(
                "the native CUDA descriptor carries complete positive raw parameter units",
            ));
        }
        let dimension = tick.operator().signed().rows();
        if dimension == 0
            || [
                tick.centers(),
                tick.radii(),
                tick.center_meshes(),
                tick.radius_meshes(),
                tick.envelopes(),
                tick.forcing(),
            ]
            .iter()
            .any(|rows| rows.iter().any(|row| row.len() != dimension))
        {
            return Err(ColumnError::Domain(
                "the native CUDA descriptor keeps the complete state partition",
            ));
        }
        if self
            .descriptor
            .as_ref()
            .is_some_and(|d| d.units != units || d.directions != tick.directions())
        {
            return Err(ColumnError::Domain(
                "a changing raw parameter basis requires its native transport before CUDA reuse",
            ));
        }
        let started = Instant::now();
        let descriptor_changed = self.descriptor.as_ref().is_none_or(|d| !d.matches(tick));
        let changed_descriptor = if descriptor_changed {
            Some(NativeDescriptor::from_tick(tick)?)
        } else {
            self.cost.descriptor_reuses += 1;
            None
        };
        // While a descriptor changes, the prior descriptor and its candidate
        // coexist. Charge that extra candidate as peak staging as well.
        if let Some(changed) = &changed_descriptor {
            let bits = changed
                .stored_bits()
                .map_err(|_| ColumnError::Domain("descriptor staging fits its bit carrier"))?;
            self.cost.descriptor_staging_bits_peak =
                self.cost.descriptor_staging_bits_peak.max(bits);
        }
        // Admission failure cannot replace the current descriptor before remount.
        let descriptor = changed_descriptor
            .as_ref()
            .or(self.descriptor.as_ref())
            .expect("checked above");
        let center = native_counts(tick.centers(), &descriptor.center_meshes, false)?;
        let radius = native_counts(tick.radii(), &descriptor.radius_meshes, true)?;
        if tick
            .radii()
            .iter()
            .zip(&descriptor.envelopes)
            .any(|(e, b)| e.iter().zip(b).any(|(e, b)| e > b))
        {
            return Err(ColumnError::Envelope);
        }
        // (u*b)/(u*q)=b/q. No scaled rational forcing/current panel is materialized.
        let forcing: Vec<Vec<Rat>> = tick
            .forcing()
            .iter()
            .zip(&descriptor.center_meshes)
            .map(|(column, mesh)| column.iter().zip(mesh).map(|(b, q)| b / q).collect())
            .collect();
        let copies_bits = rat_bits(forcing.iter().flatten()).map_err(|_| {
            ColumnError::Domain("native conversion copies fit their bit-count carrier")
        })?;
        self.cost.scaled_copy_bits_peak = self.cost.scaled_copy_bits_peak.max(copies_bits);
        if self.measure {
            self.cost.scale_and_decode_ns += started.elapsed().as_nanos();
        }
        let operator = tick.operator();
        let signed = operator.signed();
        let absolute = operator.absolute();
        let point_changed = self
            .panel
            .as_ref()
            .is_none_or(|panel| !panel.stamp.same_point(operator));
        if point_changed
            && (absolute.rows() != signed.rows()
                || absolute.columns() != signed.columns()
                || (0..signed.rows()).any(|row| {
                    (0..signed.columns()).any(|column| {
                        absolute.get(row, column).expect("shape checked")
                            != &signed.get(row, column).expect("declared shape").abs()
                    })
                }))
        {
            return Err(ColumnError::Domain(
                "the native exported radius map is the absolute full signed conditional operator",
            ));
        }
        let remount = point_changed || descriptor_changed;
        if remount {
            let followed = if let Some(prior) = self.panel.take() {
                add_cost(&mut self.cost.device, prior.cost_reading());
                prior.ticks
            } else {
                0
            };
            let mut panel = ResidentConditionalColumns::mount_counts(
                self.card,
                operator.clone(),
                operator.signed().clone(),
                descriptor.center_mesh.clone(),
                descriptor.radius_mesh.clone(),
                descriptor.envelope.clone(),
                center,
                radius,
            )?;
            panel.ticks = followed;
            if self.measure {
                panel.measure_cost();
            }
            self.cost.operator_remounts += 1;
            self.cost.resident_bytes_peak = self
                .cost
                .resident_bytes_peak
                .max(panel.reading().resident_bytes);
            let layout = panel.layout(APPLY, p * panel.center_mesh.len(), false)?;
            let threads = layout.grid.x as usize * layout.block.x as usize;
            let workspace = threads
                .checked_mul(panel.reading().local_octets_per_thread)
                .ok_or(ColumnError::Domain(
                    "the lowered kernel workspace fits its byte-count carrier",
                ))?;
            self.cost.kernel_workspace_bytes_bound =
                self.cost.kernel_workspace_bytes_bound.max(workspace);
            self.panel = Some(panel);
        } else if self
            .acknowledged_counts
            .as_ref()
            .is_some_and(|(c, r)| c == &center && r == &radius)
        {
            self.cost.opening_uploads_avoided += 1;
        } else {
            self.panel.as_mut().expect("held above").refresh_counts(
                &center,
                &radius,
                Instant::now(),
            )?;
        }
        let panel = self.panel.as_mut().expect("mounted above");
        panel.advance_normalized(operator, operator.signed(), &forcing)?;
        let (centers, radii) = panel.read_counts()?;
        let started = Instant::now();
        let decode = |counts: &[i64], meshes: &[Vec<Rat>]| {
            counts
                .chunks(dimension)
                .zip(meshes)
                .map(|(column, mesh)| {
                    column
                        .iter()
                        .zip(mesh)
                        .map(|(&x, q)| integer(x) * q)
                        .collect()
                })
                .collect()
        };
        let image = ConditionalColumnImage {
            centers: decode(&centers, &descriptor.center_meshes),
            radii: decode(&radii, &descriptor.radius_meshes),
        };
        if self.measure {
            self.cost.scale_and_decode_ns += started.elapsed().as_nanos();
        }
        // One contemporary numeric mirror, obtained from the acknowledged read.
        // Native publication still owns acceptance; invalidate makes this unusable.
        self.acknowledged_counts = Some((centers, radii));
        if let Some(descriptor) = changed_descriptor {
            self.descriptor = Some(descriptor);
        }
        self.next_clock = Some(next_clock);
        Ok(image)
    }
}

impl ConditionalColumnRealization for NativeConditionalColumns<'_> {
    fn advance(
        &mut self,
        tick: &ConditionalColumnTick<'_>,
    ) -> Result<ConditionalColumnImage, HnnError> {
        let started = Instant::now();
        let result = self.advance_native(tick);
        if self.measure {
            self.cost.calls += 1;
            self.cost.total_ns += started.elapsed().as_nanos();
        }
        match result {
            Ok(image) => {
                self.last_error = None;
                Ok(image)
            }
            Err(error) => Err(self.error(error)),
        }
    }

    fn additional_bits(&self) -> Result<u64, HnnError> {
        let descriptor_bits = self
            .descriptor
            .as_ref()
            .map_or(Ok(0), NativeDescriptor::stored_bits)?;
        let mirror_bits = self.acknowledged_counts.as_ref().map_or(Ok(0), |(c, r)| {
            u64::try_from(c.len() + r.len())
                .ok()
                .and_then(|n| n.checked_mul(64))
                .ok_or(HnnError::CountOverflow)
        })?;
        let Some(panel) = &self.panel else {
            return descriptor_bits
                .checked_add(mirror_bits)
                .ok_or(HnnError::CountOverflow);
        };
        // Count physical device words and a full mirrored host wire staging bound,
        // the actual lowered per-thread workspace bound, scaled numeric copies,
        // and both retained native stamp/matrix/descriptor copies. This is a
        // finite present-workspace charge, not an indefinite-capacity statement.
        let bytes = panel
            .reading()
            .resident_bytes
            .checked_mul(2)
            .and_then(|n| n.checked_add(self.cost.kernel_workspace_bytes_bound))
            .ok_or(HnnError::CountOverflow)?;
        let mut bits = u64::try_from(bytes)
            .ok()
            .and_then(|n| n.checked_mul(8))
            .ok_or(HnnError::CountOverflow)?;
        for extra in [
            panel.stamp.stored_bits()?,
            rat_bits((0..panel.operator.rows()).flat_map(|row| {
                (0..panel.operator.columns()).map(move |column| {
                    panel
                        .operator
                        .get(row, column)
                        .expect("declared matrix shape")
                })
            }))?,
            rat_bits(
                panel
                    .center_mesh
                    .iter()
                    .chain(&panel.radius_mesh)
                    .chain(panel.envelope.iter().flatten()),
            )?,
            descriptor_bits,
            mirror_bits,
            self.cost.descriptor_staging_bits_peak,
            self.cost.scaled_copy_bits_peak,
            u64::try_from(panel.vectors * panel.center_mesh.len())
                .ok()
                .and_then(|n| n.checked_mul(128))
                .ok_or(HnnError::CountOverflow)?,
        ] {
            bits = bits.checked_add(extra).ok_or(HnnError::CountOverflow)?;
        }
        Ok(bits)
    }

    fn invalidate(&mut self) {
        self.unavailable = true;
        if let Some(panel) = &self.panel {
            panel.available.set(false);
        }
    }
}
