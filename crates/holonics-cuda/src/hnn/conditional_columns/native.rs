//! CUDA realization at the native full-panel contact consumer. The native owner
//! supplies units, operator, meshes, fresh forcing and publication authority.

use super::*;
use holonics::hnn::HnnError;
use holonics::hnn::word::variation::{
    ConditionalColumnImage, ConditionalColumnOperator, ConditionalColumnRealization,
    ConditionalColumnTick,
};

#[derive(Clone, Debug, Default)]
pub struct NativeColumnCostReading {
    pub calls: usize,
    pub total_ns: u128,
    pub scale_and_decode_ns: u128,
    pub operator_remounts: usize,
    pub resident_bytes_peak: usize,
    pub kernel_workspace_bytes_bound: usize,
    pub scaled_copy_bits_peak: u64,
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

/// The native owner calls this at the tick it just executed. This first join
/// transfers the current panel in and its image out at each native publication;
/// the buffers are retained, and those transfers are measured explicitly.
/// `invalidate` forbids implicit reuse after an unacknowledged native boundary.
pub struct NativeConditionalColumns<'c> {
    card: &'c Card,
    panel: Option<ResidentConditionalColumns<'c, ConditionalColumnOperator>>,
    units: Option<Vec<Rat>>,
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
            units: None,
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
        if self.units.as_ref().is_some_and(|held| held != units) {
            return Err(ColumnError::Domain(
                "a changing raw parameter basis requires its native transport before CUDA reuse",
            ));
        }
        let started = Instant::now();
        let center_mesh: Vec<Rat> = tick.center_meshes()[0]
            .iter()
            .map(|q| q * &units[0])
            .collect();
        let radius_mesh: Vec<Rat> = tick.radius_meshes()[0]
            .iter()
            .map(|q| q * &units[0])
            .collect();
        let scale = |values: &[Vec<Rat>]| -> Result<Vec<Vec<Rat>>, ColumnError> {
            values
                .iter()
                .zip(units)
                .map(|(column, unit)| {
                    if column.len() != center_mesh.len() {
                        return Err(ColumnError::Domain(
                            "a CUDA native panel keeps the complete state partition",
                        ));
                    }
                    Ok(column.iter().map(|x| x * unit).collect())
                })
                .collect()
        };
        if scale(tick.center_meshes())?
            .iter()
            .any(|q| q != &center_mesh)
            || scale(tick.radius_meshes())?
                .iter()
                .any(|q| q != &radius_mesh)
        {
            return Err(ColumnError::Domain(
                "native raw-unit scaling must preserve each distinct center/radius mesh exactly",
            ));
        }
        let center = scale(tick.centers())?;
        let radius = scale(tick.radii())?;
        let envelope = scale(tick.envelopes())?;
        let forcing = scale(tick.forcing())?;
        let scaled_bits = rat_bits(
            center
                .iter()
                .flatten()
                .chain(radius.iter().flatten())
                .chain(envelope.iter().flatten())
                .chain(forcing.iter().flatten())
                .chain(&center_mesh)
                .chain(&radius_mesh),
        )
        .map_err(|_| ColumnError::Domain("the scaled native copies fit their bit-count carrier"))?;
        self.cost.scaled_copy_bits_peak = self.cost.scaled_copy_bits_peak.max(scaled_bits);
        if self.measure {
            self.cost.scale_and_decode_ns += started.elapsed().as_nanos();
        }
        let operator = tick.operator();
        let signed = operator.signed();
        let absolute = operator.absolute();
        if absolute.rows() != signed.rows()
            || absolute.columns() != signed.columns()
            || (0..signed.rows()).any(|row| {
                (0..signed.columns()).any(|column| {
                    absolute.get(row, column).expect("shape checked")
                        != &signed.get(row, column).expect("declared shape").abs()
                })
            })
        {
            return Err(ColumnError::Domain(
                "the native exported radius map is the absolute full signed conditional operator",
            ));
        }
        let remount = self.panel.as_ref().is_none_or(|panel| {
            !panel.stamp.same_point(operator)
                || panel.center_mesh != center_mesh
                || panel.radius_mesh != radius_mesh
                || panel.envelope != envelope
        });
        if remount {
            let followed = if let Some(prior) = self.panel.take() {
                add_cost(&mut self.cost.device, prior.cost_reading());
                prior.ticks
            } else {
                0
            };
            let mut panel = ResidentConditionalColumns::mount(
                self.card,
                operator.clone(),
                operator.signed().clone(),
                center_mesh,
                radius_mesh,
                envelope,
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
        } else {
            self.panel
                .as_mut()
                .expect("held above")
                .refresh(&center, &radius)?;
        }
        let panel = self.panel.as_mut().expect("mounted above");
        panel.advance(operator, operator.signed(), &forcing)?;
        let (centers, radii) = panel.read_panel()?;
        let started = Instant::now();
        let decode = |values: &[Vec<Rat>]| {
            values
                .iter()
                .zip(units)
                .map(|(column, unit)| column.iter().map(|x| x / unit).collect())
                .collect()
        };
        let image = ConditionalColumnImage {
            centers: decode(&centers),
            radii: decode(&radii),
        };
        if self.measure {
            self.cost.scale_and_decode_ns += started.elapsed().as_nanos();
        }
        self.units = Some(units.to_vec());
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
        let Some(panel) = &self.panel else {
            return Ok(0);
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
            rat_bits(self.units.iter().flatten())?,
            self.cost.scaled_copy_bits_peak,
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
