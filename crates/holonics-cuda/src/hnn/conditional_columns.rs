//! Resident finite conditional columns in the source owner's positive mesh (Refs #76 #73).
//!
//! This realizes `c'=nearest(Tc+b)`, `r'=ceil(|T|r+|Tc+b-c'|)` exactly, with
//! separate positive center and radius meshes, preserving the native finite policy.
//! It does not select a finite policy, authorize a comparison, freeze a producer,
//! or supply an active-J native checkpoint. The caller supplies the complete
//! actual coefficient/phase/shape/recording stamp; an equal matrix alone is not
//! native producing authority. Unsupported carriers refuse without host fallback.
//!
//! In mesh coordinates, `A_ij=T_ij q_j/q_i`. Each row has its own exact rational
//! chart. Thus a recording's odd denominator does not enlarge unrelated rows,
//! and a change of physical units can cancel a large raw coefficient BEFORE
//! carrier selection. The absolute map is precisely `|A|`, not a product of
//! absolute stage maps. Center and radius remain resident across advances.

use super::DeviceError;
use super::card::{Card, CardBuffer, Layout, Realization, copy_layout};
use crate::cuda::Dim3;
use core::ffi::c_void;
use holonics::ratio::linear::ExactRatMatrix;
use holonics::ratio::{Rat, integer};
use num_bigint::{BigInt, Sign};
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::cell::Cell;
use std::time::Instant;

const APPLY: &str = "hnn_conditional_columns";
const STATUS: &str = "hnn_conditional_status";
const COMMIT: &str = "hnn_conditional_commit";

/// Numeric refusals preserve the panel. A runtime device error makes its state
/// unavailable until a known numeric checkpoint is explicitly restored.
#[derive(Debug, thiserror::Error)]
pub enum ColumnError {
    #[error(transparent)]
    Device(#[from] DeviceError),
    #[error("conditional columns: {0}")]
    Domain(&'static str),
    #[error("conditional column integers require more than the admitted 256-bit realization")]
    Carrier,
    #[error("conditional column mesh coordinates require more than signed 64 bits")]
    Counter,
    #[error("conditional column radius exceeds the source owner's envelope")]
    Envelope,
    #[error("conditional columns require their actual complete coefficient stamp and matrix")]
    StaleOperator,
    #[error("conditional column device state is unavailable; restore a known numeric checkpoint")]
    Unavailable,
}

#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct WireInteger {
    limb: [u32; 8],
    negative: u32,
    overflow: u32,
}

fn wire(value: &BigInt) -> Result<WireInteger, ColumnError> {
    let (sign, digits) = value.to_u32_digits();
    if digits.len() > 8 {
        return Err(ColumnError::Carrier);
    }
    let mut result = WireInteger {
        negative: u32::from(sign == Sign::Minus),
        ..Default::default()
    };
    result.limb[..digits.len()].copy_from_slice(&digits);
    Ok(result)
}

fn lcm(a: &BigInt, b: &BigInt) -> BigInt {
    let (mut x, mut y) = (a.clone(), b.clone());
    while !y.is_zero() {
        let next = x % &y;
        x = y;
        y = next;
    }
    a / x * b
}

#[derive(PartialEq, Eq)]
struct Rows {
    offset: Vec<u32>,
    index: Vec<u32>,
    coefficient: Vec<WireInteger>,
    narrow: Vec<i64>,
    narrow_row: Vec<u32>,
    denominator: Vec<WireInteger>,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct RowView {
    offset: u64,
    index: u64,
    coefficient: u64,
    narrow: u64,
    narrow_row: u64,
    denominator: u64,
}

struct RowBuffers<'c> {
    offset: CardBuffer<'c, u32>,
    index: CardBuffer<'c, u32>,
    coefficient: CardBuffer<'c, WireInteger>,
    narrow: CardBuffer<'c, i64>,
    narrow_row: CardBuffer<'c, u32>,
    denominator: CardBuffer<'c, WireInteger>,
}

impl Rows {
    fn upload_bytes(&self) -> usize {
        (self.offset.len() + self.index.len() + self.narrow_row.len()) * 4
            + (self.coefficient.len() + self.denominator.len())
                * core::mem::size_of::<WireInteger>()
            + self.narrow.len() * 8
    }

    fn resident_bytes(&self) -> usize {
        (self.offset.len() + self.index.len().max(1) + self.narrow_row.len()) * 4
            + (self.coefficient.len().max(1) + self.denominator.len())
                * core::mem::size_of::<WireInteger>()
            + self.narrow.len().max(1) * 8
    }

    fn upload<'c>(&self, card: &'c Card) -> Result<RowBuffers<'c>, ColumnError> {
        Ok(RowBuffers {
            offset: card.upload(&self.offset)?,
            index: card.upload(&self.index)?,
            coefficient: card.upload(&self.coefficient)?,
            narrow: card.upload(&self.narrow)?,
            narrow_row: card.upload(&self.narrow_row)?,
            denominator: card.upload(&self.denominator)?,
        })
    }
}

impl RowBuffers<'_> {
    fn view(&self) -> RowView {
        RowView {
            offset: self.offset.device_ptr(),
            index: self.index.device_ptr(),
            coefficient: self.coefficient.device_ptr(),
            narrow: self.narrow.device_ptr(),
            narrow_row: self.narrow_row.device_ptr(),
            denominator: self.denominator.device_ptr(),
        }
    }
}

fn rows(matrix: &ExactRatMatrix, mesh: &[Rat]) -> Result<Rows, ColumnError> {
    let n = mesh.len();
    if n == 0
        || matrix.rows() != n
        || matrix.columns() != n
        || mesh.iter().any(|q| !q.is_positive())
    {
        return Err(ColumnError::Domain(
            "a nonempty square operator and one positive mesh per coordinate",
        ));
    }
    let mut result = Rows {
        offset: vec![0],
        index: Vec::new(),
        coefficient: Vec::new(),
        narrow: Vec::new(),
        narrow_row: Vec::new(),
        denominator: Vec::new(),
    };
    for i in 0..n {
        let row = (0..n)
            .map(|j| matrix.get(i, j).expect("shape checked") * &mesh[j] / &mesh[i])
            .collect::<Vec<_>>();
        let denominator = row.iter().fold(BigInt::one(), |d, x| lcm(&d, x.denom()));
        let mut narrow = true;
        let mut bounded = true;
        for (j, value) in row.iter().enumerate() {
            if value.is_zero() {
                continue;
            }
            let numerator = value.numer() * (&denominator / value.denom());
            let small = numerator.to_i64();
            narrow &= small.is_some();
            bounded &= numerator.magnitude().bits() <= 127;
            result.index.push(
                u32::try_from(j)
                    .map_err(|_| ColumnError::Domain("the coordinate fits the device wire"))?,
            );
            result.coefficient.push(wire(&numerator)?);
            result.narrow.push(small.unwrap_or(0));
        }
        result.offset.push(
            u32::try_from(result.index.len())
                .map_err(|_| ColumnError::Domain("the operator fits the device wire"))?,
        );
        result.narrow_row.push(if narrow {
            1
        } else if bounded {
            2
        } else {
            0
        });
        result.denominator.push(wire(&denominator)?);
    }
    Ok(result)
}

/// Device-independent numeric panel state. Its mesh, full stamp and operator are
/// checked on restore; this is not a full native material/source checkpoint.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConditionalColumnState<S> {
    stamp: S,
    operator: ExactRatMatrix,
    center_mesh: Vec<Rat>,
    radius_mesh: Vec<Rat>,
    envelope: Vec<Vec<Rat>>,
    center: Vec<Vec<Rat>>,
    radius: Vec<Vec<Rat>>,
    ticks: usize,
}

impl<S> ConditionalColumnState<S> {
    pub fn centers(&self) -> &[Vec<Rat>] {
        &self.center
    }
    pub fn radii(&self) -> &[Vec<Rat>] {
        &self.radius
    }
    pub fn ticks(&self) -> usize {
        self.ticks
    }
}

/// One row width selection and all resident bytes, separate from logical native bits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ColumnLayoutReading {
    pub rows: usize,
    pub columns: usize,
    pub nonzero_coefficients: usize,
    pub narrow_rows: usize,
    pub bounded_rows: usize,
    pub limb_rows: usize,
    pub radius_nonzero_coefficients: usize,
    pub shared_row_maps: bool,
    pub resident_bytes: usize,
    /// Lowered CUDA workspace/registration readings, not a whole-device peak.
    pub registers_per_thread: u32,
    pub local_octets_per_thread: usize,
}

/// Exterior wall readings at explicit stream fences. The kernel phase includes
/// launch and synchronization overhead; it is not a CUDA device-event duration.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ColumnCostReading {
    pub mount_ns: u128,
    pub mount_upload_bytes: usize,
    pub forcing_prepare_ns: u128,
    pub opening_prepare_ns: u128,
    pub opening_upload_ns: u128,
    pub forcing_upload_ns: u128,
    pub kernel_phase_ns: u128,
    pub status_read_ns: u128,
    pub panel_read_ns: u128,
    pub forcing_upload_bytes: usize,
    pub opening_upload_bytes: usize,
    pub readback_bytes: usize,
    pub advances: usize,
    pub panel_reads: usize,
    pub opening_refreshes: usize,
}

/// An admitted complete panel. Inputs and outputs use exact mesh coordinates;
/// forcing crosses once per actual advance, and centers/radii never cross until
/// an explicit `state` read. All cells stage before the whole-panel status commit.
pub struct ResidentConditionalColumns<'c, S> {
    card: &'c Card,
    stamp: S,
    operator: ExactRatMatrix,
    center_mesh: Vec<Rat>,
    radius_mesh: Vec<Rat>,
    envelope: Vec<Vec<Rat>>,
    vectors: usize,
    ticks: usize,
    available: Cell<bool>,
    cost: Cell<ColumnCostReading>,
    measure_cost: bool,
    reading: ColumnLayoutReading,
    center_rows: RowBuffers<'c>,
    radius_rows: Option<RowBuffers<'c>>,
    common_denominator: CardBuffer<'c, WireInteger>,
    center_weight: CardBuffer<'c, WireInteger>,
    radius_weight: CardBuffer<'c, WireInteger>,
    mesh_ratio_n: CardBuffer<'c, WireInteger>,
    mesh_ratio_d: CardBuffer<'c, WireInteger>,
    center: CardBuffer<'c, i64>,
    radius: CardBuffer<'c, i64>,
    next_center: CardBuffer<'c, i64>,
    next_radius: CardBuffer<'c, i64>,
    forcing_n: CardBuffer<'c, WireInteger>,
    forcing_d: CardBuffer<'c, WireInteger>,
    bound_n: CardBuffer<'c, WireInteger>,
    bound_d: CardBuffer<'c, WireInteger>,
    status: CardBuffer<'c, u32>,
    joined: CardBuffer<'c, u32>,
}

fn counters(values: &[Vec<Rat>], mesh: &[Rat], nonnegative: bool) -> Result<Vec<i64>, ColumnError> {
    if mesh.is_empty() || mesh.iter().any(|q| !q.is_positive()) {
        return Err(ColumnError::Domain(
            "mesh counts require a nonempty positive mesh",
        ));
    }
    let mut result = Vec::new();
    for column in values {
        if column.len() != mesh.len() {
            return Err(ColumnError::Domain(
                "every column keeps the full coordinate shape",
            ));
        }
        for (value, q) in column.iter().zip(mesh) {
            if nonnegative && value.is_negative() {
                return Err(ColumnError::Domain("radius and envelope are nonnegative"));
            }
            let ratio = value / q;
            if !ratio.is_integer() {
                return Err(ColumnError::Domain(
                    "the actual opening lies on its declared mesh",
                ));
            }
            result.push(ratio.to_integer().to_i64().ok_or(ColumnError::Counter)?);
        }
    }
    Ok(result)
}

impl<'c, S: Clone + PartialEq> ResidentConditionalColumns<'c, S> {
    #[allow(clippy::too_many_arguments)]
    pub fn mount(
        card: &'c Card,
        stamp: S,
        operator: ExactRatMatrix,
        center_mesh: Vec<Rat>,
        radius_mesh: Vec<Rat>,
        envelope: Vec<Vec<Rat>>,
        center: Vec<Vec<Rat>>,
        radius: Vec<Vec<Rat>>,
    ) -> Result<Self, ColumnError> {
        if center.len() != envelope.len() || radius.len() != envelope.len() {
            return Err(ColumnError::Domain(
                "the opening has the complete population",
            ));
        }
        let centers = counters(&center, &center_mesh, false)?;
        let radii = counters(&radius, &radius_mesh, true)?;
        Self::mount_counts(
            card,
            stamp,
            operator,
            center_mesh,
            radius_mesh,
            envelope,
            centers,
            radii,
        )
    }

    // Native positive raw units cancel in each count: (u*x)/(u*q)=x/q.
    // The native adapter validates its own per-column mesh before calling here.
    #[allow(clippy::too_many_arguments)]
    fn mount_counts(
        card: &'c Card,
        stamp: S,
        operator: ExactRatMatrix,
        center_mesh: Vec<Rat>,
        radius_mesh: Vec<Rat>,
        envelope: Vec<Vec<Rat>>,
        centers: Vec<i64>,
        radii: Vec<i64>,
    ) -> Result<Self, ColumnError> {
        let mount_started = Instant::now();
        let encoded = rows(&operator, &center_mesh)?;
        let radius_encoded = rows(&operator, &radius_mesh)?;
        let n = center_mesh.len();
        if radius_mesh.len() != n {
            return Err(ColumnError::Domain(
                "center and radius meshes have the complete state shape",
            ));
        }
        let mut common_denominator = Vec::with_capacity(n);
        let mut center_weight = Vec::with_capacity(n);
        let mut radius_weight = Vec::with_capacity(n);
        let mut mesh_ratio_n = Vec::with_capacity(n);
        let mut mesh_ratio_d = Vec::with_capacity(n);
        for i in 0..n {
            let dc = BigInt::new(Sign::Plus, encoded.denominator[i].limb.to_vec());
            let dr = BigInt::new(Sign::Plus, radius_encoded.denominator[i].limb.to_vec());
            let common = lcm(&dc, &dr);
            center_weight.push(wire(&(&common / dc))?);
            radius_weight.push(wire(&(&common / dr))?);
            common_denominator.push(wire(&common)?);
            let ratio = &center_mesh[i] / &radius_mesh[i];
            mesh_ratio_n.push(wire(ratio.numer())?);
            mesh_ratio_d.push(wire(ratio.denom())?);
        }
        let vectors = envelope.len();
        let count = n
            .checked_mul(vectors)
            .filter(|&x| x > 0 && u32::try_from(x).is_ok())
            .ok_or(ColumnError::Domain(
                "the complete panel fits the positive device wire",
            ))?;
        if centers.len() != count || radii.len() != count || radii.iter().any(|&r| r < 0) {
            return Err(ColumnError::Domain(
                "the integer opening has the complete nonnegative-radius population",
            ));
        }
        let mut bound_n = Vec::with_capacity(count);
        let mut bound_d = Vec::with_capacity(count);
        for (errors, bounds) in radii.chunks(n).zip(&envelope) {
            if bounds.len() != n {
                return Err(ColumnError::Domain(
                    "each envelope keeps the complete state shape",
                ));
            }
            for ((error, bound), q) in errors.iter().zip(bounds).zip(&radius_mesh) {
                if bound.is_negative() || integer(*error) * q > *bound {
                    return Err(ColumnError::Envelope);
                }
                let ratio = bound / q;
                bound_n.push(wire(ratio.numer())?);
                bound_d.push(wire(ratio.denom())?);
            }
        }
        let narrow_rows = encoded.narrow_row.iter().filter(|&&x| x == 1).count();
        let bounded_rows = encoded.narrow_row.iter().filter(|&&x| x == 2).count();
        // Card::alloc reserves one element even for an empty coefficient/index
        // buffer. Count those physical words too, rather than only logical entries.
        let separate_rows = encoded != radius_encoded;
        let bytes = encoded.resident_bytes()
            + if separate_rows {
                radius_encoded.resident_bytes()
            } else {
                0
            }
            + 5 * n * core::mem::size_of::<WireInteger>()
            + count * (4 * 8 + 4 * core::mem::size_of::<WireInteger>() + 4)
            + 4;
        if bytes > card.census().memory.free_bytes {
            return Err(ColumnError::Domain(
                "the admitted resident panel fits the device's available memory",
            ));
        }
        let entry = card.entry(APPLY)?;
        let reading = ColumnLayoutReading {
            rows: n,
            columns: vectors,
            nonzero_coefficients: encoded.index.len(),
            narrow_rows,
            bounded_rows,
            limb_rows: n - narrow_rows - bounded_rows,
            radius_nonzero_coefficients: radius_encoded.index.len(),
            shared_row_maps: !separate_rows,
            resident_bytes: bytes,
            registers_per_thread: entry.registers,
            local_octets_per_thread: entry.local_octets,
        };
        let resident = Self {
            card,
            stamp,
            operator,
            center_mesh,
            radius_mesh,
            envelope,
            vectors,
            ticks: 0,
            available: Cell::new(true),
            cost: Cell::new(ColumnCostReading::default()),
            measure_cost: false,
            reading,
            center_rows: encoded.upload(card)?,
            radius_rows: if separate_rows {
                Some(radius_encoded.upload(card)?)
            } else {
                None
            },
            common_denominator: card.upload(&common_denominator)?,
            center_weight: card.upload(&center_weight)?,
            radius_weight: card.upload(&radius_weight)?,
            mesh_ratio_n: card.upload(&mesh_ratio_n)?,
            mesh_ratio_d: card.upload(&mesh_ratio_d)?,
            center: card.upload(&centers)?,
            radius: card.upload(&radii)?,
            next_center: card.alloc(count)?,
            next_radius: card.alloc(count)?,
            forcing_n: card.alloc(count)?,
            forcing_d: card.alloc(count)?,
            bound_n: card.upload(&bound_n)?,
            bound_d: card.upload(&bound_d)?,
            status: card.alloc(count)?,
            joined: card.zeroed(1)?,
        };
        resident.cost.set(ColumnCostReading {
            mount_ns: mount_started.elapsed().as_nanos(),
            // Staged panels/forcing/status are allocated, not uploaded at mount.
            mount_upload_bytes: encoded.upload_bytes()
                + if separate_rows {
                    radius_encoded.upload_bytes()
                } else {
                    0
                }
                + 5 * n * core::mem::size_of::<WireInteger>()
                + count * (2 * 8 + 2 * core::mem::size_of::<WireInteger>()),
            ..Default::default()
        });
        Ok(resident)
    }

    pub fn reading(&self) -> &ColumnLayoutReading {
        &self.reading
    }

    pub fn is_available(&self) -> bool {
        self.available.get()
    }

    /// Add explicit timing fences for a declared cost read. Ordinary execution
    /// keeps its existing stream order and performs no extra timing fence.
    pub fn measure_cost(&mut self) {
        self.measure_cost = true;
    }

    pub fn cost_reading(&self) -> ColumnCostReading {
        self.cost.get()
    }

    /// Consume a newly admitted native opening/source projection/canonical rebase
    /// in the SAME descriptor. This replaces current numeric coordinates without
    /// resetting the advance count. It grants no native producing authority.
    pub fn refresh(&mut self, center: &[Vec<Rat>], radius: &[Vec<Rat>]) -> Result<(), ColumnError> {
        let started = Instant::now();
        let centers = counters(center, &self.center_mesh, false)?;
        let radii = counters(radius, &self.radius_mesh, true)?;
        self.refresh_counts(&centers, &radii, started)
    }

    fn refresh_counts(
        &mut self,
        centers: &[i64],
        radii: &[i64],
        started: Instant,
    ) -> Result<(), ColumnError> {
        if !self.available.get() {
            return Err(ColumnError::Unavailable);
        }
        let count = self.vectors * self.center_mesh.len();
        if centers.len() != count || radii.len() != count || radii.iter().any(|&r| r < 0) {
            return Err(ColumnError::Domain(
                "a native refresh preserves the complete integer population",
            ));
        }
        for (errors, bounds) in radii.chunks(self.radius_mesh.len()).zip(&self.envelope) {
            if errors
                .iter()
                .zip(bounds)
                .zip(&self.radius_mesh)
                .any(|((&r, b), q)| integer(r) * q > *b)
            {
                return Err(ColumnError::Envelope);
            }
        }
        let mut cost = self.cost.get();
        if self.measure_cost {
            cost.opening_prepare_ns += started.elapsed().as_nanos();
        }
        let uploaded = Instant::now();
        self.available.set(false);
        self.card.write(&self.center, 0, centers)?;
        self.card.write(&self.radius, 0, radii)?;
        self.available.set(true);
        if self.measure_cost {
            cost.opening_upload_ns += uploaded.elapsed().as_nanos();
            cost.opening_upload_bytes += (centers.len() + radii.len()) * 8;
            cost.opening_refreshes += 1;
            self.cost.set(cost);
        }
        Ok(())
    }

    fn layout(
        &self,
        entry: &'static str,
        count: usize,
        single: bool,
    ) -> Result<Layout, ColumnError> {
        let entry = self.card.entry(entry)?;
        let mut layout = copy_layout(self.card.census(), &entry, 1, count)?;
        if !single {
            let blocks = count.div_ceil(layout.block.x as usize);
            let blocks = u32::try_from(blocks)
                .map_err(|_| ColumnError::Domain("the panel fits the device grid"))?;
            if blocks > self.card.census().max_grid.x {
                return Err(ColumnError::Domain("the panel fits the device grid"));
            }
            layout.grid = Dim3::x(blocks);
            layout.realization = Realization::CopyPerBlock {
                copies: u64::from(blocks),
                threads: layout.block.x,
            };
        }
        Ok(layout)
    }

    /// The exact actual forcing for this tick. A stale stamp/matrix, malformed
    /// forcing, carrier or envelope refusal leaves every prior column unchanged.
    pub fn advance(
        &mut self,
        stamp: &S,
        operator: &ExactRatMatrix,
        forcing: &[Vec<Rat>],
    ) -> Result<(), ColumnError> {
        self.advance_with_ack(stamp, operator, forcing, |panel| {
            Ok(panel.card.fetch(&panel.joined)?[0])
        })
    }

    fn advance_with_ack(
        &mut self,
        stamp: &S,
        operator: &ExactRatMatrix,
        forcing: &[Vec<Rat>],
        acknowledge: impl FnOnce(&Self) -> Result<u32, ColumnError>,
    ) -> Result<(), ColumnError> {
        let preparation_started = Instant::now();
        if !self.available.get() {
            return Err(ColumnError::Unavailable);
        }
        if stamp != &self.stamp || operator != &self.operator {
            return Err(ColumnError::StaleOperator);
        }
        if forcing.len() != self.vectors
            || forcing.iter().any(|x| x.len() != self.center_mesh.len())
        {
            return Err(ColumnError::Domain(
                "forcing has the actual complete panel shape",
            ));
        }
        let mut fnumer = Vec::new();
        let mut fdenom = Vec::new();
        for column in forcing {
            for (b, q) in column.iter().zip(&self.center_mesh) {
                let value = b / q;
                fnumer.push(wire(value.numer())?);
                fdenom.push(wire(value.denom())?);
            }
        }
        self.advance_wires(
            stamp,
            operator,
            &fnumer,
            &fdenom,
            preparation_started,
            acknowledge,
        )
    }

    fn advance_normalized(
        &mut self,
        stamp: &S,
        operator: &ExactRatMatrix,
        forcing: &[Vec<Rat>],
    ) -> Result<(), ColumnError> {
        let started = Instant::now();
        if forcing.len() != self.vectors
            || forcing.iter().any(|x| x.len() != self.center_mesh.len())
        {
            return Err(ColumnError::Domain(
                "normalized forcing keeps the complete panel shape",
            ));
        }
        let mut numerator = Vec::new();
        let mut denominator = Vec::new();
        for value in forcing.iter().flatten() {
            numerator.push(wire(value.numer())?);
            denominator.push(wire(value.denom())?);
        }
        self.advance_wires(
            stamp,
            operator,
            &numerator,
            &denominator,
            started,
            |panel| Ok(panel.card.fetch(&panel.joined)?[0]),
        )
    }

    fn advance_wires(
        &mut self,
        stamp: &S,
        operator: &ExactRatMatrix,
        fnumer: &[WireInteger],
        fdenom: &[WireInteger],
        preparation_started: Instant,
        acknowledge: impl FnOnce(&Self) -> Result<u32, ColumnError>,
    ) -> Result<(), ColumnError> {
        if !self.available.get() {
            return Err(ColumnError::Unavailable);
        }
        if stamp != &self.stamp || operator != &self.operator {
            return Err(ColumnError::StaleOperator);
        }
        let next_tick = self
            .ticks
            .checked_add(1)
            .ok_or(ColumnError::Domain("column tick count fits"))?;
        // Until acknowledgement, no read or retry may call this the prior panel.
        // The stream may have committed even when a launch/synchronization/fetch
        // reports a runtime error. Numeric preflight refusals above stay usable.
        let mut cost = self.cost.get();
        if self.measure_cost {
            cost.forcing_prepare_ns += preparation_started.elapsed().as_nanos();
        }
        let upload_started = Instant::now();
        self.available.set(false);
        self.card.write(&self.forcing_n, 0, fnumer)?;
        self.card.write(&self.forcing_d, 0, fdenom)?;
        self.card.write(&self.joined, 0, &[0u32])?;
        if self.measure_cost {
            cost.forcing_upload_ns += upload_started.elapsed().as_nanos();
            cost.forcing_upload_bytes += 2 * fnumer.len() * core::mem::size_of::<WireInteger>() + 4;
            self.cost.set(cost);
        }
        let mut center_rows = self.center_rows.view();
        let mut radius_rows = self
            .radius_rows
            .as_ref()
            .unwrap_or(&self.center_rows)
            .view();
        let mut common_denominator = self.common_denominator.device_ptr();
        let mut center_weight = self.center_weight.device_ptr();
        let mut radius_weight = self.radius_weight.device_ptr();
        let mut mesh_ratio_n = self.mesh_ratio_n.device_ptr();
        let mut mesh_ratio_d = self.mesh_ratio_d.device_ptr();
        let mut center = self.center.device_ptr();
        let mut radius = self.radius.device_ptr();
        let mut f_n = self.forcing_n.device_ptr();
        let mut f_d = self.forcing_d.device_ptr();
        let mut b_n = self.bound_n.device_ptr();
        let mut b_d = self.bound_d.device_ptr();
        let mut rows = self.center_mesh.len() as u32;
        let mut vectors = self.vectors as u32;
        let mut next_center = self.next_center.device_ptr();
        let mut next_radius = self.next_radius.device_ptr();
        let mut status = self.status.device_ptr();
        let mut joined = self.joined.device_ptr();
        let mut params = [
            &mut center_rows as *mut _ as *mut c_void,
            &mut radius_rows as *mut _ as *mut c_void,
            &mut common_denominator as *mut _ as *mut c_void,
            &mut center_weight as *mut _ as *mut c_void,
            &mut radius_weight as *mut _ as *mut c_void,
            &mut mesh_ratio_n as *mut _ as *mut c_void,
            &mut mesh_ratio_d as *mut _ as *mut c_void,
            &mut center as *mut _ as *mut c_void,
            &mut radius as *mut _ as *mut c_void,
            &mut f_n as *mut _ as *mut c_void,
            &mut f_d as *mut _ as *mut c_void,
            &mut b_n as *mut _ as *mut c_void,
            &mut b_d as *mut _ as *mut c_void,
            &mut rows as *mut _ as *mut c_void,
            &mut vectors as *mut _ as *mut c_void,
            &mut next_center as *mut _ as *mut c_void,
            &mut next_radius as *mut _ as *mut c_void,
            &mut status as *mut _ as *mut c_void,
        ];
        let count = rows as usize * vectors as usize;
        let kernel_started = Instant::now();
        self.card
            .launch(APPLY, &self.layout(APPLY, count, false)?, &mut params)?;
        let mut count = count as u32;
        let mut params = [
            &mut status as *mut _ as *mut c_void,
            &mut count as *mut _ as *mut c_void,
            &mut joined as *mut _ as *mut c_void,
        ];
        self.card.launch(
            STATUS,
            &self.layout(STATUS, count as usize, true)?,
            &mut params,
        )?;
        let mut params = [
            &mut next_center as *mut _ as *mut c_void,
            &mut next_radius as *mut _ as *mut c_void,
            &mut joined as *mut _ as *mut c_void,
            &mut count as *mut _ as *mut c_void,
            &mut center as *mut _ as *mut c_void,
            &mut radius as *mut _ as *mut c_void,
        ];
        self.card.launch(
            COMMIT,
            &self.layout(COMMIT, count as usize, false)?,
            &mut params,
        )?;
        if self.measure_cost {
            self.card.synchronize()?;
            cost.kernel_phase_ns += kernel_started.elapsed().as_nanos();
            self.cost.set(cost);
        }
        let status_started = Instant::now();
        let status = acknowledge(self)?;
        if self.measure_cost {
            cost.status_read_ns += status_started.elapsed().as_nanos();
            cost.readback_bytes += 4;
            self.cost.set(cost);
        }
        // The joined numeric status and stream completion are now known. A
        // nonzero numeric status prevented the whole-panel commit.
        if status & !(1 | 4 | 16) != 0 {
            return Err(ColumnError::Device(DeviceError::Status { status }));
        }
        self.available.set(true);
        if status & 1 != 0 {
            return Err(ColumnError::Carrier);
        }
        if status & 4 != 0 {
            return Err(ColumnError::Counter);
        }
        if status & 16 != 0 {
            return Err(ColumnError::Envelope);
        }
        self.ticks = next_tick;
        if self.measure_cost {
            cost.advances += 1;
            self.cost.set(cost);
        }
        Ok(())
    }

    pub fn state(&self) -> Result<ConditionalColumnState<S>, ColumnError> {
        let (center, radius) = self.read_panel()?;
        Ok(ConditionalColumnState {
            stamp: self.stamp.clone(),
            operator: self.operator.clone(),
            center_mesh: self.center_mesh.clone(),
            radius_mesh: self.radius_mesh.clone(),
            envelope: self.envelope.clone(),
            center,
            radius,
            ticks: self.ticks,
        })
    }

    // A native consuming read needs the numeric image, not a duplicate cold
    // operator/stamp/envelope checkpoint at every tick.
    fn read_panel(&self) -> Result<(Vec<Vec<Rat>>, Vec<Vec<Rat>>), ColumnError> {
        let (centers, radii) = self.read_counts()?;
        let decode = |values: Vec<i64>, mesh: &[Rat]| {
            values
                .chunks(mesh.len())
                .map(|row| row.iter().zip(mesh).map(|(&x, q)| integer(x) * q).collect())
                .collect()
        };
        Ok((
            decode(centers, &self.center_mesh),
            decode(radii, &self.radius_mesh),
        ))
    }

    fn read_counts(&self) -> Result<(Vec<i64>, Vec<i64>), ColumnError> {
        if !self.available.get() {
            return Err(ColumnError::Unavailable);
        }
        let read_started = Instant::now();
        let read = || -> Result<_, ColumnError> {
            Ok((
                self.card.fetch(&self.center)?,
                self.card.fetch(&self.radius)?,
            ))
        };
        let (centers, radii) = match read() {
            Ok(values) => values,
            Err(error) => {
                self.available.set(false);
                return Err(error);
            }
        };
        if self.measure_cost {
            let mut cost = self.cost.get();
            cost.panel_read_ns += read_started.elapsed().as_nanos();
            cost.readback_bytes += (centers.len() + radii.len()) * 8;
            cost.panel_reads += 1;
            self.cost.set(cost);
        }
        Ok((centers, radii))
    }

    pub fn restore(
        card: &'c Card,
        stamp: S,
        operator: ExactRatMatrix,
        state: &ConditionalColumnState<S>,
    ) -> Result<Self, ColumnError> {
        if stamp != state.stamp || operator != state.operator {
            return Err(ColumnError::StaleOperator);
        }
        let mut resident = Self::mount(
            card,
            stamp,
            operator,
            state.center_mesh.clone(),
            state.radius_mesh.clone(),
            state.envelope.clone(),
            state.center.clone(),
            state.radius.clone(),
        )?;
        resident.ticks = state.ticks;
        Ok(resident)
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod native_tests;

mod native;
pub use native::{NativeColumnCostReading, NativeConditionalColumns};
pub mod physical;
