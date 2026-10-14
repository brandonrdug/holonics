//! The conditional tangent of the actual fixed midpoint World wave boundary.
//!
//! [agent-inferred] This is the same coefficient-column construction as
//! `ModelKey::charts`, applied to the actual current in `BoundJointWorld`, without a model
//! key or an execution of a hypothetical World. At the actual prepared clock the Robin system is
//!
//! ```text
//! system z - external_target e = target(x)
//! e + Y^-1 (flow_coefficient_P z + flow_constant_P(x)) = a.
//! ```
//!
//! `ReferenceHolon::prepare_commit` supplies its fixed quadratic coefficients. Its target and
//! flow constant are linear in x; its operator is independent of x. Signed unit right-hand sides
//! therefore give EXACTLY `delta_x_next = F Xi + G delta_a` and
//! `delta_b = P Xi + Q delta_a`, where b is the actual `e - Y^-1 f`. The zero return and equal
//! operators on every state unit column guard that identity, as in the existing model owner.
//!
//! The returned charts have no execution, comparison or material-publication authority. They
//! bind the complete prepared numeric coefficients, actual point, current/next storage phase,
//! positive Y, state split, h and both clock origins. Each actual step must admit its own charts.
//! The grade is a conditional fixed-law quadratic, unloaded midpoint tangent. It does not
//! differentiate the source-wave codec, material/control changes, a plural state fibre or a
//! whole historical passage. Xi and its radius are inputs; this owner never begins or resets them.

use super::BoundJointWorld;
use crate::hnn::HnnError;
use crate::holon::HolonState;
use crate::holon::law::{CommitCoefficients, HolonLaw, Scheme};
use crate::ratio::Rat;
use crate::ratio::linear::ExactRatMatrix;
use crate::ratio::linear::vector::form_matrix;
use num_traits::{One, Signed, Zero};

#[derive(Clone, Debug, PartialEq, Eq)]
struct WaveTangentBinding {
    coefficients: CommitCoefficients,
    next_storage: ExactRatMatrix,
    point: HolonState,
    admittance: Vec<Rat>,
    step: Rat,
    source_extent: usize,
    native_tick: usize,
    native_origin: usize,
    world_origin: u64,
    pending_native_ack: bool,
}

/// Signed charts of one actual current World step; numerical operands, not a new key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct WaveTangentCharts {
    binding: WaveTangentBinding,
    f: ExactRatMatrix,
    g: ExactRatMatrix,
    p: ExactRatMatrix,
    q: ExactRatMatrix,
    setup_bits_peak: u64,
}

/// One atomic numerical tangent image, with its componentwise enclosing radius.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct WaveTangentImage {
    pub(crate) next: Vec<Rat>,
    pub(crate) reflected: Vec<Rat>,
    pub(crate) next_radius: Vec<Rat>,
    pub(crate) reflected_radius: Vec<Rat>,
    /// Application coordinate workspace, separate from the charts and the input columns.
    pub(crate) workspace_bits_peak: u64,
}

impl WaveTangentImage {
    pub(crate) fn stored_bits(&self) -> Result<u64, HnnError> {
        sum_bits([
            vector_bits(&self.next)?,
            vector_bits(&self.reflected)?,
            vector_bits(&self.next_radius)?,
            vector_bits(&self.reflected_radius)?,
            unsigned_bits(self.workspace_bits_peak),
            shape_bits(&[self.next.len(), self.reflected.len()])?,
        ])
    }
}

impl BoundJointWorld {
    /// Recover the actual fixed-law wave tangent before this World step executes.
    /// No World state, source fibre, clock or tangent is changed by this read.
    pub(crate) fn wave_tangent_charts(&self) -> Result<WaveTangentCharts, HnnError> {
        let binding = WaveTangentBinding::of(self)?;
        let actual = &binding.coefficients;
        let counts = actual.counts;
        let (sigma, n, pi) = (counts.storage, counts.total(), counts.external);
        let po = sigma
            .checked_add(counts.resistive)
            .ok_or(HnnError::CountOverflow)?;
        let extent = n.checked_add(pi).ok_or(HnnError::CountOverflow)?;
        // The exact same block and unique-preimage rule as interact_wave/ModelKey::charts.
        let mut rows = vec![vec![Rat::zero(); extent]; extent];
        for (i, row) in rows.iter_mut().enumerate().take(n) {
            for (j, entry) in row.iter_mut().enumerate().take(n) {
                *entry = actual.system.get(i, j)?.clone();
            }
            for j in 0..pi {
                row[n + j] = -actual.external_target.get(i, j)?.clone();
            }
        }
        for (i, y) in binding.admittance.iter().enumerate() {
            for (j, entry) in rows[n + i].iter_mut().enumerate().take(n) {
                *entry = actual.flow_coefficient.get(po + i, j)? / y;
            }
            rows[n + i][n + i] = Rat::one();
        }
        let system = ExactRatMatrix::shaped(extent, extent, rows)?;
        let reference = self.law.law();
        let holon = reference.holon();
        let commit = self.state.commit;
        let next = commit.checked_add(1).ok_or(HnnError::CountOverflow)?;
        let zero_input = vec![Rat::zero(); pi];
        let at_point = |x: Vec<Rat>| -> Result<CommitCoefficients, HnnError> {
            Ok(reference.prepare_commit(
                &HolonState::at(x, commit),
                &zero_input,
                holon.storage_at(commit),
                holon.active().relation(),
                holon.storage_at(next),
            )?)
        };
        let base = at_point(vec![Rat::zero(); sigma])?;
        same_operator(actual, &base)?;
        let binding_bits = binding.stored_bits()?;
        let fixed_workspace = sum_bits([
            binding_bits,
            coefficients_bits(&base)?,
            matrix_bits(&system)?,
            vector_bits(&zero_input)?,
        ])?;
        let mut setup_bits_peak = fixed_workspace;
        let response = |at: &CommitCoefficients,
                        incident: &[Rat],
                        carried_columns: u64,
                        peak: &mut u64|
         -> Result<(Vec<Rat>, Vec<Rat>), HnnError> {
            same_operator(actual, at)?;
            require_len(incident, pi, "the actual World tangent incident ports")?;
            let mut target = at.target.clone();
            target.extend(
                (0..pi).map(|i| &incident[i] - &at.flow_constant[po + i] / &binding.admittance[i]),
            );
            let solved = match system.preimage_fibre(&target)? {
                Some((point, kernel)) if kernel.is_empty() => point,
                None => return Err(crate::holon::HolonError::Inconsistent.into()),
                Some((_, kernel)) => {
                    return Err(crate::holon::HolonError::NotUniquelySolvable {
                        nullity: kernel.len(),
                    }
                    .into());
                }
            };
            let flow_image = actual.flow_coefficient.apply(&solved[..n])?;
            let flow: Vec<_> = flow_image
                .iter()
                .zip(&at.flow_constant)
                .map(|(a, b)| a + b)
                .collect();
            let reflected = (0..pi)
                .map(|i| &solved[n + i] - &flow[po + i] / &binding.admittance[i])
                .collect::<Vec<_>>();
            *peak = (*peak).max(sum_bits([
                fixed_workspace,
                carried_columns,
                coefficients_bits(at)?,
                vector_bits(incident)?,
                vector_bits(&target)?,
                vector_bits(&solved)?,
                vector_bits(&flow_image)?,
                vector_bits(&flow)?,
                vector_bits(&reflected)?,
            ])?);
            Ok((solved[..sigma].to_vec(), reflected))
        };
        let (offset, offset_return) = response(&base, &zero_input, 0, &mut setup_bits_peak)?;
        if offset.iter().chain(&offset_return).any(|x| !x.is_zero()) {
            return Err(HnnError::Unadmitted {
                reason: "the actual fixed quadratic World commit has zero affine offset",
            });
        }
        let (mut f, mut p) = (Vec::with_capacity(sigma), Vec::with_capacity(sigma));
        let mut finished_bits = 0;
        for j in 0..sigma {
            let mut unit = vec![Rat::zero(); sigma];
            unit[j] = Rat::one();
            let at = at_point(unit)?;
            let (state, reflected) =
                response(&at, &zero_input, finished_bits, &mut setup_bits_peak)?;
            finished_bits = sum_bits([
                finished_bits,
                vector_bits(&state)?,
                vector_bits(&reflected)?,
            ])?;
            setup_bits_peak = setup_bits_peak.max(sum_bits([
                fixed_workspace,
                finished_bits,
                coefficients_bits(&at)?,
            ])?);
            f.push(state);
            p.push(reflected);
        }
        let (mut g, mut q) = (Vec::with_capacity(pi), Vec::with_capacity(pi));
        for k in 0..pi {
            let mut incident = zero_input.clone();
            incident[k] = Rat::one();
            let (state, reflected) =
                response(&base, &incident, finished_bits, &mut setup_bits_peak)?;
            finished_bits = sum_bits([
                finished_bits,
                vector_bits(&state)?,
                vector_bits(&reflected)?,
            ])?;
            setup_bits_peak = setup_bits_peak.max(sum_bits([
                fixed_workspace,
                finished_bits,
                vector_bits(&incident)?,
            ])?);
            g.push(state);
            q.push(reflected);
        }
        let mut charts = WaveTangentCharts {
            binding,
            f: columns(sigma, &f)?,
            g: columns(sigma, &g)?,
            p: columns(pi, &p)?,
            q: columns(pi, &q)?,
            setup_bits_peak,
        };
        charts.check_shapes()?;
        charts.setup_bits_peak = charts.setup_bits_peak.max(sum_bits([
            fixed_workspace,
            finished_bits,
            matrix_bits(&charts.f)?,
            matrix_bits(&charts.g)?,
            matrix_bits(&charts.p)?,
            matrix_bits(&charts.q)?,
        ])?);
        Ok(charts)
    }
}

impl WaveTangentBinding {
    fn of(world: &BoundJointWorld) -> Result<Self, HnnError> {
        let reference = world.law.law();
        let holon = reference.holon();
        let counts = holon.counts();
        // A numeric read may follow an actual provisional World step inside its native
        // transaction. It never clears the pending acknowledgement or grants availability.
        if !world.executable
            || reference.scheme() != Scheme::Midpoint
            || holon.loaded_parametron().is_some()
            || !reference.step().is_positive()
            || world.law.source_extent() == 0
            || world.law.receiver_extent() == 0
            || counts.external == 0
            || world.admittance.len() != counts.external
            || world.admittance.iter().any(|y| !y.is_positive())
        {
            return Err(HnnError::Unadmitted {
                reason: "the actual valid quadratic unloaded midpoint World on its positive wave frame",
            });
        }
        require_len(
            &world.state.configuration,
            counts.storage,
            "the actual World tangent state",
        )?;
        let next = world
            .state
            .commit
            .checked_add(1)
            .ok_or(HnnError::CountOverflow)?;
        let coefficients = reference.prepare_commit(
            &world.state,
            &vec![Rat::zero(); counts.external],
            holon.storage_at(world.state.commit),
            holon.active().relation(),
            holon.storage_at(next),
        )?;
        let n = counts.total();
        require_matrix(
            &coefficients.system,
            n,
            n,
            "the actual World tangent Dirac system",
        )?;
        require_matrix(
            &coefficients.flow_coefficient,
            n,
            n,
            "the actual World tangent flow map",
        )?;
        require_matrix(
            &coefficients.external_target,
            n,
            counts.external,
            "the actual World tangent effort injection",
        )?;
        require_len(&coefficients.target, n, "the actual World tangent target")?;
        require_len(
            &coefficients.flow_constant,
            n,
            "the actual World tangent flow constant",
        )?;
        Ok(Self {
            coefficients,
            next_storage: form_matrix(holon.storage_at(next)),
            point: world.state.clone(),
            admittance: world.admittance.clone(),
            step: reference.step().clone(),
            source_extent: world.law.source_extent(),
            native_tick: world.native_tick()?,
            native_origin: world.native_origin,
            world_origin: world.world_origin,
            pending_native_ack: world.pending_native_ack,
        })
    }

    fn stored_bits(&self) -> Result<u64, HnnError> {
        sum_bits([
            coefficients_bits(&self.coefficients)?,
            matrix_bits(&self.next_storage)?,
            vector_bits(&self.point.configuration)?,
            vector_bits(&self.admittance)?,
            rat_bits(&self.step)?,
            shape_bits(&[self.source_extent, self.native_tick, self.native_origin])?,
            unsigned_bits(self.point.commit),
            unsigned_bits(self.world_origin),
            1,
        ])
    }
}

impl WaveTangentCharts {
    pub(crate) fn f(&self) -> &ExactRatMatrix {
        &self.f
    }
    pub(crate) fn g(&self) -> &ExactRatMatrix {
        &self.g
    }
    pub(crate) fn p(&self) -> &ExactRatMatrix {
        &self.p
    }
    pub(crate) fn q(&self) -> &ExactRatMatrix {
        &self.q
    }
    pub(crate) fn world_tick(&self) -> u64 {
        self.binding.point.commit
    }
    pub(crate) fn native_tick(&self) -> usize {
        self.binding.native_tick
    }
    pub(crate) fn state_extent(&self) -> usize {
        self.binding.coefficients.counts.storage
    }
    pub(crate) fn port_extent(&self) -> usize {
        self.binding.coefficients.counts.external
    }

    /// Equality of the complete actual prepared numerical domain, never a scalar stamp.
    pub(crate) fn admit_world(&self, world: &BoundJointWorld) -> Result<(), HnnError> {
        if self.binding != WaveTangentBinding::of(world)? {
            return Err(HnnError::Unadmitted {
                reason: "World tangent charts belong to this actual point, coefficients, storage phases and clocks",
            });
        }
        self.check_shapes()
    }

    /// All retained exact coordinates and numerical-domain metadata, including setup peak metadata.
    /// This is a coordinate-bit reading, not allocation bytes or a storage-capacity theorem.
    pub(crate) fn stored_bits(&self) -> Result<u64, HnnError> {
        sum_bits([
            self.binding.stored_bits()?,
            matrix_bits(&self.f)?,
            matrix_bits(&self.g)?,
            matrix_bits(&self.p)?,
            matrix_bits(&self.q)?,
            unsigned_bits(self.setup_bits_peak),
        ])
    }

    /// Materialized coefficient-column setup workspace. Exact elimination's allocator workspace
    /// is not certified by this reading and must also be measured in the consuming run.
    pub(crate) fn setup_bits_peak(&self) -> u64 {
        self.setup_bits_peak
    }

    /// Apply the same signed maps to existing tangent coordinates and absolute maps to their
    /// nonnegative radii: E_next=|F|E_Xi+|G|E_a, E_b=|P|E_Xi+|Q|E_a.
    /// No quantization occurs here; any later codec defect belongs to the actual codec owner.
    pub(crate) fn apply(
        &self,
        xi: &[Rat],
        delta_a: &[Rat],
        radius_xi: &[Rat],
        radius_a: &[Rat],
    ) -> Result<WaveTangentImage, HnnError> {
        self.check_shapes()?;
        let (sigma, pi) = (self.state_extent(), self.port_extent());
        for (values, expected, what) in [
            (xi, sigma, "the World tangent state column"),
            (delta_a, pi, "the World tangent incident column"),
            (radius_xi, sigma, "the World tangent state radius"),
            (radius_a, pi, "the World tangent incident radius"),
        ] {
            require_len(values, expected, what)?;
        }
        if radius_xi.iter().chain(radius_a).any(|x| x.is_negative()) {
            return Err(HnnError::Unadmitted {
                reason: "World tangent radii are componentwise nonnegative",
            });
        }
        let (next, next_radius, first_peak) =
            apply_pair(&self.f, &self.g, xi, delta_a, radius_xi, radius_a)?;
        let (reflected, reflected_radius, second_peak) =
            apply_pair(&self.p, &self.q, xi, delta_a, radius_xi, radius_a)?;
        let first_output = sum_bits([vector_bits(&next)?, vector_bits(&next_radius)?])?;
        let mut image = WaveTangentImage {
            next,
            reflected,
            next_radius,
            reflected_radius,
            workspace_bits_peak: first_peak.max(sum_bits([first_output, second_peak])?),
        };
        image.workspace_bits_peak = image.workspace_bits_peak.max(image.stored_bits()?);
        Ok(image)
    }

    fn check_shapes(&self) -> Result<(), HnnError> {
        let (sigma, pi) = (self.state_extent(), self.port_extent());
        require_matrix(&self.f, sigma, sigma, "the actual World tangent F")?;
        require_matrix(&self.g, sigma, pi, "the actual World tangent G")?;
        require_matrix(&self.p, pi, sigma, "the actual World tangent P")?;
        require_matrix(&self.q, pi, pi, "the actual World tangent Q")
    }
}

fn same_operator(a: &CommitCoefficients, b: &CommitCoefficients) -> Result<(), HnnError> {
    if a.counts != b.counts
        || a.storage != b.storage
        || a.system != b.system
        || a.flow_coefficient != b.flow_coefficient
        || a.effort_coefficient != b.effort_coefficient
        || a.dirac_flow != b.dirac_flow
        || a.dirac_effort != b.dirac_effort
        || a.external_effort_coefficient != b.external_effort_coefficient
        || a.external_target != b.external_target
    {
        return Err(HnnError::Unadmitted {
            reason: "the actual quadratic midpoint World operator is independent of its state",
        });
    }
    Ok(())
}

fn columns(rows: usize, values: &[Vec<Rat>]) -> Result<ExactRatMatrix, HnnError> {
    for column in values {
        require_len(column, rows, "a World tangent response column")?;
    }
    Ok(ExactRatMatrix::shaped(
        rows,
        values.len(),
        (0..rows)
            .map(|i| values.iter().map(|column| column[i].clone()).collect())
            .collect(),
    )?)
}

fn require_matrix(
    matrix: &ExactRatMatrix,
    rows: usize,
    columns: usize,
    what: &'static str,
) -> Result<(), HnnError> {
    if matrix.rows() != rows {
        return Err(HnnError::Shape {
            what,
            expected: rows,
            found: matrix.rows(),
        });
    }
    if matrix.columns() != columns {
        return Err(HnnError::Shape {
            what,
            expected: columns,
            found: matrix.columns(),
        });
    }
    Ok(())
}
fn require_len(values: &[Rat], expected: usize, what: &'static str) -> Result<(), HnnError> {
    if values.len() != expected {
        return Err(HnnError::Shape {
            what,
            expected,
            found: values.len(),
        });
    }
    Ok(())
}

/// Explicit products keep their workspace visible. This counts normalized coordinates and an
/// upper read for the simultaneous raw numerator/denominator products in Rat multiplication/addition;
/// it does not claim to count the allocator's integer multiplication/elimination implementation.
fn apply_pair(
    a: &ExactRatMatrix,
    b: &ExactRatMatrix,
    x: &[Rat],
    y: &[Rat],
    ex: &[Rat],
    ey: &[Rat],
) -> Result<(Vec<Rat>, Vec<Rat>, u64), HnnError> {
    let mut values = Vec::with_capacity(a.rows());
    let mut radii = Vec::with_capacity(a.rows());
    let mut peak = 0;
    let mut completed = 0;
    for row in 0..a.rows() {
        let (mut value, mut radius) = (Rat::zero(), Rat::zero());
        for (matrix, point, error) in [(a, x, ex), (b, y, ey)] {
            for column in 0..matrix.columns() {
                let coefficient = matrix.get(row, column)?;
                let term = coefficient * &point[column];
                let bound = coefficient.abs() * &error[column];
                peak = peak.max(sum_bits([
                    completed,
                    rat_bits(&value)?,
                    rat_bits(&radius)?,
                    rat_bits(&term)?,
                    rat_bits(&bound)?,
                    product_workspace(coefficient, &point[column])?,
                    product_workspace(coefficient, &error[column])?,
                    sum_workspace(&value, &term)?,
                    sum_workspace(&radius, &bound)?,
                ])?);
                value += term;
                radius += bound;
            }
        }
        completed = sum_bits([completed, rat_bits(&value)?, rat_bits(&radius)?])?;
        values.push(value);
        radii.push(radius);
    }
    Ok((values, radii, peak.max(completed)))
}

fn product_workspace(a: &Rat, b: &Rat) -> Result<u64, HnnError> {
    sum_bits([
        a.numer().bits(),
        b.numer().bits(),
        a.denom().bits(),
        b.denom().bits(),
    ])
}
fn sum_workspace(a: &Rat, b: &Rat) -> Result<u64, HnnError> {
    // Both numerator cross-products, their sum (at most one more bit), denominator product.
    let left = sum_bits([a.numer().bits(), b.denom().bits()])?;
    let right = sum_bits([b.numer().bits(), a.denom().bits()])?;
    sum_bits([
        left,
        right,
        left.max(right),
        1,
        a.denom().bits(),
        b.denom().bits(),
    ])
}
fn unsigned_bits(value: u64) -> u64 {
    u64::from(u64::BITS - value.leading_zeros())
}
fn shape_bits(values: &[usize]) -> Result<u64, HnnError> {
    sum_bits(
        values
            .iter()
            .map(|&x| u64::from(usize::BITS - x.leading_zeros())),
    )
}
fn rat_bits(value: &Rat) -> Result<u64, HnnError> {
    sum_bits([value.numer().bits(), value.denom().bits()])
}
fn vector_bits(values: &[Rat]) -> Result<u64, HnnError> {
    let bits = values
        .iter()
        .try_fold(shape_bits(&[values.len()])?, |sum, value| {
            sum_bits([sum, rat_bits(value)?])
        })?;
    Ok(bits)
}
fn matrix_bits(value: &ExactRatMatrix) -> Result<u64, HnnError> {
    sum_bits([
        shape_bits(&[value.rows(), value.columns()])?,
        vector_bits(value.entries())?,
    ])
}
fn coefficients_bits(value: &CommitCoefficients) -> Result<u64, HnnError> {
    let counts = value.counts;
    let mut bits = shape_bits(&[
        counts.storage,
        counts.resistive,
        counts.external,
        counts.active,
    ])?;
    for matrix in [
        &value.storage,
        &value.flow_coefficient,
        &value.effort_coefficient,
        &value.dirac_flow,
        &value.dirac_effort,
        &value.system,
        &value.external_effort_coefficient,
        &value.external_target,
    ] {
        bits = sum_bits([bits, matrix_bits(matrix)?])?;
    }
    for vector in [&value.flow_constant, &value.effort_constant, &value.target] {
        bits = sum_bits([bits, vector_bits(vector)?])?;
    }
    Ok(bits)
}
fn sum_bits(values: impl IntoIterator<Item = u64>) -> Result<u64, HnnError> {
    values.into_iter().try_fold(0u64, |sum, value| {
        sum.checked_add(value).ok_or(HnnError::CountOverflow)
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compression::landmark::context::{BaseMeasure, StopPrior};
    use crate::geometry::{RatVec3, screw::ScrewGenerator};
    use crate::hnn::field::{ContactDeclaration, CribDeclaration, ReceiverDeclaration};
    use crate::hnn::physical::action::model::ModelKey;
    use crate::hnn::{Encoded, Field, FieldDeclaration, RingDeclaration};
    use crate::holarchy::terrain::KnownTruth;
    use crate::holon::element::{Pump, PumpSchedule};
    use crate::holon::law::ReferenceHolon;
    use crate::holon::{Holon, PortHolon};
    use crate::navigator::Clock;
    use crate::ratio::linear::inertia::SymmetricForm;
    use crate::ratio::linear::vector::{add, sub};
    use crate::ratio::{integer, rat};
    use crate::receiver::receipt::{ReceiptLaw, RegionChart};
    use crate::receiver::reception::{JointLaw, ReceiverFace};

    const N: usize = 4;

    fn field() -> Field {
        let ring = |source| RingDeclaration {
            period: 2,
            screw: ScrewGenerator::new(RatVec3::from_i64(0, 0, 1), RatVec3::zero()),
            placements: (0..2)
                .map(|node| FieldDeclaration::quarter_turn(node, 2))
                .collect(),
            lock: if source { vec![0, 1] } else { vec![] },
            reflector: vec![0, 1],
            admittance: integer(2),
            initial: 0,
        };
        Field::declare(
            FieldDeclaration {
                rings: vec![ring(true), ring(false)],
                contacts: vec![ContactDeclaration {
                    from: 0,
                    to: 1,
                    channel: vec![(0, 0), (1, 1)],
                    admittance: integer(2),
                    exponent: integer(0),
                }],
                loops: vec![],
                sources: vec![0],
                offsets: vec![],
                alphabet: 2,
                step: rat(1, 3),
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
        .unwrap()
    }

    fn storage(scale: Rat) -> SymmetricForm {
        SymmetricForm::from_rows(
            (0..2 * N)
                .map(|i| {
                    (0..2 * N)
                        .map(|j| if i == j { scale.clone() } else { Rat::zero() })
                        .collect()
                })
                .collect(),
        )
        .unwrap()
    }

    fn medium() -> Holon {
        let omega = ExactRatMatrix::new(
            (0..2 * N)
                .map(|i| {
                    (0..2 * N)
                        .map(|j| {
                            if i < N && j == N + i {
                                -integer(1)
                            } else if i >= N && j == i - N {
                                integer(1)
                            } else {
                                Rat::zero()
                            }
                        })
                        .collect()
                })
                .collect(),
        )
        .unwrap();
        let input = ExactRatMatrix::new(
            (0..2 * N)
                .map(|i| {
                    (0..N)
                        .map(|j| if i == j { integer(1) } else { Rat::zero() })
                        .collect()
                })
                .collect(),
        )
        .unwrap();
        Holon::new(
            PortHolon::medium(
                &omega,
                &ExactRatMatrix::zero(2 * N, 2 * N).unwrap(),
                storage(integer(1)),
                &input,
                false,
            )
            .unwrap(),
        )
        .unwrap()
    }

    fn world_on(holon: Holon, commit: u64) -> BoundJointWorld {
        let field = field();
        let chart = Encoded::identity(&KnownTruth::uniform(2, 0, 1, 1).unwrap(), &field)
            .unwrap()
            .remove(0)
            .part(0..0)
            .unwrap();
        let law = JointLaw::new(
            ReferenceHolon::new(holon, field.step().clone(), Scheme::Midpoint).unwrap(),
            N,
        )
        .unwrap();
        let state = HolonState::at(
            (0..2 * N)
                .map(|i| rat((i as i64) % 3 - 1, i as i64 + 2))
                .collect(),
            commit,
        );
        let readers = ExactRatMatrix::identity(2 * N).unwrap().to_rows();
        let receipt = ReceiptLaw::new(
            2 * N,
            readers,
            vec![RegionChart::new(integer(1), field.step().clone(), 0).unwrap(); 2 * N],
        )
        .unwrap();
        BoundJointWorld::new(
            law,
            state,
            ReceiverFace::receiver_state(N, N).unwrap(),
            receipt,
            vec![integer(2), integer(3), integer(2), integer(3)],
            chart,
            9,
        )
        .unwrap()
    }

    /// Independently form the directional RIGHT HAND SIDE at a nonzero actual point. No unit
    /// response charts enter this oracle; it solves the linearized actual Robin equations once.
    fn directional_rhs(world: &BoundJointWorld, xi: &[Rat], da: &[Rat]) -> (Vec<Rat>, Vec<Rat>) {
        let reference = world.law.law();
        let holon = reference.holon();
        let c = holon.counts();
        let (n, pi, po) = (c.total(), c.external, c.storage + c.resistive);
        let next = world.state.commit + 1;
        let coefficients = |state: &HolonState| {
            reference
                .prepare_commit(
                    state,
                    &vec![Rat::zero(); pi],
                    holon.storage_at(state.commit),
                    holon.active().relation(),
                    holon.storage_at(next),
                )
                .unwrap()
        };
        let old = coefficients(&world.state);
        let moved = coefficients(&HolonState::at(
            add(&world.state.configuration, xi),
            world.state.commit,
        ));
        let mut rows = vec![vec![Rat::zero(); n + pi]; n + pi];
        for i in 0..n {
            for j in 0..n {
                rows[i][j] = old.system.get(i, j).unwrap().clone();
            }
            for j in 0..pi {
                rows[i][n + j] = -old.external_target.get(i, j).unwrap();
            }
        }
        for i in 0..pi {
            for j in 0..n {
                rows[n + i][j] =
                    old.flow_coefficient.get(po + i, j).unwrap() / &world.admittance[i];
            }
            rows[n + i][n + i] = Rat::one();
        }
        let dc = sub(&moved.flow_constant, &old.flow_constant);
        let mut rhs = sub(&moved.target, &old.target);
        rhs.extend((0..pi).map(|i| &da[i] - &dc[po + i] / &world.admittance[i]));
        let (dz, kernel) = ExactRatMatrix::new(rows)
            .unwrap()
            .preimage_fibre(&rhs)
            .unwrap()
            .unwrap();
        assert!(kernel.is_empty());
        let df = add(&old.flow_coefficient.apply(&dz[..n]).unwrap(), &dc);
        let db = (0..pi)
            .map(|i| &dz[n + i] - &df[po + i] / &world.admittance[i])
            .collect();
        (dz[..c.storage].to_vec(), db)
    }

    #[test]
    fn actual_robin_tangent_matches_nonzero_point_rhs_and_the_executed_step() {
        let mut actual = world_on(medium(), 5);
        let before = format!("{actual:?}");
        let charts = actual.wave_tangent_charts().unwrap();
        charts.admit_world(&actual).unwrap();
        assert_eq!(format!("{actual:?}"), before);
        assert_eq!(charts.world_tick(), 5);
        assert_eq!(charts.native_tick(), 9);
        let xi = (0..2 * N)
            .map(|i| rat(2 * i as i64 - 3, 13))
            .collect::<Vec<_>>();
        let incident = vec![rat(-3, 7), rat(2, 5), rat(-1, 3), rat(5, 11)];
        let da = vec![rat(1, 17), rat(-2, 19), rat(3, 23), rat(-4, 29)];
        let image = charts
            .apply(&xi, &da, &vec![Rat::zero(); 2 * N], &vec![Rat::zero(); N])
            .unwrap();
        let rhs = directional_rhs(&actual, &xi, &da);
        assert_eq!((&image.next, &image.reflected), (&rhs.0, &rhs.1));
        let mut shifted = world_on(medium(), 5);
        shifted.state.configuration = add(&shifted.state.configuration, &xi);
        let first = actual.interact_wave(&incident).unwrap();
        let second = shifted.interact_wave(&add(&incident, &da)).unwrap();
        assert_eq!(
            sub(
                &second.joint.next_state().configuration,
                &first.joint.next_state().configuration
            ),
            image.next
        );
        assert_eq!(sub(&second.reflected, &first.reflected), image.reflected);
        assert!(
            image
                .next_radius
                .iter()
                .chain(&image.reflected_radius)
                .all(Zero::is_zero)
        );
        // Same algebra as the already existing declared-key owner, without a production key.
        let key = ModelKey::declare(actual.law.law().clone(), actual.admittance.clone()).unwrap();
        let prior = key.charts(5).unwrap();
        assert_eq!(
            (charts.f(), charts.g(), charts.p(), charts.q()),
            (&prior.f, &prior.g, &prior.p, &prior.q)
        );
        assert!(charts.stored_bits().unwrap() > 0);
        assert!(charts.setup_bits_peak() > 0);
        assert!(image.workspace_bits_peak >= image.stored_bits().unwrap());
        assert!(
            charts.admit_world(&actual).is_err(),
            "old charts cannot cross an actual World step"
        );
    }

    #[test]
    fn signed_absolute_maps_enclose_existing_radii_without_clipping_or_resetting_them() {
        let world = world_on(medium(), 2);
        let charts = world.wave_tangent_charts().unwrap();
        assert!(
            charts
                .f()
                .entries()
                .iter()
                .chain(charts.p().entries())
                .any(Signed::is_negative)
        );
        let xi = (0..2 * N).map(|i| rat(i as i64 - 2, 7)).collect::<Vec<_>>();
        let da = vec![rat(-1, 3), rat(2, 3), rat(-4, 5), rat(1, 11)];
        let ex = (0..2 * N)
            .map(|i| rat(i as i64 + 1, 31))
            .collect::<Vec<_>>();
        let ea = vec![rat(1, 37), rat(2, 41), rat(3, 43), rat(4, 47)];
        let image = charts.apply(&xi, &da, &ex, &ea).unwrap();
        for pattern in 0..4 {
            let error = ex
                .iter()
                .enumerate()
                .map(|(i, e)| {
                    if (i + pattern) % 2 == 0 {
                        e.clone()
                    } else {
                        -e
                    }
                })
                .collect::<Vec<_>>();
            let port_error = ea
                .iter()
                .enumerate()
                .map(|(i, e)| {
                    if (i + pattern / 2) % 2 == 0 {
                        e.clone()
                    } else {
                        -e
                    }
                })
                .collect::<Vec<_>>();
            let oracle = directional_rhs(&world, &add(&xi, &error), &add(&da, &port_error));
            assert!(
                oracle
                    .0
                    .iter()
                    .zip(&image.next)
                    .zip(&image.next_radius)
                    .all(|((x, c), e)| (x - c).abs() <= *e)
            );
            assert!(
                oracle
                    .1
                    .iter()
                    .zip(&image.reflected)
                    .zip(&image.reflected_radius)
                    .all(|((x, c), e)| (x - c).abs() <= *e)
            );
        }
        assert!(image.next_radius.iter().all(Signed::is_positive));
        let before = format!("{world:?}");
        assert!(matches!(
            charts.apply(&xi[..2 * N - 1], &da, &ex, &ea),
            Err(HnnError::Shape { .. })
        ));
        assert!(matches!(
            charts.apply(&xi, &da, &ex, &ea[..N - 1]),
            Err(HnnError::Shape { .. })
        ));
        let mut negative = ex.clone();
        negative[0] = -Rat::one();
        assert!(matches!(
            charts.apply(&xi, &da, &negative, &ea),
            Err(HnnError::Unadmitted { .. })
        ));
        let mut wrong_map = charts.clone();
        wrong_map.g = ExactRatMatrix::zero(2 * N, N - 1).unwrap();
        assert!(matches!(
            wrong_map.apply(&xi, &da, &ex, &ea),
            Err(HnnError::Shape { .. })
        ));
        assert_eq!(format!("{world:?}"), before);
    }

    #[test]
    fn tangent_binding_checks_actual_point_clock_storage_phase_operator_and_positive_wave_frame() {
        let world = world_on(medium(), 2);
        let charts = world.wave_tangent_charts().unwrap();
        let mut shifted = world_on(medium(), 2);
        shifted.state.configuration[0] += Rat::one();
        assert!(charts.admit_world(&shifted).is_err());
        let changed_clock = world_on(medium(), 3);
        assert!(charts.admit_world(&changed_clock).is_err());
        let mut changed_origin = world_on(medium(), 2);
        changed_origin.native_origin += 1;
        assert!(charts.admit_world(&changed_origin).is_err());
        let mut changed_frame = world_on(medium(), 2);
        changed_frame.admittance[0] = integer(5);
        assert!(charts.admit_world(&changed_frame).is_err());
        changed_frame.admittance[0] = Rat::zero();
        assert!(changed_frame.wave_tangent_charts().is_err());
        let mut pending = world_on(medium(), 2);
        pending.pending_native_ack = true;
        let pending_charts = pending.wave_tangent_charts().unwrap();
        pending_charts.admit_world(&pending).unwrap();
        assert!(
            !pending.is_available(),
            "numeric charts never acknowledge a provisional World"
        );
        assert!(
            charts.admit_world(&pending).is_err(),
            "the actual acknowledgement state is bound"
        );
        pending.invalidate();
        assert!(pending.wave_tangent_charts().is_err());
        assert!(
            world.clone().wave_tangent_charts().is_err(),
            "diagnostic World copies are not actual executions"
        );
        let pumped = medium()
            .with_pump(Pump {
                schedule: PumpSchedule::new(vec![storage(integer(1)), storage(integer(2))])
                    .unwrap(),
                clock: Clock::ring(rat(1, 3), 2).unwrap(),
            })
            .unwrap();
        let phase = world_on(pumped, 2);
        assert_eq!(
            charts.binding.coefficients,
            WaveTangentBinding::of(&phase).unwrap().coefficients,
            "the current operator can agree while the declared next storage phase differs"
        );
        assert!(charts.admit_world(&phase).is_err());
        let phase_charts = phase.wave_tangent_charts().unwrap();
        phase_charts.admit_world(&phase).unwrap();
        assert_ne!(
            charts.binding.next_storage,
            phase_charts.binding.next_storage
        );
    }
}
