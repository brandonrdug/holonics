//! A prospective World differential at one continuing actual numerical point.
//!
//! [agent-inferred] At the explicit fixed-actual-state origin Xi=0 and E_Xi=0. Thereafter the
//! SAME actual Robin charts transport the existing columns, in the native raw parameter order:
//! `Xi_next=F Xi+G da`, `db=P Xi+Q da`, `E_next=|F|E_Xi+|G|E_a`,
//! `E_b=|P|E_Xi+|Q|E_a`. Xi and its error remain exact Rat coordinates; no World mesh is invented.
//!
//! Preparation is a numerical stage. It validates the actual before-point and charts, computes
//! the tangent image and the affine actual-point prediction, and keeps the expected next numerical
//! law/phase/clock. Completion adopts that stage only beside the matching ACTUAL World step and
//! current. Neither operation executes a World, acknowledges its native transaction or publishes
//! material. The native caller owns the coupled origin, active-J admission, parameter legitimacy,
//! source-wave codec/fibre, HNN affine rebase and atomic publication. This owner differentiates
//! only the fixed quadratic unloaded midpoint World law, not any codec or learner decision.

use super::tangent::WaveTangentCharts;
use super::{BoundJointWorld, WaveJointStep};
use crate::hnn::HnnError;
use crate::hnn::word::variation::ContactCoordinate;
use crate::holon::HolonState;
use crate::holon::law::{CommitCoefficients, HolonLaw};
use crate::ratio::Rat;
use crate::ratio::linear::ExactRatMatrix;
use crate::ratio::linear::vector::form_matrix;
use num_traits::{Signed, Zero};

/// The explicit prospective origin; a numerical clock identification, not native authority.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct WorldFutureOrigin {
    pub(crate) world_tick: u64,
    pub(crate) native_tick: usize,
}

/// Actual work and exact coordinate storage, separate from physical power receipts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct WorldFutureReading {
    pub(crate) parameters: usize,
    pub(crate) state_coordinates: usize,
    pub(crate) retained_ratios: usize,
    pub(crate) retained_bits: u64,
    pub(crate) steps: usize,
    pub(crate) column_steps: usize,
    pub(crate) chart_preparations: usize,
    pub(crate) chart_binding_checks: usize,
    pub(crate) point_predictions: usize,
    pub(crate) workspace_bits_peak: u64,
}

/// Whole current numerical binding, including the actual point and both storage phases.
/// The outer pending-ACK flag is not a physical coordinate: fresh tangent charts validate its
/// actual value at every step. A flag transition never resets Xi or grants World availability.
#[derive(Clone, Debug, PartialEq, Eq)]
struct WorldFrame {
    coefficients: CommitCoefficients,
    next_storage: ExactRatMatrix,
    point: HolonState,
    admittance: Vec<Rat>,
    step: Rat,
    source_extent: usize,
    native_tick: usize,
    native_origin: usize,
    world_origin: u64,
}

/// Exact contemporary World columns beside one admitted native raw-parameter domain.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ProspectiveWorldFuture {
    coordinates: Vec<ContactCoordinate>,
    origin: WorldFutureOrigin,
    frame: WorldFrame,
    charts: WaveTangentCharts,
    xi: Vec<Vec<Rat>>,
    radius: Vec<Vec<Rat>>,
    steps: usize,
    column_steps: usize,
    chart_preparations: usize,
    chart_binding_checks: usize,
    point_predictions: usize,
    workspace_bits_peak: u64,
}

/// Numerical stage of one actual crossing. The retained input future is untouched on refusal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct PreparedWorldFutureStep {
    next: ProspectiveWorldFuture,
    expected_frame: WorldFrame,
    incident: Vec<Rat>,
    expected_reflected: Vec<Rat>,
    reflected: Vec<Vec<Rat>>,
    reflected_radius: Vec<Vec<Rat>>,
    workspace_bits_peak: u64,
}

impl ProspectiveWorldFuture {
    /// Begin ONLY an explicitly new fixed-actual-World-state prospective scope. The native caller
    /// must refuse an existing coupled J/E before this constructor; this numeric type cannot know
    /// whether a Resident already owns one. No historical derivative is implied by zero Xi.
    pub(crate) fn begin_fixed_state(
        world: &BoundJointWorld,
        coordinates: &[ContactCoordinate],
    ) -> Result<Self, HnnError> {
        admit_coordinates(coordinates)?;
        let charts = world.wave_tangent_charts()?;
        let frame = WorldFrame::current(world)?;
        let parameters = coordinates.len();
        let extent = charts.state_extent();
        let mut future = Self {
            coordinates: coordinates.to_vec(),
            origin: WorldFutureOrigin {
                world_tick: charts.world_tick(),
                native_tick: charts.native_tick(),
            },
            frame,
            xi: vec![vec![Rat::zero(); extent]; parameters],
            radius: vec![vec![Rat::zero(); extent]; parameters],
            steps: 0,
            column_steps: 0,
            chart_preparations: 1,
            chart_binding_checks: 0,
            point_predictions: 0,
            workspace_bits_peak: charts.setup_bits_peak(),
            charts,
        };
        future.workspace_bits_peak = future.workspace_bits_peak.max(future.stored_bits()?);
        future.check_columns()?;
        Ok(future)
    }

    pub(crate) fn coordinates(&self) -> &[ContactCoordinate] {
        &self.coordinates
    }
    pub(crate) fn origin(&self) -> WorldFutureOrigin {
        self.origin
    }
    pub(crate) fn world_tick(&self) -> u64 {
        self.frame.point.commit
    }
    pub(crate) fn native_tick(&self) -> usize {
        self.frame.native_tick
    }
    pub(crate) fn columns(&self) -> &[Vec<Rat>] {
        &self.xi
    }
    pub(crate) fn radii(&self) -> &[Vec<Rat>] {
        &self.radius
    }
    pub(crate) fn charts(&self) -> &WaveTangentCharts {
        &self.charts
    }

    /// Numerical continuity only. The actual per-step charts separately admit the current
    /// transaction flag; this method grants no World execution or publication authority.
    pub(crate) fn admit_current(
        &self,
        world: &BoundJointWorld,
        coordinates: &[ContactCoordinate],
    ) -> Result<(), HnnError> {
        self.check_columns()?;
        if coordinates != self.coordinates || WorldFrame::current(world)? != self.frame {
            return Err(HnnError::Unadmitted {
                reason: "a World future follows its actual current numerical point and native raw parameter order",
            });
        }
        Ok(())
    }

    /// Fresh chart admission includes the actual pending-ACK value; numerical continuity includes
    /// every actual prepared coefficient, point/phase/frame/clock and the unchanged parameter order.
    pub(crate) fn prepare_step(
        &self,
        world: &BoundJointWorld,
        actual_charts: &WaveTangentCharts,
        coordinates: &[ContactCoordinate],
        incident: &[Rat],
        delta_a: &[Vec<Rat>],
        radius_a: &[Vec<Rat>],
    ) -> Result<PreparedWorldFutureStep, HnnError> {
        self.admit_current(world, coordinates)?;
        actual_charts.admit_world(world)?;
        if actual_charts.world_tick() != self.world_tick()
            || actual_charts.native_tick() != self.native_tick()
            || actual_charts.f() != self.charts.f()
            || actual_charts.g() != self.charts.g()
            || actual_charts.p() != self.charts.p()
            || actual_charts.q() != self.charts.q()
        {
            return Err(HnnError::Unadmitted {
                reason: "fresh actual Robin charts agree with the complete continuing World operator",
            });
        }
        let ports = actual_charts.port_extent();
        require_len(incident, ports, "the actual World future incident wave")?;
        check_panel(delta_a, coordinates.len(), ports, false)?;
        check_panel(radius_a, coordinates.len(), ports, true)?;
        let actual_point_image = actual_charts.apply(
            &world.state.configuration,
            incident,
            &vec![Rat::zero(); actual_charts.state_extent()],
            &vec![Rat::zero(); ports],
        )?;
        let next_commit = self
            .world_tick()
            .checked_add(1)
            .ok_or(HnnError::CountOverflow)?;
        let next_tick = self
            .native_tick()
            .checked_add(1)
            .ok_or(HnnError::CountOverflow)?;
        let expected_frame = WorldFrame::on(
            world,
            HolonState::at(actual_point_image.next.clone(), next_commit),
            next_tick,
        )?;
        let input_bits = sum_bits([
            panel_bits(delta_a)?,
            panel_bits(radius_a)?,
            vector_bits(incident)?,
        ])?;
        let fixed_bits = sum_bits([
            self.stored_bits()?,
            actual_charts.stored_bits()?,
            input_bits,
            expected_frame.stored_bits()?,
            actual_point_image.stored_bits()?,
        ])?;
        let mut next = self.clone();
        let mut reflected = Vec::with_capacity(coordinates.len());
        let mut reflected_radius = Vec::with_capacity(coordinates.len());
        let mut workspace = sum_bits([fixed_bits, actual_point_image.workspace_bits_peak])?;
        for i in 0..coordinates.len() {
            let image =
                actual_charts.apply(&self.xi[i], &delta_a[i], &self.radius[i], &radius_a[i])?;
            workspace = workspace.max(sum_bits([
                fixed_bits,
                next.stored_bits()?,
                panel_bits(&reflected)?,
                panel_bits(&reflected_radius)?,
                image.stored_bits()?,
                image.workspace_bits_peak,
            ])?);
            next.xi[i] = image.next;
            next.radius[i] = image.next_radius;
            reflected.push(image.reflected);
            reflected_radius.push(image.reflected_radius);
        }
        next.steps = next.steps.checked_add(1).ok_or(HnnError::CountOverflow)?;
        next.column_steps = next
            .column_steps
            .checked_add(coordinates.len())
            .ok_or(HnnError::CountOverflow)?;
        next.chart_binding_checks = next
            .chart_binding_checks
            .checked_add(1)
            .ok_or(HnnError::CountOverflow)?;
        next.point_predictions = next
            .point_predictions
            .checked_add(1)
            .ok_or(HnnError::CountOverflow)?;
        next.workspace_bits_peak = next.workspace_bits_peak.max(workspace);
        let mut prepared = PreparedWorldFutureStep {
            next,
            expected_frame,
            incident: incident.to_vec(),
            expected_reflected: actual_point_image.reflected,
            reflected,
            reflected_radius,
            workspace_bits_peak: workspace,
        };
        prepared.workspace_bits_peak = prepared.workspace_bits_peak.max(prepared.stored_bits()?);
        Ok(prepared)
    }

    pub(crate) fn reading(&self) -> Result<WorldFutureReading, HnnError> {
        self.check_columns()?;
        let columns = self
            .coordinates
            .len()
            .checked_mul(self.frame.coefficients.counts.storage)
            .and_then(|n| n.checked_mul(2))
            .ok_or(HnnError::CountOverflow)?;
        // Tangent charts retain the same complete numeric binding in addition to their four
        // signed maps. Both copies are actually resident in this initial exact representation.
        let bound_ratios = self
            .frame
            .retained_ratios()?
            .checked_mul(2)
            .ok_or(HnnError::CountOverflow)?;
        let retained_ratios = [
            columns,
            bound_ratios,
            self.charts.f().entries().len(),
            self.charts.g().entries().len(),
            self.charts.p().entries().len(),
            self.charts.q().entries().len(),
        ]
        .into_iter()
        .try_fold(0usize, |n, x| {
            n.checked_add(x).ok_or(HnnError::CountOverflow)
        })?;
        Ok(WorldFutureReading {
            parameters: self.coordinates.len(),
            state_coordinates: self.charts.state_extent(),
            retained_ratios,
            retained_bits: self.stored_bits()?,
            steps: self.steps,
            column_steps: self.column_steps,
            chart_preparations: self.chart_preparations,
            chart_binding_checks: self.chart_binding_checks,
            point_predictions: self.point_predictions,
            workspace_bits_peak: self.workspace_bits_peak,
        })
    }

    pub(crate) fn stored_bits(&self) -> Result<u64, HnnError> {
        sum_bits([
            coordinates_bits(&self.coordinates)?,
            self.frame.stored_bits()?,
            self.charts.stored_bits()?,
            panel_bits(&self.xi)?,
            panel_bits(&self.radius)?,
            unsigned_bits(self.origin.world_tick),
            shape_bits(&[
                self.origin.native_tick,
                self.steps,
                self.column_steps,
                self.chart_preparations,
                self.chart_binding_checks,
                self.point_predictions,
            ])?,
            unsigned_bits(self.workspace_bits_peak),
        ])
    }

    fn check_columns(&self) -> Result<(), HnnError> {
        admit_coordinates(&self.coordinates)?;
        check_panel(
            &self.xi,
            self.coordinates.len(),
            self.charts.state_extent(),
            false,
        )?;
        check_panel(
            &self.radius,
            self.coordinates.len(),
            self.charts.state_extent(),
            true,
        )
    }
}

impl PreparedWorldFutureStep {
    pub(crate) fn coordinates(&self) -> &[ContactCoordinate] {
        &self.next.coordinates
    }
    pub(crate) fn reflected_columns(&self) -> &[Vec<Rat>] {
        &self.reflected
    }
    pub(crate) fn reflected_radii(&self) -> &[Vec<Rat>] {
        &self.reflected_radius
    }
    pub(crate) fn workspace_bits_peak(&self) -> u64 {
        self.workspace_bits_peak
    }

    /// Complete only beside the matching actual World point and returned step. This is numerical
    /// adoption, NOT Resident or backend acknowledgement. Any refusal leaves the input future intact.
    pub(crate) fn finish_on_actual_world(
        mut self,
        world: &BoundJointWorld,
        step: &WaveJointStep,
    ) -> Result<ProspectiveWorldFuture, HnnError> {
        if WorldFrame::current(world)? != self.expected_frame
            || step.native_tick != self.expected_frame.native_tick
            || step.joint.next_state() != self.expected_frame.point
            || step.incident != self.incident
            || step.reflected != self.expected_reflected
            || !step.closes(&self.expected_frame.admittance, &self.expected_frame.step)
        {
            return Err(HnnError::Unadmitted {
                reason: "the completed World future matches its actual next point, Robin return, law, phases and clocks",
            });
        }
        let charts = world.wave_tangent_charts()?;
        let peak = sum_bits([
            self.stored_bits()?,
            charts.stored_bits()?,
            charts.setup_bits_peak(),
        ])?;
        self.next.workspace_bits_peak = self
            .next
            .workspace_bits_peak
            .max(self.workspace_bits_peak)
            .max(peak);
        self.next.chart_preparations = self
            .next
            .chart_preparations
            .checked_add(1)
            .ok_or(HnnError::CountOverflow)?;
        self.next.frame = self.expected_frame;
        self.next.charts = charts;
        self.next.check_columns()?;
        self.next.workspace_bits_peak = self.next.workspace_bits_peak.max(self.next.stored_bits()?);
        Ok(self.next)
    }

    pub(crate) fn stored_bits(&self) -> Result<u64, HnnError> {
        sum_bits([
            self.next.stored_bits()?,
            self.expected_frame.stored_bits()?,
            vector_bits(&self.incident)?,
            vector_bits(&self.expected_reflected)?,
            panel_bits(&self.reflected)?,
            panel_bits(&self.reflected_radius)?,
            unsigned_bits(self.workspace_bits_peak),
        ])
    }
}

impl WorldFrame {
    fn current(world: &BoundJointWorld) -> Result<Self, HnnError> {
        if !world.executable {
            return Err(HnnError::Unadmitted {
                reason: "a World future binds an actual valid World, never a diagnostic or invalidated copy",
            });
        }
        Self::on(world, world.state.clone(), world.native_tick()?)
    }

    /// Expected numeric coefficients at the SAME actual law's next crossing, without stepping it.
    fn on(
        world: &BoundJointWorld,
        point: HolonState,
        native_tick: usize,
    ) -> Result<Self, HnnError> {
        let reference = world.law.law();
        let holon = reference.holon();
        let counts = holon.counts();
        require_len(
            &point.configuration,
            counts.storage,
            "the World future point",
        )?;
        let next = point.commit.checked_add(1).ok_or(HnnError::CountOverflow)?;
        let coefficients = reference.prepare_commit(
            &point,
            &vec![Rat::zero(); counts.external],
            holon.storage_at(point.commit),
            holon.active().relation(),
            holon.storage_at(next),
        )?;
        Ok(Self {
            coefficients,
            next_storage: form_matrix(holon.storage_at(next)),
            point,
            admittance: world.admittance.clone(),
            step: reference.step().clone(),
            source_extent: world.law.source_extent(),
            native_tick,
            native_origin: world.native_origin,
            world_origin: world.world_origin,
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
        ])
    }

    fn retained_ratios(&self) -> Result<usize, HnnError> {
        let c = &self.coefficients;
        let mut count = 1usize;
        for m in [
            &c.storage,
            &c.flow_coefficient,
            &c.effort_coefficient,
            &c.dirac_flow,
            &c.dirac_effort,
            &c.system,
            &c.external_effort_coefficient,
            &c.external_target,
            &self.next_storage,
        ] {
            count = count
                .checked_add(m.entries().len())
                .ok_or(HnnError::CountOverflow)?;
        }
        for v in [
            &c.flow_constant,
            &c.effort_constant,
            &c.target,
            &self.point.configuration,
            &self.admittance,
        ] {
            count = count.checked_add(v.len()).ok_or(HnnError::CountOverflow)?;
        }
        Ok(count)
    }
}

fn admit_coordinates(coordinates: &[ContactCoordinate]) -> Result<(), HnnError> {
    if coordinates.is_empty()
        || coordinates.iter().any(|c| c.family > 2)
        || coordinates
            .iter()
            .enumerate()
            .any(|(i, c)| coordinates[..i].contains(c))
    {
        return Err(HnnError::Unadmitted {
            reason: "a nonempty distinct native C/K/D raw parameter order",
        });
    }
    Ok(())
}

fn check_panel(
    panel: &[Vec<Rat>],
    columns: usize,
    width: usize,
    radius: bool,
) -> Result<(), HnnError> {
    if panel.len() != columns {
        return Err(HnnError::Shape {
            what: "World future parameter columns",
            expected: columns,
            found: panel.len(),
        });
    }
    for values in panel {
        require_len(values, width, "a full World future coordinate column")?;
        if radius && values.iter().any(Signed::is_negative) {
            return Err(HnnError::Unadmitted {
                reason: "World future radii remain componentwise nonnegative",
            });
        }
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
fn coordinates_bits(coordinates: &[ContactCoordinate]) -> Result<u64, HnnError> {
    let mut bits = shape_bits(&[coordinates.len()])?;
    for c in coordinates {
        bits = sum_bits([bits, shape_bits(&[c.contact, c.family, c.row, c.column])?])?;
    }
    Ok(bits)
}
fn panel_bits(values: &[Vec<Rat>]) -> Result<u64, HnnError> {
    values
        .iter()
        .try_fold(shape_bits(&[values.len()])?, |bits, x| {
            sum_bits([bits, vector_bits(x)?])
        })
}
fn vector_bits(values: &[Rat]) -> Result<u64, HnnError> {
    values
        .iter()
        .try_fold(shape_bits(&[values.len()])?, |bits, x| {
            sum_bits([bits, rat_bits(x)?])
        })
}
fn rat_bits(x: &Rat) -> Result<u64, HnnError> {
    sum_bits([x.numer().bits(), x.denom().bits()])
}
fn unsigned_bits(value: u64) -> u64 {
    u64::from(u64::BITS - value.leading_zeros())
}
fn shape_bits(values: &[usize]) -> Result<u64, HnnError> {
    sum_bits(
        values
            .iter()
            .map(|x| u64::from(usize::BITS - x.leading_zeros())),
    )
}
fn matrix_bits(m: &ExactRatMatrix) -> Result<u64, HnnError> {
    sum_bits([
        shape_bits(&[m.rows(), m.columns()])?,
        vector_bits(m.entries())?,
    ])
}
fn coefficients_bits(c: &CommitCoefficients) -> Result<u64, HnnError> {
    let n = c.counts;
    let mut bits = shape_bits(&[n.storage, n.resistive, n.external, n.active])?;
    for m in [
        &c.storage,
        &c.flow_coefficient,
        &c.effort_coefficient,
        &c.dirac_flow,
        &c.dirac_effort,
        &c.system,
        &c.external_effort_coefficient,
        &c.external_target,
    ] {
        bits = sum_bits([bits, matrix_bits(m)?])?;
    }
    for v in [&c.flow_constant, &c.effort_constant, &c.target] {
        bits = sum_bits([bits, vector_bits(v)?])?;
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
    use crate::hnn::{Encoded, Field, FieldDeclaration, RingDeclaration};
    use crate::holarchy::terrain::KnownTruth;
    use crate::holon::law::{ReferenceHolon, Scheme};
    use crate::holon::{Holon, PortHolon};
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

    fn coordinates() -> Vec<ContactCoordinate> {
        vec![
            ContactCoordinate {
                contact: 0,
                family: 0,
                row: 0,
                column: 0,
            },
            ContactCoordinate {
                contact: 0,
                family: 2,
                row: 1,
                column: 1,
            },
        ]
    }

    fn da() -> Vec<Vec<Rat>> {
        vec![
            vec![rat(1, 7), rat(-2, 9), rat(3, 11), rat(-1, 13)],
            vec![rat(-1, 17), rat(2, 19), rat(-3, 23), rat(4, 29)],
        ]
    }

    fn ea() -> Vec<Vec<Rat>> {
        vec![vec![rat(1, 31); N], vec![rat(2, 37); N]]
    }

    #[test]
    fn exact_world_future_continues_nonzero_columns_and_radius_across_two_actual_robin_steps() {
        let mut world = world_on(medium(), 5);
        let mut oracle = world_on(medium(), 5);
        let mut enclosure_oracle = world_on(medium(), 5);
        let coordinates = coordinates();
        let mut future = ProspectiveWorldFuture::begin_fixed_state(&world, &coordinates).unwrap();
        let origin = future.origin();
        assert_eq!(
            origin,
            WorldFutureOrigin {
                world_tick: 5,
                native_tick: 9
            }
        );
        assert!(
            future
                .columns()
                .iter()
                .flatten()
                .chain(future.radii().iter().flatten())
                .all(Zero::is_zero)
        );
        for t in 0..2 {
            if t == 1 {
                assert!(future.columns().iter().flatten().any(|x| !x.is_zero()));
                assert!(future.radii().iter().flatten().any(Signed::is_positive));
            }
            // Only the actual native owner changes this flag. Neither numeric operation clears it.
            world.pending_native_ack = true;
            let before_world = format!("{world:?}");
            let before_future = future.clone();
            let charts = world.wave_tangent_charts().unwrap();
            let incident = vec![rat(2 + t, 5), rat(-3, 7), rat(1, 11), rat(-4, 13)];
            let a = da();
            let e = ea();
            let expected = (0..coordinates.len())
                .map(|i| {
                    charts
                        .apply(&future.columns()[i], &a[i], &future.radii()[i], &e[i])
                        .unwrap()
                })
                .collect::<Vec<_>>();
            let prepared = future
                .prepare_step(&world, &charts, &coordinates, &incident, &a, &e)
                .unwrap();
            assert_eq!(format!("{world:?}"), before_world);
            assert_eq!(future, before_future);
            for (i, image) in expected.iter().enumerate() {
                assert_eq!(&prepared.reflected_columns()[i], &image.reflected);
                assert_eq!(&prepared.reflected_radii()[i], &image.reflected_radius);
            }
            // These actual independent Worlds start at the SAME original physical point. Their
            // incident differences cause the state differences; no Xi seed or replay enters.
            let oracle_step = oracle.interact_wave(&add(&incident, &a[0])).unwrap();
            let signed_error = e[0]
                .iter()
                .enumerate()
                .map(|(i, e)| {
                    if (i + t as usize) % 2 == 0 {
                        e.clone()
                    } else {
                        -e
                    }
                })
                .collect::<Vec<_>>();
            let enclosed = enclosure_oracle
                .interact_wave(&add(&incident, &add(&a[0], &signed_error)))
                .unwrap();
            let actual = world.interact_wave(&incident).unwrap();
            let exact_reflected = sub(&oracle_step.reflected, &actual.reflected);
            assert_eq!(exact_reflected, prepared.reflected_columns()[0]);
            let uncertain_reflected = sub(&enclosed.reflected, &actual.reflected);
            assert!(
                uncertain_reflected
                    .iter()
                    .zip(&prepared.reflected_columns()[0])
                    .zip(&prepared.reflected_radii()[0])
                    .all(|((x, c), e)| (x - c).abs() <= *e)
            );
            future = prepared.finish_on_actual_world(&world, &actual).unwrap();
            assert_eq!(future.origin(), origin);
            assert_eq!(future.coordinates(), coordinates);
            assert_eq!(
                sub(&oracle.state.configuration, &world.state.configuration),
                future.columns()[0]
            );
            assert!(
                sub(
                    &enclosure_oracle.state.configuration,
                    &world.state.configuration
                )
                .iter()
                .zip(&future.columns()[0])
                .zip(&future.radii()[0])
                .all(|((x, c), e)| (x - c).abs() <= *e)
            );
            for (i, image) in expected.iter().enumerate() {
                assert_eq!(&future.columns()[i], &image.next);
                assert_eq!(&future.radii()[i], &image.next_radius);
            }
            assert!(
                !world.is_available(),
                "numeric completion is never native acknowledgement"
            );
            let read = future.reading().unwrap();
            assert_eq!(read.steps, t as usize + 1);
            assert_eq!(read.column_steps, coordinates.len() * (t as usize + 1));
            assert_eq!(read.chart_preparations, t as usize + 2);
            assert_eq!(read.chart_binding_checks, t as usize + 1);
            assert_eq!(read.point_predictions, t as usize + 1);
            assert_eq!(read.retained_bits, future.stored_bits().unwrap());
            assert!(
                read.retained_ratios > 2 * coordinates.len() * 2 * N,
                "all actual maps/bindings are counted"
            );
            assert!(read.workspace_bits_peak >= read.retained_bits);
        }
    }

    #[test]
    fn world_future_refuses_foreign_before_and_after_domains_without_reset_or_mutation() {
        let mut world = world_on(medium(), 5);
        let coordinates = coordinates();
        let future = ProspectiveWorldFuture::begin_fixed_state(&world, &coordinates).unwrap();
        let charts = world.wave_tangent_charts().unwrap();
        let incident = vec![rat(1, 5); N];
        let a = da();
        let e = ea();
        let before = future.clone();
        let world_before = format!("{world:?}");
        let mut reversed = coordinates.clone();
        reversed.reverse();
        assert!(future.admit_current(&world, &reversed).is_err());
        assert!(
            future
                .prepare_step(&world, &charts, &reversed, &incident, &a, &e)
                .is_err()
        );
        assert!(
            future
                .prepare_step(&world, &charts, &coordinates, &incident[..N - 1], &a, &e)
                .is_err()
        );
        assert!(
            future
                .prepare_step(&world, &charts, &coordinates, &incident, &a[..1], &e)
                .is_err()
        );
        let mut short = a.clone();
        short[1].pop();
        assert!(
            future
                .prepare_step(&world, &charts, &coordinates, &incident, &short, &e)
                .is_err()
        );
        let mut negative = e.clone();
        negative[0][0] = -integer(1);
        assert!(
            future
                .prepare_step(&world, &charts, &coordinates, &incident, &a, &negative)
                .is_err()
        );
        assert!(
            future
                .admit_current(&world_on(medium(), 6), &coordinates)
                .is_err()
        );
        let mut changed_law = world_on(medium(), 5);
        changed_law.admittance[0] = integer(5);
        let foreign_charts = changed_law.wave_tangent_charts().unwrap();
        assert!(
            future
                .prepare_step(&world, &foreign_charts, &coordinates, &incident, &a, &e)
                .is_err()
        );
        assert!(future.admit_current(&changed_law, &coordinates).is_err());
        assert_eq!(future, before);
        assert_eq!(format!("{world:?}"), world_before);
        let stage = future
            .prepare_step(&world, &charts, &coordinates, &incident, &a, &e)
            .unwrap();
        // A stage cannot finish against the unexecuted point, an unrelated clock, or a changed
        // actual return, even if its Xi numerical products were all valid.
        let mut unrelated = world_on(medium(), 5);
        let other_step = unrelated.interact_wave(&vec![rat(2, 5); N]).unwrap();
        assert!(
            stage
                .clone()
                .finish_on_actual_world(&unrelated, &other_step)
                .is_err()
        );
        let actual = world.interact_wave(&incident).unwrap();
        assert!(
            stage
                .clone()
                .finish_on_actual_world(&world_on(medium(), 6), &actual)
                .is_err()
        );
        let mut wrong_return = world_on(medium(), 5);
        let mut wrong_step = wrong_return.interact_wave(&incident).unwrap();
        wrong_step.reflected[0] += integer(1);
        assert!(
            stage
                .clone()
                .finish_on_actual_world(&world, &wrong_step)
                .is_err()
        );
        assert_eq!(
            future, before,
            "failed stages never mutate or narrow the retained Xi/E"
        );
        let next = stage.finish_on_actual_world(&world, &actual).unwrap();
        assert!(next.columns().iter().flatten().any(|x| !x.is_zero()));
        let next_before = next.clone();
        assert!(
            next.prepare_step(&world, &charts, &coordinates, &incident, &a, &e)
                .is_err(),
            "old actual charts are stale"
        );
        assert_eq!(next, next_before);
        let mut duplicate = coordinates.clone();
        duplicate.push(coordinates[0].clone());
        assert!(ProspectiveWorldFuture::begin_fixed_state(&world, &duplicate).is_err());
        assert!(ProspectiveWorldFuture::begin_fixed_state(&world, &[]).is_err());
        assert!(ProspectiveWorldFuture::begin_fixed_state(&world.clone(), &coordinates).is_err());
    }
}
