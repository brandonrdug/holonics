//! A declared receiver's continuing native boundary memory (Refs #73 #62).
//!
//! [agent-inferred, October 14] The first consuming scope is unloaded rings
//! without contacts, pressure, World or a held material differential. A declared
//! lattice is admitted only when every intermediate split of the actual Word
//! vanishes on its lattice generators. Fixed linear stages then preserve their
//! integer span. This is stronger than equality at one presently held point.
//! `decode(advance(fold(x))) = Word::tick(x)` at the original physical clock;
//! the source navigator lift is a distinct clock and does not move in a quiet
//! span. A new source arrival reopens the evolved kernel before its sole intake.
//!
//! Encoding founds the state restriction on the complete actual coordinate
//! domain, including the current opening. There is no driven input while folded:
//! the next actual input changes the admitted future and must reopen. Neither
//! present nullity nor CausalChord's arrival kernel supplies this state kernel.

use super::*;
use crate::hnn::encoding::{Encoding, PassageChart};
use crate::hnn::state_text::{Next, counted, keyed, line, values};
use crate::holon::restriction::LinearRestriction;
use crate::receiver::globe::{BoundaryMemoryPoint, ReflectedBoundaryMemory};

mod admission;

fn refuse<T>(reason: &'static str) -> Result<T, HnnError> {
    Err(HnnError::Unadmitted { reason })
}

fn numerical<T>(value: Result<T, crate::receiver::globe::GlobeError>) -> Result<T, HnnError> {
    value.map_err(|_| HnnError::Unadmitted {
        reason: "the actual native boundary memory satisfies its complete state, input and read squares",
    })
}

pub(super) fn retaining_material(
    field: &Field,
    constitution: &Constitution,
) -> crate::hnn::retention::Collapse {
    let retained = crate::hnn::retention::loci(field).into_iter().collect();
    let total_entries = crate::hnn::retention::loci(field)
        .iter()
        .filter(|locus| !matches!(locus, Locus::Resonator(_)))
        .map(|locus| constitution.locus_entries(field, *locus))
        .sum();
    crate::hnn::retention::Collapse {
        retained,
        released: BTreeSet::new(),
        released_remainders: Vec::new(),
        released_entries: 0,
        total_entries,
        bits: [constitution.exact_bits(); 2],
    }
}

/// A quiet physical continuation's two clocks and separate work readings.
/// Word operation counts remain uninstrumented; `native_ticks` says which
/// branch actually ran the full native tick. Numerical work is not its proxy.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundaryContinuation {
    pub physical_ticks: [u64; 2],
    pub source_lift: Vec<BigInt>,
    pub ports: Vec<usize>,
    pub faces: Vec<Rat>,
    pub native_ticks: u64,
    pub work: ExactWork,
    pub retained_bits: u64,
}

/// One contemporary state with its exact decoder and evolved latent motion.
/// No inputs, previous Words or earlier constitutions are retained here.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct NativeBoundaryMemory {
    law: ReflectedBoundaryMemory,
    point: BoundaryMemoryPoint,
    commit: u64,
    lift: Vec<BigInt>,
    ports: Vec<usize>,
    widths: Vec<usize>,
    decoder: NativeLawBinding,
}

/// Current native decoder operands and the material's locus clocks. These
/// are coefficients of the continuing realization, never a preceding
/// constitution, occurrence list, or Word to replay. The live constitution
/// remains the sole material owner, including its learning statistics.
#[derive(Clone, Debug, PartialEq, Eq)]
struct NativeLawBinding {
    step: Rat,
    lattice: Option<crate::hnn::chart::WordLattice>,
    coefficients: Vec<Rat>,
    shapes: Vec<usize>,
    clocks: Vec<(Locus, u64)>,
}

impl NativeLawBinding {
    fn of(resident: &Resident) -> Result<Self, HnnError> {
        let operands = Operands::at_cut_charted(
            &resident.field,
            &resident.constitution,
            &resident.current,
            &mut resident.charts.clone(),
        )?;
        let mut coefficients = Vec::new();
        let mut shapes = Vec::new();
        let mut matrix = |value: &ExactRatMatrix| {
            shapes.extend([value.rows(), value.columns()]);
            coefficients.extend_from_slice(value.entries());
        };
        let theta = &resident.constitution;
        for ring in 0..resident.field.rings().len() {
            matrix(theta.passive_factor(ring));
            matrix(theta.contrast_port(ring));
            for value in [theta.source_port(ring), theta.receiving_map(ring)] {
                match value {
                    Some(value) => matrix(value),
                    None => matrix(&ExactRatMatrix::zero(0, 0)?),
                }
            }
            matrix(&ExactRatMatrix::shaped(
                1,
                theta.standing(ring).len(),
                vec![theta.standing(ring).to_vec()],
            )?);
            for (u, v) in theta.slices(ring) {
                matrix(&ExactRatMatrix::shaped(
                    2,
                    u.len(),
                    vec![u.clone(), v.clone()],
                )?);
            }
            let actual = &operands.rings()[ring];
            matrix(&actual.solve()?);
            matrix(&ExactRatMatrix::from_diagonal(vec![
                actual.admittance().clone(),
                theta.transport(ring),
            ])?);
        }
        Ok(Self {
            step: operands.step().clone(),
            lattice: operands.lattice().copied(),
            coefficients,
            shapes,
            clocks: crate::hnn::retention::loci(&resident.field)
                .into_iter()
                .map(|locus| (locus, theta.clock(locus)))
                .collect(),
        })
    }

    fn bits(&self) -> u64 {
        // Shapes/clocks use their explicit u64 carrier, lattice three u32s and
        // a tag. Rational entries include sign, numerator and denominator.
        self.coefficients
            .iter()
            .chain(std::iter::once(&self.step))
            .map(|x| x.numer().bits() + x.denom().bits() + 1)
            .sum::<u64>()
            + 64 * (self.shapes.len() as u64 + 2 * self.clocks.len() as u64)
            + if self.lattice.is_some() {
                3 * u64::from(u32::BITS) + 1
            } else {
                1
            }
    }
}

fn flat(change: &EndChange) -> Vec<Rat> {
    change.storage.iter().flatten().cloned().collect()
}

fn shaped(field: &Field, operands: &Operands, coordinates: &[Rat]) -> Result<EndChange, HnnError> {
    let extent: usize = field.rings().iter().map(|ring| ring.width()).sum();
    if coordinates.len() != extent {
        return Err(HnnError::Shape {
            what: "the native boundary coordinate",
            expected: extent,
            found: coordinates.len(),
        });
    }
    let mut change = EndChange::rest(field, operands);
    let mut at = 0;
    for wave in &mut change.storage {
        let width = wave.len();
        wave.clone_from_slice(&coordinates[at..at + width]);
        at += width;
    }
    Ok(change)
}

fn zero_injection(field: &Field) -> Vec<Vec<Rat>> {
    field
        .rings()
        .iter()
        .map(|ring| vec![Rat::zero(); ring.width()])
        .collect()
}

fn port_face(
    operands: &Operands,
    change: &EndChange,
    ports: &[usize],
) -> Result<Vec<Rat>, HnnError> {
    let mut face = Vec::new();
    for &ring in ports {
        // The complete native anchor is a stronger read than its later
        // receiving-map quotient. There are no contacts in this first scope.
        face.extend(crate::hnn::propagation::participation(
            operands.weights(ring),
            &change.storage[ring],
            &[],
        )?);
    }
    Ok(face)
}

/// Recover the executing law, checking every lattice generator through the
/// complete primal Word, not only through its signed/unsplit image.
fn native_law(
    field: &Field,
    operands: &Operands,
    ports: &[usize],
    tick: usize,
) -> Result<(ReflectedBoundaryMemory, ExactWork), HnnError> {
    let n: usize = field.rings().iter().map(|ring| ring.width()).sum();
    let unit = operands
        .lattice()
        .map_or_else(Rat::one, |lattice| lattice.transient().unit());
    let mut columns = Vec::with_capacity(n);
    let mut readings = Vec::with_capacity(n);
    let mut basis = Vec::with_capacity(n);
    let mut work = ExactWork::nothing();
    for column in 0..n {
        let mut coordinate = vec![Rat::zero(); n];
        coordinate[column] = unit.clone();
        let change = shaped(field, operands, &coordinate)?;
        let mut word = Word::continuing(
            field,
            operands.clone(),
            &change,
            &zero_injection(field),
            tick,
        )?;
        word.tick()?;
        let released = word.released()?;
        if released.remainders.entries != 0 {
            return refuse(
                "the native boundary law splits a lattice generator; its signed codec carry is not a fixed linear state law",
            );
        }
        let next = word.change()?;
        if next != crate::hnn::prediction::physical_signed_tick(operands, &change, tick)? {
            return refuse(
                "the whole native Word and its signed state image agree on every admitted generator",
            );
        }
        let image: Vec<_> = flat(&next).into_iter().map(|x| x / &unit).collect();
        if operands.lattice().is_some() && image.iter().any(|x| !x.is_integer()) {
            return refuse("the native boundary transition preserves the whole declared lattice");
        }
        readings.push(
            port_face(operands, &change, ports)?
                .into_iter()
                .map(|x| x / &unit)
                .collect::<Vec<_>>(),
        );
        columns.push(image);
        coordinate[column] = Rat::one();
        basis.push(coordinate);
    }
    let matrix = |columns: &[Vec<Rat>], rows: usize| {
        ExactRatMatrix::shaped(
            rows,
            n,
            (0..rows)
                .map(|i| columns.iter().map(|column| column[i].clone()).collect())
                .collect(),
        )
    };
    let transition = matrix(&columns, n)?;
    let read = matrix(&readings, readings.first().map_or(0, Vec::len))?;
    for value in transition.entries().iter().chain(read.entries()) {
        work.wrote(value);
    }
    let chart = PassageChart::new(
        n,
        vec![transition.clone()],
        Vec::new(),
        read.to_rows(),
        basis.clone(),
    )?;
    let encoding = Encoding::found(&chart)?;
    let encoded = basis
        .iter()
        .map(|vector| encoding.encode(vector))
        .collect::<Result<Vec<_>, _>>()?;
    let restriction = LinearRestriction::new(matrix(&encoded, encoding.dimension())?)?;
    let (law, native) = numerical(ReflectedBoundaryMemory::new(
        transition,
        ExactRatMatrix::zero(n, 0)?,
        read.clone(),
        ExactRatMatrix::zero(read.rows(), 0)?,
        restriction,
    ))?;
    // Birth/Encoding's arithmetic is not instrumented. Keep that cost in the
    // exterior construction measurement, rather than inventing zero work.
    work = work.then(&native);
    Ok((law, work))
}

impl NativeBoundaryMemory {
    pub(super) fn prepare(
        resident: &Resident,
        admitted: &[ReceivingPhases],
    ) -> Result<(Self, ExactWork), HnnError> {
        let operands = Operands::at_cut_charted(
            &resident.field,
            &resident.constitution,
            &resident.current,
            &mut resident.charts.clone(),
        )?;
        admission::admit(resident, &operands)?;
        let carry = resident.carried.as_ref().ok_or(HnnError::Unadmitted {
            reason: "boundary folding consumes an actually carried native point",
        })?;
        let mut ports: Vec<_> = admitted.iter().map(ReceivingPhases::ring).collect();
        ports.sort_unstable();
        ports.dedup();
        if ports.is_empty() {
            return refuse("boundary memory declares a nonempty actual receiving port family");
        }
        let state = flat(&carry.change);
        if let Some(lattice) = operands.lattice() {
            let unit = lattice.transient().unit();
            if state.iter().any(|x| !(x / &unit).is_integer()) {
                return refuse(
                    "the actual boundary point belongs to its certified invariant lattice",
                );
            }
        }
        let (law, mut work) = native_law(&resident.field, &operands, &ports, carry.ticks)?;
        let (point, cost) = numerical(law.fold(&state, carry.ticks as u64))?;
        work = work.then(&cost);
        if numerical(law.reopen(&point))?.0 != state {
            return refuse(
                "the boundary face and kernel are paired parts of the same actual native state",
            );
        }
        Ok((
            Self {
                law,
                point,
                commit: resident.constitution.commit(),
                lift: resident.current.lift().to_vec(),
                ports,
                decoder: NativeLawBinding::of(resident)?,
                widths: resident
                    .field
                    .rings()
                    .iter()
                    .map(|ring| ring.width())
                    .collect(),
            },
            work,
        ))
    }

    fn binding(&self, resident: &Resident) -> Result<(), HnnError> {
        if self.commit != resident.constitution.commit()
            || self.lift != resident.current.lift()
            || self.widths
                != resident
                    .field
                    .rings()
                    .iter()
                    .map(|ring| ring.width())
                    .collect::<Vec<_>>()
            || resident.carried.is_some()
            || self.decoder != NativeLawBinding::of(resident)?
        {
            return refuse(
                "boundary memory keeps its actual material, port layout and source clock until reopening",
            );
        }
        Ok(())
    }

    pub(super) fn bits(&self) -> u64 {
        // Every numerical coefficient and zero coordinate is charged by its owner.
        self.law
            .carrier_bits(&self.point)
            .expect("an issued boundary point belongs to its law")
            + self.decoder.bits()
            + self.lift.iter().map(|x| x.bits() + 1).sum::<u64>()
            + 64 * (1 + self.ports.len() as u64 + self.widths.len() as u64)
    }

    pub(super) fn carry(
        &self,
        resident: &Resident,
    ) -> Result<(ReceptionCarry, ExactWork), HnnError> {
        self.binding(resident)?;
        let (coordinates, work) = numerical(self.law.reopen(&self.point))?;
        let operands = Operands::at_cut_charted(
            &resident.field,
            &resident.constitution,
            &resident.current,
            &mut resident.charts.clone(),
        )?;
        let change = shaped(&resident.field, &operands, &coordinates)?;
        let word = Word::continuing(
            &resident.field,
            operands,
            &change,
            &zero_injection(&resident.field),
            usize::try_from(self.point.current_tick()).map_err(|_| HnnError::Unadmitted {
                reason: "the boundary physical clock fits the native Word",
            })?,
        )?;
        Ok((word.reception_end()?, work))
    }

    pub(super) fn write(&self, resident: &Resident, text: &mut String) -> Result<(), HnnError> {
        self.binding(resident)?;
        line(text, "boundary-memory", ["native-ring-lattice-v1"]);
        line(text, "boundary-commit", [self.commit]);
        line(text, "boundary-lift", &self.lift);
        line(text, "boundary-ports", &self.ports);
        line(text, "boundary-widths", &self.widths);
        line(
            text,
            "boundary-clock",
            [self.point.origin_tick(), self.point.current_tick()],
        );
        line(text, "boundary-coarse", self.point.coarse());
        line(text, "boundary-latent", self.point.latent_at_origin());
        Ok(())
    }

    /// Decode only after the outer passage has privately restored its actual
    /// material, source frame, receiver family and clocks. Rebuild the decoder
    /// through those native operands; saved arbitrary operators are not trusted.
    pub(super) fn read(resident: &Resident, next: Next<'_, '_>) -> Result<Option<Self>, HnnError> {
        let head = next("the boundary-memory representation")?;
        if head == "boundary-memory none" {
            return Ok(None);
        }
        if head != "boundary-memory native-ring-lattice-v1" {
            return Err(HnnError::ContinuingState {
                what: "the boundary-memory representation",
            });
        }
        let commit: Vec<u64> = counted(
            next("the boundary material commit")?,
            "boundary-commit",
            1,
            "the boundary material commit",
        )?;
        let lift: Vec<BigInt> = values(
            &keyed(
                next("the boundary source clock")?,
                "boundary-lift",
                "the boundary source clock",
            )?,
            "the boundary source clock",
        )?;
        let ports: Vec<usize> = values(
            &keyed(
                next("the boundary ports")?,
                "boundary-ports",
                "the boundary ports",
            )?,
            "the boundary ports",
        )?;
        let widths: Vec<usize> = values(
            &keyed(
                next("the boundary widths")?,
                "boundary-widths",
                "the boundary widths",
            )?,
            "the boundary widths",
        )?;
        let clocks: Vec<u64> = counted(
            next("the boundary physical clock")?,
            "boundary-clock",
            2,
            "the boundary physical clock",
        )?;
        let coarse: Vec<Rat> = values(
            &keyed(
                next("the boundary coarse point")?,
                "boundary-coarse",
                "the boundary coarse point",
            )?,
            "the boundary coarse point",
        )?;
        let latent: Vec<Rat> = values(
            &keyed(
                next("the boundary latent point")?,
                "boundary-latent",
                "the boundary latent point",
            )?,
            "the boundary latent point",
        )?;
        let mut actual_ports: Vec<_> = resident
            .admitted
            .iter()
            .map(ReceivingPhases::ring)
            .collect();
        actual_ports.sort_unstable();
        actual_ports.dedup();
        if commit[0] != resident.constitution.commit()
            || lift != resident.current.lift()
            || ports != actual_ports
            || ports.is_empty()
            || widths
                != resident
                    .field
                    .rings()
                    .iter()
                    .map(|ring| ring.width())
                    .collect::<Vec<_>>()
            || resident.carried.is_some()
            || resident.recording.is_some()
        {
            return refuse(
                "the cold boundary memory belongs to its actual material, source clock, port family and sole current",
            );
        }
        let operands = Operands::at_cut_charted(
            &resident.field,
            &resident.constitution,
            &resident.current,
            &mut resident.charts.clone(),
        )?;
        admission::admit(resident, &operands)?;
        let tick = usize::try_from(clocks[1]).map_err(|_| HnnError::Unadmitted {
            reason: "the cold boundary clock fits the native Word",
        })?;
        let (law, _) = native_law(&resident.field, &operands, &ports, tick)?;
        let (point, _) = numerical(law.restore(coarse, latent, clocks[0], clocks[1]))?;
        let memory = Self {
            law,
            point,
            commit: commit[0],
            lift,
            ports,
            widths,
            decoder: NativeLawBinding::of(resident)?,
        };
        let (carry, _) = memory.carry(resident)?;
        if let Some(lattice) = operands.lattice() {
            let unit = lattice.transient().unit();
            if flat(&carry.change)
                .iter()
                .any(|x| !(x / &unit).is_integer())
            {
                return refuse("the restored native boundary state lies on its certified lattice");
            }
        }
        Ok(Some(memory))
    }
}

impl Reference {
    pub(super) fn ingest_boundary_current(
        &self,
        resident: &mut Resident,
        moment: Option<&MomentId>,
        cells: &Encoded,
    ) -> Result<(MomentId, IngestReturn), HnnError> {
        let memory = resident.folded.as_ref().ok_or(HnnError::Unadmitted {
            reason: "an actual folded current",
        })?;
        memory.binding(resident)?;
        // Both candidates are detached. A refused source/capacity/clock check
        // publishes neither the reopened current nor any new source handle.
        let (carry, reopening_work) = memory.carry(resident)?;
        let stage = resident.prepare_source_ingress_on(moment, cells, None)?;
        resident.admit_source_ingress_publication(&stage)?;
        let id = stage.id();
        let mut result = stage.ingested().clone();
        result.receipt.work = reopening_work.then(&result.receipt.work);
        resident.commit_source_ingress_on(stage, false);
        resident.carried = Some(carry);
        resident.folded = None;
        Ok((id, result))
    }

    /// Opt in to the certified native boundary representation at aeon close.
    /// Unsupported native laws refuse the whole close before publication.
    pub fn with_boundary_memory(mut self) -> Self {
        self.boundary_memory = true;
        self
    }

    /// Advance the actual physical current through a quiet span. This performs
    /// no source intake, comparison, deposition, or source-navigator advance.
    pub fn advance_boundary_current(
        &self,
        resident: &mut Resident,
        ticks: u64,
    ) -> Result<BoundaryContinuation, HnnError> {
        let clock = resident
            .folded
            .as_ref()
            .map(|memory| memory.point.current_tick())
            .or_else(|| resident.carried.as_ref().map(|carry| carry.ticks as u64))
            .ok_or(HnnError::Unadmitted {
                reason: "quiet continuation starts on one actual physical current",
            })?;
        let end = clock
            .checked_add(ticks)
            .and_then(|end| usize::try_from(end).ok())
            .ok_or(HnnError::Unadmitted {
                reason: "the advanced boundary clock fits the native Word",
            })?;
        let _ = end;
        let (before, ports, faces, native_ticks, work, carry, folded) =
            if let Some(memory) = &resident.folded {
                memory.binding(resident)?;
                let (point, mut work) = numerical(memory.law.advance_quiet(&memory.point, ticks))?;
                let (read, cost) = numerical(memory.law.observe(&point, &[]))?;
                work = work.then(&cost);
                (
                    memory.point.current_tick(),
                    memory.ports.clone(),
                    read.face,
                    0,
                    work,
                    None,
                    Some(NativeBoundaryMemory {
                        point,
                        ..memory.clone()
                    }),
                )
            } else {
                resident.admit_exact_current()?;
                let operands = Operands::at_cut_charted(
                    &resident.field,
                    &resident.constitution,
                    &resident.current,
                    &mut resident.charts.clone(),
                )?;
                admission::admit(resident, &operands)?;
                let carry = resident.carried.as_ref().ok_or(HnnError::Unadmitted {
                    reason: "quiet continuation starts on actual carried motion",
                })?;
                let mut ports: Vec<_> = resident
                    .admitted
                    .iter()
                    .map(ReceivingPhases::ring)
                    .collect();
                ports.sort_unstable();
                ports.dedup();
                let mut word = Word::continuing(
                    &resident.field,
                    operands.clone(),
                    &carry.change,
                    &zero_injection(&resident.field),
                    carry.ticks,
                )?;
                for _ in 0..ticks {
                    word.tick()?;
                }
                let faces = port_face(&operands, &word.change()?, &ports)?;
                (
                    carry.ticks as u64,
                    ports,
                    faces,
                    ticks,
                    ExactWork::nothing(),
                    Some(word.reception_end()?),
                    None,
                )
            };
        let after = before.checked_add(ticks).ok_or(HnnError::Unadmitted {
            reason: "the boundary physical clock fits its exact carrier",
        })?;
        resident.carried = carry;
        resident.folded = folded;
        Ok(BoundaryContinuation {
            physical_ticks: [before, after],
            source_lift: resident.current.lift().to_vec(),
            ports,
            faces,
            native_ticks,
            work,
            retained_bits: resident.state_bits(),
        })
    }

    /// Reopen contemporary latent motion once, before a newly heard future.
    pub fn reopen_boundary_current(&self, resident: &mut Resident) -> Result<ExactWork, HnnError> {
        let Some(memory) = &resident.folded else {
            return Ok(ExactWork::nothing());
        };
        let (carry, work) = memory.carry(resident)?;
        resident.carried = Some(carry);
        resident.folded = None;
        Ok(work)
    }
}

impl Resident {
    /// Whether the actual physical current is represented by its boundary and
    /// evolving kernel. `carried()` is absent in this representation, not rest.
    pub fn has_boundary_memory(&self) -> bool {
        self.folded.is_some()
    }
}

#[cfg(test)]
mod tests;
