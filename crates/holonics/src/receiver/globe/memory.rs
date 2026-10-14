//! An exact continuing restriction of an executing linear boundary law.
//!
//! [agent-inferred, October 14] The first admitted scope is a fixed discrete law
//! `x_next = T x + B u`, `y = C x + D u`, with a certified section of `E`.
//! This owner checks `ET=UE`, `T sigma=sigma U`, `B=sigma EB`, and
//! `C=(C sigma)E`. These are sufficient for an autonomous invariant kernel,
//! not necessary conditions for every possible dynamic fold. The retained
//! kernel coordinate evolves under its actual restricted `T_r`; reopening
//! uses `T_r^elapsed r_origin`, never the unevolved original residual.
//!
//! This is the discrete specialization of
//! `Physics/ReflectedBoundaryMemory.reflectedResidual_step` and the section
//! identity of `LinearRestriction`. The supplied `E` is a STATE restriction;
//! `CausalChord::kernel` is an arrival kernel and is not used here.
//! An interior reflected residual `z-Kx` may be observable and then belongs in
//! the retained coarse state. It is not identified with the unheard `ker E`.
//! The consumer supplies the actual native law, ports, clock and any admitted
//! augmentation for signed codec carry. This numerical object issues no
//! Resident, material, source, comparison or publication authority. A change
//! outside its admitted law must reopen before the next read or deposition.
//!
//! Work uses the existing exact-matrix counters. Restriction construction and
//! any Encoding/birth that supplied it belong to their input owners. Carrier
//! bits include this complete numerical law and its present point, not native
//! heap/RSS or a claim that the fold is cheaper. No input or tick archive is held.

use std::sync::Arc;

use num_traits::Signed;

use super::{CausalChord, GlobeError};
use crate::holon::restriction::LinearRestriction;
use crate::ratio::Rat;
use crate::ratio::linear::{ExactLinearError, ExactRatMatrix};
use crate::ratio::work::ExactWork;

#[derive(Clone, Debug, PartialEq, Eq)]
struct Law {
    transition: ExactRatMatrix,
    input: ExactRatMatrix,
    read: ExactRatMatrix,
    direct: ExactRatMatrix,
    restriction: LinearRestriction,
    kernel: ExactRatMatrix,
    kernel_coordinates: ExactRatMatrix,
    latent_transition: ExactRatMatrix,
    coarse_transition: ExactRatMatrix,
    coarse_input: ExactRatMatrix,
    coarse_read: ExactRatMatrix,
}

/// A fixed admitted boundary law with its initialized dynamical memory.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReflectedBoundaryMemory {
    law: Arc<Law>,
}

/// The two parts of ONE present state. The origin coordinate is a clocked
/// representation of its current latent value, not a historical input list.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundaryMemoryPoint {
    law: Arc<Law>,
    coarse: Vec<Rat>,
    latent_at_origin: Vec<Rat>,
    origin_tick: u64,
    current_tick: u64,
}

impl BoundaryMemoryPoint {
    pub fn coarse(&self) -> &[Rat] {
        &self.coarse
    }
    pub fn latent_at_origin(&self) -> &[Rat] {
        &self.latent_at_origin
    }
    pub fn origin_tick(&self) -> u64 {
        self.origin_tick
    }
    pub fn current_tick(&self) -> u64 {
        self.current_tick
    }
}

/// The actual port face as its coarse and direct-input contributions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundaryMemoryReading {
    pub coarse: Vec<Rat>,
    pub direct: Vec<Rat>,
    pub face: Vec<Rat>,
}

/// An arbitrary same-state covector pairing, including the latent contribution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundaryMemoryPairing {
    pub coarse: Rat,
    pub latent: Rat,
    pub total: Rat,
}

fn refused(what: &'static str) -> GlobeError {
    GlobeError::Certificate { what }
}

fn shape(what: &'static str, expected: usize, found: usize) -> GlobeError {
    GlobeError::Shape {
        what,
        expected,
        found,
    }
}

fn append(work: &mut ExactWork, next: ExactWork) {
    *work = work.then(&next);
}

fn product(
    a: &ExactRatMatrix,
    b: &ExactRatMatrix,
    work: &mut ExactWork,
) -> Result<ExactRatMatrix, GlobeError> {
    let (image, cost) = a.multiply_with_work(b)?;
    append(work, cost);
    Ok(image)
}

// Consume the existing counted RREF owner to solve A X = I, then check BOTH
// inverse identities. The ordinary inverse's unmetered elimination is unchanged.
fn inverse(a: &ExactRatMatrix, work: &mut ExactWork) -> Result<ExactRatMatrix, GlobeError> {
    if !a.is_square() {
        return Err(ExactLinearError::NonsquareMatrix.into());
    }
    let n = a.rows();
    let width = n.checked_mul(2).ok_or(ExactLinearError::ExtentOverflow)?;
    let mut rows = Vec::with_capacity(n);
    for i in 0..n {
        let mut row = Vec::with_capacity(width);
        for j in 0..n {
            row.push(a.get(i, j)?.clone());
        }
        for j in 0..n {
            row.push(Rat::from_integer(u8::from(i == j).into()));
        }
        for entry in &row {
            work.wrote(entry);
        }
        rows.push(row);
    }
    let augmented = ExactRatMatrix::shaped(n, width, rows)?;
    let (reduced, pivots, cost) = augmented.reduced_row_echelon()?;
    append(work, cost);
    if pivots.len() != n || pivots.iter().copied().ne(0..n) {
        return Err(ExactLinearError::SingularMatrix.into());
    }
    let mut rows = Vec::with_capacity(n);
    for i in 0..n {
        let mut row = Vec::with_capacity(n);
        for j in 0..n {
            row.push(reduced.get(i, n + j)?.clone());
        }
        for entry in &row {
            work.wrote(entry);
        }
        rows.push(row);
    }
    let inverse = ExactRatMatrix::shaped(n, n, rows)?;
    let identity = ExactRatMatrix::identity(n)?;
    if product(a, &inverse, work)? != identity || product(&inverse, a, work)? != identity {
        return Err(ExactLinearError::InverseCertificateFailure.into());
    }
    Ok(inverse)
}

fn apply(a: &ExactRatMatrix, x: &[Rat], work: &mut ExactWork) -> Result<Vec<Rat>, GlobeError> {
    if a.columns() != x.len() {
        return Err(shape(
            "a boundary-memory matrix operand",
            a.columns(),
            x.len(),
        ));
    }
    let column = ExactRatMatrix::shaped(x.len(), 1, x.iter().map(|x| vec![x.clone()]).collect())?;
    for entry in column.entries() {
        work.wrote(entry);
    }
    Ok(product(a, &column, work)?.entries().to_vec())
}

fn add(a: &[Rat], b: &[Rat], work: &mut ExactWork) -> Result<Vec<Rat>, GlobeError> {
    if a.len() != b.len() {
        return Err(shape("boundary-memory addition", a.len(), b.len()));
    }
    Ok(a.iter()
        .zip(b)
        .map(|(a, b)| {
            let value = a + b;
            work.added(1);
            work.wrote(&value);
            value
        })
        .collect())
}

fn subtract(a: &[Rat], b: &[Rat], work: &mut ExactWork) -> Result<Vec<Rat>, GlobeError> {
    if a.len() != b.len() {
        return Err(shape("boundary-memory residual", a.len(), b.len()));
    }
    Ok(a.iter()
        .zip(b)
        .map(|(a, b)| {
            let value = a - b;
            work.added(1);
            work.wrote(&value);
            value
        })
        .collect())
}

fn power_apply(
    a: &ExactRatMatrix,
    mut count: u64,
    x: &[Rat],
    work: &mut ExactWork,
) -> Result<Vec<Rat>, GlobeError> {
    if !a.is_square() || a.columns() != x.len() {
        return Err(shape(
            "a clocked boundary-memory power",
            a.columns(),
            x.len(),
        ));
    }
    let mut image = x.to_vec();
    let mut power = a.clone();
    for entry in image.iter().chain(power.entries()) {
        work.wrote(entry);
    }
    while count != 0 {
        if count & 1 != 0 {
            image = apply(&power, &image, work)?;
        }
        count >>= 1;
        if count != 0 {
            power = product(&power, &power, work)?;
        }
    }
    Ok(image)
}

impl ReflectedBoundaryMemory {
    /// Consume an already discrete executing law. This never applies a second
    /// Cayley transform. Failed squares return no memory object or point.
    pub fn new(
        transition: ExactRatMatrix,
        input: ExactRatMatrix,
        read: ExactRatMatrix,
        direct: ExactRatMatrix,
        restriction: LinearRestriction,
    ) -> Result<(Self, ExactWork), GlobeError> {
        let n = transition.rows();
        if !transition.is_square() {
            return Err(shape(
                "a square boundary-memory transition",
                n,
                transition.columns(),
            ));
        }
        if restriction.source_extent() != n {
            return Err(shape(
                "the boundary-memory state restriction",
                n,
                restriction.source_extent(),
            ));
        }
        if input.rows() != n {
            return Err(shape("the boundary-memory input rows", n, input.rows()));
        }
        if read.columns() != n {
            return Err(shape("the boundary-memory read columns", n, read.columns()));
        }
        if direct.rows() != read.rows() || direct.columns() != input.columns() {
            return Err(refused(
                "boundary-memory direct feedthrough has the declared input/read shape",
            ));
        }
        let mut work = ExactWork::nothing();
        let e = restriction.map();
        let sigma = restriction.section();
        let et = product(e, &transition, &mut work)?;
        let coarse_transition = product(&et, sigma, &mut work)?;
        if et != product(&coarse_transition, e, &mut work)? {
            return Err(refused("the actual boundary-memory state quotient ET = UE"));
        }
        if product(&transition, sigma, &mut work)? != product(sigma, &coarse_transition, &mut work)?
        {
            return Err(refused(
                "the boundary-memory section is invariant: T sigma = sigma U",
            ));
        }
        let coarse_input = product(e, &input, &mut work)?;
        if input != product(sigma, &coarse_input, &mut work)? {
            return Err(refused(
                "the declared input does not drive the latent boundary memory",
            ));
        }
        let coarse_read = product(&read, sigma, &mut work)?;
        if read != product(&coarse_read, e, &mut work)? {
            return Err(refused(
                "the declared boundary read factors through its state quotient",
            ));
        }
        let (basis, cost) = e.kernel_basis_with_work()?;
        append(&mut work, cost);
        let d = basis.len();
        let kernel = ExactRatMatrix::shaped(
            n,
            d,
            (0..n)
                .map(|i| basis.iter().map(|v| v[i].clone()).collect())
                .collect(),
        )?;
        for entry in kernel.entries() {
            work.wrote(entry);
        }
        let kernel_coordinates = if d == 0 {
            ExactRatMatrix::zero(0, n)?
        } else {
            let transposed = kernel.transpose()?;
            for entry in transposed.entries() {
                work.wrote(entry);
            }
            let gram = product(&transposed, &kernel, &mut work)?;
            let inverse = inverse(&gram, &mut work)?;
            product(&inverse, &transposed, &mut work)?
        };
        let tk = product(&transition, &kernel, &mut work)?;
        let latent_transition = product(&kernel_coordinates, &tk, &mut work)?;
        if tk != product(&kernel, &latent_transition, &mut work)? {
            return Err(refused(
                "the retained latent memory evolves under its actual invariant law",
            ));
        }
        let law = Law {
            transition,
            input,
            read,
            direct,
            restriction,
            kernel,
            kernel_coordinates,
            latent_transition,
            coarse_transition,
            coarse_input,
            coarse_read,
        };
        let memory = Self { law: Arc::new(law) };
        work.resident(memory.entries()?);
        Ok((memory, work))
    }

    pub fn transition(&self) -> &ExactRatMatrix {
        &self.law.transition
    }
    pub fn input(&self) -> &ExactRatMatrix {
        &self.law.input
    }
    pub fn read(&self) -> &ExactRatMatrix {
        &self.law.read
    }
    pub fn direct(&self) -> &ExactRatMatrix {
        &self.law.direct
    }
    pub fn restriction(&self) -> &LinearRestriction {
        &self.law.restriction
    }
    pub fn latent_transition(&self) -> &ExactRatMatrix {
        &self.law.latent_transition
    }

    fn admit(&self, point: &BoundaryMemoryPoint) -> Result<(), GlobeError> {
        if self.law.as_ref() != point.law.as_ref() {
            return Err(refused(
                "a boundary-memory point belongs to the same complete numerical law",
            ));
        }
        if point.current_tick < point.origin_tick {
            return Err(refused(
                "a boundary-memory point has a forward absolute clock",
            ));
        }
        Ok(())
    }

    /// Form the section and kernel parts from ONE checked fine state.
    pub fn fold(
        &self,
        state: &[Rat],
        tick: u64,
    ) -> Result<(BoundaryMemoryPoint, ExactWork), GlobeError> {
        self.restriction().check_source(state)?;
        let mut work = ExactWork::nothing();
        let coarse = apply(self.restriction().map(), state, &mut work)?;
        let lifted = apply(self.restriction().section(), &coarse, &mut work)?;
        let residual = subtract(state, &lifted, &mut work)?;
        let latent_at_origin = apply(&self.law.kernel_coordinates, &residual, &mut work)?;
        if apply(&self.law.kernel, &latent_at_origin, &mut work)? != residual {
            return Err(refused(
                "the same-state restriction residual lies in its retained kernel",
            ));
        }
        let point = BoundaryMemoryPoint {
            law: self.law.clone(),
            coarse,
            latent_at_origin,
            origin_tick: tick,
            current_tick: tick,
        };
        work.resident(self.point_entries(&point)?);
        Ok((point, work))
    }

    /// Cold numerical reconstruction. The consumer still owes its actual
    /// source/material/clock and checksummed-envelope provenance.
    pub fn restore(
        &self,
        coarse: Vec<Rat>,
        latent_at_origin: Vec<Rat>,
        origin_tick: u64,
        current_tick: u64,
    ) -> Result<(BoundaryMemoryPoint, ExactWork), GlobeError> {
        if coarse.len() != self.restriction().target_extent() {
            return Err(shape(
                "the restored boundary-memory coarse point",
                self.restriction().target_extent(),
                coarse.len(),
            ));
        }
        if latent_at_origin.len() != self.law.kernel.columns() {
            return Err(shape(
                "the restored boundary-memory latent point",
                self.law.kernel.columns(),
                latent_at_origin.len(),
            ));
        }
        if current_tick < origin_tick {
            return Err(refused(
                "a boundary-memory point has a forward absolute clock",
            ));
        }
        let mut work = ExactWork::nothing();
        let fine = apply(self.restriction().section(), &coarse, &mut work)?;
        if apply(self.restriction().map(), &fine, &mut work)? != coarse {
            return Err(refused(
                "the restored coarse point lies in the actual restriction image",
            ));
        }
        let point = BoundaryMemoryPoint {
            law: self.law.clone(),
            coarse,
            latent_at_origin,
            origin_tick,
            current_tick,
        };
        work.resident(self.point_entries(&point)?);
        Ok((point, work))
    }

    /// ONE native-counted step, returning its current port face and a staged
    /// successor. Neither the incoming point nor the consumer is written.
    pub fn advance(
        &self,
        point: &BoundaryMemoryPoint,
        input: &[Rat],
    ) -> Result<(BoundaryMemoryPoint, BoundaryMemoryReading, ExactWork), GlobeError> {
        self.admit(point)?;
        if input.len() != self.input().columns() {
            return Err(shape(
                "a boundary-memory driving port",
                self.input().columns(),
                input.len(),
            ));
        }
        let tick = point
            .current_tick
            .checked_add(1)
            .ok_or_else(|| refused("the boundary-memory absolute clock fits its carrier"))?;
        let (reading, mut work) = self.observe(point, input)?;
        let moved = apply(&self.law.coarse_transition, &point.coarse, &mut work)?;
        let forcing = apply(&self.law.coarse_input, input, &mut work)?;
        let coarse = add(&moved, &forcing, &mut work)?;
        let next = BoundaryMemoryPoint {
            coarse,
            current_tick: tick,
            ..point.clone()
        };
        work.resident(self.point_entries(&next)?);
        Ok((next, reading, work))
    }

    /// Read the current admitted port without a phantom tick or latent
    /// reopening. The latent contribution vanishes by the checked read square,
    /// not by assuming the current latent value is zero.
    pub fn observe(
        &self,
        point: &BoundaryMemoryPoint,
        input: &[Rat],
    ) -> Result<(BoundaryMemoryReading, ExactWork), GlobeError> {
        self.admit(point)?;
        if input.len() != self.input().columns() {
            return Err(shape(
                "a boundary-memory driving port",
                self.input().columns(),
                input.len(),
            ));
        }
        let mut work = ExactWork::nothing();
        let coarse = apply(&self.law.coarse_read, &point.coarse, &mut work)?;
        let direct = apply(self.direct(), input, &mut work)?;
        let face = add(&coarse, &direct, &mut work)?;
        work.resident(self.point_entries(point)?);
        Ok((
            BoundaryMemoryReading {
                coarse,
                direct,
                face,
            },
            work,
        ))
    }

    /// A declared quiet clock span, with no implied intermediate observation.
    pub fn advance_quiet(
        &self,
        point: &BoundaryMemoryPoint,
        ticks: u64,
    ) -> Result<(BoundaryMemoryPoint, ExactWork), GlobeError> {
        self.admit(point)?;
        let tick = point
            .current_tick
            .checked_add(ticks)
            .ok_or_else(|| refused("the boundary-memory absolute clock fits its carrier"))?;
        let mut work = ExactWork::nothing();
        let coarse = power_apply(&self.law.coarse_transition, ticks, &point.coarse, &mut work)?;
        let next = BoundaryMemoryPoint {
            coarse,
            current_tick: tick,
            ..point.clone()
        };
        work.resident(self.point_entries(&next)?);
        Ok((next, work))
    }

    fn parts(
        &self,
        point: &BoundaryMemoryPoint,
        work: &mut ExactWork,
    ) -> Result<(Vec<Rat>, Vec<Rat>), GlobeError> {
        self.admit(point)?;
        let coarse = apply(self.restriction().section(), &point.coarse, work)?;
        let latent = power_apply(
            &self.law.latent_transition,
            point.current_tick - point.origin_tick,
            &point.latent_at_origin,
            work,
        )?;
        Ok((coarse, apply(&self.law.kernel, &latent, work)?))
    }

    /// Reopen the PRESENT initialized state, including its evolved latent part.
    pub fn reopen(&self, point: &BoundaryMemoryPoint) -> Result<(Vec<Rat>, ExactWork), GlobeError> {
        let mut work = ExactWork::nothing();
        let (coarse, latent) = self.parts(point, &mut work)?;
        let full = add(&coarse, &latent, &mut work)?;
        work.resident(self.point_entries(point)?);
        Ok((full, work))
    }

    pub fn paired(
        &self,
        point: &BoundaryMemoryPoint,
        covector: &[Rat],
    ) -> Result<(BoundaryMemoryPairing, ExactWork), GlobeError> {
        if covector.len() != self.transition().rows() {
            return Err(shape(
                "a boundary-memory covector",
                self.transition().rows(),
                covector.len(),
            ));
        }
        let mut work = ExactWork::nothing();
        let (coarse, latent) = self.parts(point, &mut work)?;
        let row = ExactRatMatrix::shaped(1, covector.len(), vec![covector.to_vec()])?;
        let coarse = apply(&row, &coarse, &mut work)?[0].clone();
        let latent = apply(&row, &latent, &mut work)?[0].clone();
        let total = &coarse + &latent;
        work.added(1);
        work.wrote(&total);
        work.resident(self.point_entries(point)?);
        Ok((
            BoundaryMemoryPairing {
                coarse,
                latent,
                total,
            },
            work,
        ))
    }

    fn matrices(&self) -> [&ExactRatMatrix; 12] {
        [
            &self.law.transition,
            &self.law.input,
            &self.law.read,
            &self.law.direct,
            self.restriction().map(),
            self.restriction().section(),
            &self.law.kernel,
            &self.law.kernel_coordinates,
            &self.law.latent_transition,
            &self.law.coarse_transition,
            &self.law.coarse_input,
            &self.law.coarse_read,
        ]
    }

    fn entries(&self) -> Result<u64, GlobeError> {
        self.matrices().iter().try_fold(0u64, |sum, matrix| {
            sum.checked_add(
                u64::try_from(matrix.entries().len())
                    .map_err(|_| ExactLinearError::ExtentOverflow)?,
            )
            .ok_or(GlobeError::Linear(ExactLinearError::ExtentOverflow))
        })
    }

    fn point_entries(&self, point: &BoundaryMemoryPoint) -> Result<u64, GlobeError> {
        self.entries()?
            .checked_add(
                u64::try_from(point.coarse.len() + point.latent_at_origin.len())
                    .map_err(|_| ExactLinearError::ExtentOverflow)?,
            )
            .ok_or(GlobeError::Linear(ExactLinearError::ExtentOverflow))
    }

    /// Numerical rational/dimension/clock carrier bits; consumer envelopes,
    /// handles and allocation/runtime profiles remain separately charged.
    pub fn carrier_bits(&self, point: &BoundaryMemoryPoint) -> Result<u64, GlobeError> {
        self.admit(point)?;
        let width = |n: u64| u64::from(64 - n.leading_zeros()).max(1);
        let mut total = width(point.origin_tick) + width(point.current_tick);
        for matrix in self.matrices() {
            total = total
                .checked_add(width(matrix.rows() as u64) + width(matrix.columns() as u64))
                .ok_or(ExactLinearError::ExtentOverflow)?;
            for entry in matrix.entries() {
                total = total
                    .checked_add(entry.numer().bits() + entry.denom().bits())
                    .ok_or(ExactLinearError::ExtentOverflow)?;
            }
        }
        for entry in point.coarse.iter().chain(&point.latent_at_origin) {
            total = total
                .checked_add(entry.numer().bits() + entry.denom().bits())
                .ok_or(ExactLinearError::ExtentOverflow)?;
        }
        Ok(total)
    }
}

impl CausalChord {
    /// ONE midpoint conversion, including initialized free response and direct
    /// feedthrough. The supplied chord must be the consumer's actual admitted
    /// continuous law; this method does not convert a discrete T a second time.
    pub fn reflected_memory(
        &self,
        hop: &Rat,
        direct: ExactRatMatrix,
        restriction: LinearRestriction,
    ) -> Result<(ReflectedBoundaryMemory, ExactWork), GlobeError> {
        if !hop.is_positive() {
            return Err(refused("a positive native Cayley hop"));
        }
        let mut work = ExactWork::nothing();
        let half = hop / Rat::from_integer(2.into());
        let (shift, cost) = self.interior().scaled_with_work(&half);
        append(&mut work, cost);
        let identity = ExactRatMatrix::identity(self.interior().rows())?;
        let left = identity.subtract(&shift)?;
        work.added(
            u64::try_from(left.entries().len()).map_err(|_| ExactLinearError::ExtentOverflow)?,
        );
        for entry in left.entries() {
            work.wrote(entry);
        }
        let inverse =
            inverse(&left, &mut work).map_err(|_| GlobeError::CayleyPole { hop: hop.clone() })?;
        let (right, cost) = identity.add_with_work(&shift)?;
        append(&mut work, cost);
        let transition = product(&inverse, &right, &mut work)?;
        let driven = product(&inverse, self.source(), &mut work)?;
        let (input, cost) = driven.scaled_with_work(hop);
        append(&mut work, cost);
        let read = product(self.read(), &inverse, &mut work)?;
        let image = product(&read, self.source(), &mut work)?;
        let (feedthrough, cost) = image.scaled_with_work(&half);
        append(&mut work, cost);
        let (direct, cost) = direct.add_with_work(&feedthrough)?;
        append(&mut work, cost);
        let (memory, cost) =
            ReflectedBoundaryMemory::new(transition, input, read, direct, restriction)?;
        append(&mut work, cost);
        Ok((memory, work))
    }
}

#[cfg(test)]
mod tests;
