//! The source pair read publishes at the least grain that separates its erased components.
//!
//! A demand belongs to one declared offset and one output row. The source moment's common
//! `pair_read` is the law for the published, retained and promoted ports; another offset cannot
//! discharge it. Promotion is the carrier's existing re-base, with no deposit or clock advance.

use super::{BudgetedCarry, Carrier, Carry, Constitution, Locus};
use crate::hnn::HnnError;
use crate::hnn::field::{ConstitutionRead, Field};
use crate::hnn::moment::{PairPort, SourceMoment};
use crate::ratio::Rat;
use num_traits::{Signed, Zero};

/// The exact read of one occupied offset before and after the proposed source refinement.
/// Deltas are `promoted - published`, with the same phase rotations as the executed open.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourcePrecisionRead {
    offset: usize,
    published: Vec<Rat>,
    retained: Vec<Rat>,
    promoted: Vec<Rat>,
    deltas: Vec<Rat>,
}

impl SourcePrecisionRead {
    pub fn offset(&self) -> usize {
        self.offset
    }
    pub fn published(&self) -> &[Rat] {
        &self.published
    }
    pub fn retained(&self) -> &[Rat] {
        &self.retained
    }
    pub fn promoted(&self) -> &[Rat] {
        &self.promoted
    }
    pub fn deltas(&self) -> &[Rat] {
        &self.deltas
    }
}

/// A source precision event witnesses the pair components erased by the current publication.
/// Its least refinement is bounded by the source locus's own budgeted-carry precision, and its
/// exact per-offset deltas introduce no authored output tolerance. Construction and mutation are
/// sealed: publication must match the exact producer, not merely its local commit clock.
/// ```compile_fail,E0616
/// use holonics::hnn::constitution::SourcePrecision;
/// fn forge_level(event: &mut SourcePrecision) { event.levels = 100; }
/// ```
#[derive(Clone, PartialEq, Eq)]
pub struct SourcePrecision {
    producer: Box<Constitution>,
    ring: usize,
    commit: u64,
    levels: u32,
    from_exponent: u32,
    to_exponent: u32,
    erased: Vec<(usize, usize)>,
    reads: Vec<SourcePrecisionRead>,
}

impl SourcePrecision {
    pub fn ring(&self) -> usize {
        self.ring
    }
    pub fn commit(&self) -> u64 {
        self.commit
    }
    pub fn levels(&self) -> u32 {
        self.levels
    }
    pub fn from_exponent(&self) -> u32 {
        self.from_exponent
    }
    pub fn to_exponent(&self) -> u32 {
        self.to_exponent
    }
    /// Each demanded `(offset, output row)` has a zero published read and a nonzero retained read.
    pub fn erased(&self) -> &[(usize, usize)] {
        &self.erased
    }
    /// Reads in the field's declared offset order, omitting offsets with an empty table.
    pub fn reads(&self) -> &[SourcePrecisionRead] {
        &self.reads
    }

    /// A commit is a local clock, not a global material identity. Publication must match the
    /// complete exact producer, including another constitution with the same commit number.
    pub fn check_constitution(&self, constitution: &Constitution) -> Result<(), HnnError> {
        if constitution.commit() != self.commit {
            return Err(HnnError::StaleDeposit {
                staged: self.commit,
                published: constitution.commit(),
            });
        }
        if constitution != self.producer.as_ref() {
            return Err(HnnError::Unadmitted {
                reason: "source precision belongs to a different exact producer material",
            });
        }
        Ok(())
    }
}

impl std::fmt::Debug for SourcePrecision {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("SourcePrecision")
            .field("ring", &self.ring)
            .field("commit", &self.commit)
            .field("levels", &self.levels)
            .field("from_exponent", &self.from_exponent)
            .field("to_exponent", &self.to_exponent)
            .field("erased", &self.erased)
            .field("reads", &self.reads)
            .finish_non_exhaustive()
    }
}

#[derive(Clone, Copy)]
enum PairProjection {
    Published,
    Retained,
    Promoted(u32),
}

impl Constitution {
    /// [proved-derived; agent-inferred] Find the least `1 <= j <= k_m` separating every erased
    /// pair read `pi_delta(P) = sum_c P_g^(-c) contraction(P, table_delta, c)`. A component is a
    /// demand exactly when its published read is zero and its retained read is nonzero; the
    /// promoted read must be nonzero and differ from the retained read by strictly less than that
    /// retained component's magnitude. Each offset and each row is independent.
    ///
    /// `k_m` is this locus's `BudgetedCarry::precision`, with its clock kept. At that refinement
    /// every lawful gamma-grid remainder is published exactly, so the search is bounded by the
    /// carrier's own law. An older off-grid carry that does not separate within that bound gives
    /// `SourcePrecision`, never a widened search. No source tolerance is declared or inferred.
    pub fn source_precision_event(
        &self,
        field: &Field,
        ring: usize,
        moment: &SourceMoment,
    ) -> Result<Option<SourcePrecision>, HnnError> {
        let locus = Locus::SourcePort(ring);
        let mut reads = Vec::new();
        let mut erased = Vec::new();
        for &offset in field.offsets() {
            // Empty tables have no read and require no pair port, as in moment_parts.
            if moment.pair_population(ring, offset)? == 0 {
                continue;
            }
            let published = moment
                .pair_read(
                    field,
                    ring,
                    offset,
                    &self.pair_port_at(ring, offset, PairProjection::Published)?,
                )?
                .expect("a nonempty offset table has a pair read");
            let retained = moment
                .pair_read(
                    field,
                    ring,
                    offset,
                    &self.pair_port_at(ring, offset, PairProjection::Retained)?,
                )?
                .expect("the same nonempty offset table has a retained read");
            for (row, (published, retained)) in published.iter().zip(&retained).enumerate() {
                if published.is_zero() && !retained.is_zero() {
                    erased.push((offset, row));
                }
            }
            reads.push(SourcePrecisionRead {
                offset,
                published,
                retained,
                promoted: Vec::new(),
                deltas: Vec::new(),
            });
        }
        if erased.is_empty() {
            return Ok(None);
        }
        let lattice = self.lattice(locus)?;
        let from_exponent = lattice.exponent();
        let precision = BudgetedCarry::new(lattice, self.clock(locus)).precision();
        for levels in 1..=precision {
            let to_exponent = from_exponent.checked_add(levels).ok_or(HnnError::Rebase {
                exponent: from_exponent,
                levels,
                staged: 0,
            })?;
            for read in &mut reads {
                read.promoted = moment
                    .pair_read(
                        field,
                        ring,
                        read.offset,
                        &self.pair_port_at(ring, read.offset, PairProjection::Promoted(levels))?,
                    )?
                    .expect("the same nonempty offset table has a promoted read");
                read.deltas = read
                    .promoted
                    .iter()
                    .zip(&read.published)
                    .map(|(promoted, published)| promoted - published)
                    .collect();
            }
            if reads.iter().any(|read| {
                read.published
                    .iter()
                    .zip(&read.retained)
                    .zip(&read.promoted)
                    .any(|((published, retained), promoted)| {
                        published.is_zero()
                            && !retained.is_zero()
                            && (promoted.is_zero() || (retained - promoted).abs() >= retained.abs())
                    })
            }) {
                continue;
            }
            return Ok(Some(SourcePrecision {
                producer: Box::new(self.clone()),
                ring,
                commit: self.commit,
                levels,
                from_exponent,
                to_exponent,
                erased,
                reads,
            }));
        }
        Err(HnnError::SourcePrecision {
            ring,
            exponent: from_exponent,
            precision,
        })
    }

    /// One factor/carry reading for every representation. A family's flat entry is
    /// `rho * width + i`, the row order used by `carried_rows` at its deposit.
    fn pair_carriers(
        &self,
        ring: usize,
        offset: usize,
    ) -> Result<([Vec<Vec<Rat>>; 3], [Carry; 3]), HnnError> {
        self.rings
            .get(ring)
            .ok_or(HnnError::MissingSourcePort { ring })?;
        let pair = self
            .pair_port(ring, offset)
            .ok_or(HnnError::MissingSourcePort { ring })?;
        let factors = [
            pair.outputs().to_vec(),
            pair.current_reads().to_vec(),
            pair.earlier_reads().to_vec(),
        ];
        let locus = Locus::SourcePort(ring);
        let carries: [Carry; 3] = std::array::from_fn(|family| {
            self.carries
                .get(&(locus, Carrier::Pair { offset, family }))
                .cloned()
                .unwrap_or_default()
        });
        for (factor, carry) in factors.iter().zip(&carries) {
            let entries: usize = factor.iter().map(Vec::len).sum();
            if let Some(&index) = carry.0.keys().next_back()
                && index >= entries
            {
                return Err(HnnError::Shape {
                    what: "source pair carrier",
                    expected: entries,
                    found: index + 1,
                });
            }
        }
        Ok((factors, carries))
    }

    fn pair_port_at(
        &self,
        ring: usize,
        offset: usize,
        projection: PairProjection,
    ) -> Result<PairPort, HnnError> {
        if let PairProjection::Promoted(levels) = projection {
            return self.rebase_pair(ring, offset, levels).map(|(pair, _)| pair);
        }
        let (mut factors, carries) = self.pair_carriers(ring, offset)?;
        if let PairProjection::Retained = projection {
            for (factor, carry) in factors.iter_mut().zip(&carries) {
                for (index, value) in factor.iter_mut().flatten().enumerate() {
                    if let Some(remainder) = carry.0.get(&index) {
                        *value += remainder;
                    }
                }
            }
        }
        let [outputs, current, earlier] = factors;
        PairPort::new(outputs, current, earlier)
    }

    /// The event and the actual source re-base share the promotion itself, including all three
    /// factor families and the exact `BudgetedCarry::rebase` division. The caller publishes the
    /// returned port and carries together; this read changes no clock or constitution.
    pub(super) fn rebase_pair(
        &self,
        ring: usize,
        offset: usize,
        levels: u32,
    ) -> Result<(PairPort, [Carry; 3]), HnnError> {
        let (mut factors, mut carries) = self.pair_carriers(ring, offset)?;
        let mut flat: [Vec<Rat>; 3] =
            std::array::from_fn(|family| factors[family].iter().flatten().cloned().collect());
        let locus = Locus::SourcePort(ring);
        let mut at = BudgetedCarry::new(self.lattice(locus)?, self.clock(locus));
        let [outputs, current, earlier] = &mut flat;
        let [output_carry, current_carry, earlier_carry] = &mut carries;
        at.rebase(
            levels,
            &mut [
                (output_carry, outputs.as_mut_slice()),
                (current_carry, current.as_mut_slice()),
                (earlier_carry, earlier.as_mut_slice()),
            ],
        )?;
        for (factor, flat) in factors.iter_mut().zip(flat) {
            for (entry, value) in factor.iter_mut().flatten().zip(flat) {
                *entry = value;
            }
        }
        let [outputs, current, earlier] = factors;
        Ok((PairPort::new(outputs, current, earlier)?, carries))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hnn::field::Current;
    use crate::hnn::tests::learning::{OPEN_BUDGET, chain_declaration};
    use crate::hnn::tests::support::encoded;
    use crate::ratio::integer;

    fn fixture(offsets: &[usize], cells: &[usize]) -> (Field, Constitution, SourceMoment) {
        let mut declaration = chain_declaration(1 << 16);
        declaration.offsets = offsets.to_vec();
        declaration.lattice.clear();
        let field = Field::declare(declaration.by_lattice_rule()).unwrap();
        let constitution = Constitution::initial(&field, OPEN_BUDGET).unwrap();
        let mut current = Current::at_rest(&field);
        let mut moment = SourceMoment::open(&field, &current);
        let ingested = moment
            .ingest(&field, &mut current, &encoded(&field, cells))
            .unwrap();
        assert_eq!(ingested.cells, cells.len());
        (field, constitution, moment)
    }

    /// A constant output on one rank, read with unit current/earlier factors. Its rotation is
    /// itself, so the fixtures test erasure and separation without selecting a preferred phase.
    fn constant_pair(field: &Field, value: Rat) -> PairPort {
        let width = field.ring(0).width();
        let mut outputs = vec![vec![Rat::zero(); width]; width];
        let mut reads = vec![vec![Rat::zero(); field.alphabet()]; width];
        outputs[0] = vec![value; width];
        reads[0] = vec![integer(1); field.alphabet()];
        PairPort::new(outputs, reads.clone(), reads).unwrap()
    }

    fn hold_output(constitution: &mut Constitution, field: &Field, offset: usize, remainder: Rat) {
        let mut carry = Carry::default();
        for row in 0..field.ring(0).width() {
            carry.0.insert(row, remainder.clone());
        }
        constitution.carries.insert(
            (Locus::SourcePort(0), Carrier::Pair { offset, family: 0 }),
            carry,
        );
        constitution.clocks.insert(Locus::SourcePort(0), 4);
    }

    fn separates(read: &SourcePrecisionRead, promoted: &[Rat]) -> bool {
        read.published()
            .iter()
            .zip(read.retained())
            .zip(promoted)
            .all(|((published, retained), promoted)| {
                !published.is_zero()
                    || retained.is_zero()
                    || (!promoted.is_zero() && (retained - promoted).abs() < retained.abs())
            })
    }

    #[test]
    fn source_precision_restores_an_erased_pair_read_at_the_least_level() {
        let (field, mut constitution, moment) = fixture(&[1], &[0, 0]);
        constitution = constitution
            .with_pair(0, 1, constant_pair(&field, Rat::zero()))
            .unwrap();
        let locus = Locus::SourcePort(0);
        let unit = constitution.lattice(locus).unwrap().unit();
        hold_output(&mut constitution, &field, 1, unit / integer(8));
        let event = constitution
            .source_precision_event(&field, 0, &moment)
            .unwrap()
            .unwrap();
        let expected: Vec<_> = event
            .reads()
            .iter()
            .flat_map(|read| {
                read.published()
                    .iter()
                    .zip(read.retained())
                    .enumerate()
                    .filter_map(move |(row, (published, retained))| {
                        (published.is_zero() && !retained.is_zero()).then_some((read.offset(), row))
                    })
            })
            .collect();
        assert!(!expected.is_empty());
        assert_eq!(event.erased(), expected);
        assert_eq!(event.levels(), 3);
        assert_eq!(event.commit(), constitution.commit());
        assert_eq!(event.to_exponent(), event.from_exponent() + event.levels());
        event.check_constitution(&constitution).unwrap();
        let read = &event.reads()[0];
        assert!(separates(read, read.promoted()));
        assert_eq!(read.promoted(), read.retained());
        assert_eq!(read.deltas(), read.promoted());
        let previous = constitution
            .rebase_pair(0, 1, event.levels() - 1)
            .unwrap()
            .0;
        let previous = moment.pair_read(&field, 0, 1, &previous).unwrap().unwrap();
        assert!(
            !separates(read, &previous),
            "the immediately coarser grain must fail"
        );
        // At the half-unit tie the read is already nonzero but the residual is still equal to
        // the retained value: nonzero alone is not the strict separation criterion.
        assert!(previous.iter().all(|value| !value.is_zero()));
        for levels in 0..event.levels() {
            let port = constitution.rebase_pair(0, 1, levels).unwrap().0;
            let promoted = moment.pair_read(&field, 0, 1, &port).unwrap().unwrap();
            assert!(!separates(read, &promoted));
        }
    }

    #[test]
    fn no_erased_pair_read_derives_no_event() {
        let (field, constitution, moment) = fixture(&[1], &[0, 0]);
        let published = constitution
            .clone()
            .with_pair(0, 1, constant_pair(&field, integer(1)))
            .unwrap();
        assert!(
            moment
                .pair_read(&field, 0, 1, published.pair_port(0, 1).unwrap())
                .unwrap()
                .unwrap()
                .iter()
                .all(|value| !value.is_zero())
        );
        assert!(
            published
                .source_precision_event(&field, 0, &moment)
                .unwrap()
                .is_none()
        );
        let zero = constitution
            .with_pair(0, 1, constant_pair(&field, Rat::zero()))
            .unwrap();
        assert!(
            zero.source_precision_event(&field, 0, &moment)
                .unwrap()
                .is_none()
        );
        let empty = SourceMoment::open(&field, &Current::at_rest(&field));
        assert_eq!(
            empty
                .pair_read(&field, 0, 1, zero.pair_port(0, 1).unwrap())
                .unwrap(),
            None
        );
        assert!(
            zero.source_precision_event(&field, 0, &empty)
                .unwrap()
                .is_none()
        );
    }

    #[test]
    fn each_offset_is_its_own_demand() {
        let (field, mut constitution, moment) = fixture(&[1, 2], &[0, 0, 0]);
        constitution = constitution
            .with_pair(0, 1, constant_pair(&field, Rat::zero()))
            .unwrap()
            .with_pair(0, 2, constant_pair(&field, integer(1)))
            .unwrap();
        let unit = constitution.lattice(Locus::SourcePort(0)).unwrap().unit();
        hold_output(&mut constitution, &field, 1, unit / integer(8));
        let event = constitution
            .source_precision_event(&field, 0, &moment)
            .unwrap()
            .unwrap();
        let first = event
            .reads()
            .iter()
            .find(|read| read.offset() == 1)
            .unwrap();
        let second = event
            .reads()
            .iter()
            .find(|read| read.offset() == 2)
            .unwrap();
        assert!(!event.erased().is_empty());
        assert!(
            event
                .erased()
                .iter()
                .all(|&(offset, row)| { offset == 1 && !second.published()[row].is_zero() })
        );
        assert!(first.published().iter().all(Zero::is_zero));
        assert!(first.retained().iter().all(|value| !value.is_zero()));
        assert!(separates(first, first.promoted()));
        assert_eq!(second.promoted(), second.published());
        assert!(second.deltas().iter().all(Zero::is_zero));
    }

    #[test]
    fn source_precision_reads_the_cubic_carry_of_all_three_pair_families() {
        let (field, mut constitution, moment) = fixture(&[1], &[0, 0]);
        let width = field.ring(0).width();
        constitution = constitution
            .with_pair(
                0,
                1,
                PairPort::new(
                    vec![vec![Rat::zero(); width]; width],
                    vec![vec![Rat::zero(); field.alphabet()]; width],
                    vec![vec![Rat::zero(); field.alphabet()]; width],
                )
                .unwrap(),
            )
            .unwrap();
        let locus = Locus::SourcePort(0);
        let remainder = constitution.lattice(locus).unwrap().unit() / integer(8);
        hold_output(&mut constitution, &field, 1, remainder.clone());
        for family in 1..3 {
            constitution.carries.insert(
                (locus, Carrier::Pair { offset: 1, family }),
                Carry(
                    (0..field.alphabet())
                        .map(|index| (index, remainder.clone()))
                        .collect(),
                ),
            );
        }
        let event = constitution
            .source_precision_event(&field, 0, &moment)
            .unwrap()
            .unwrap();
        assert_eq!(event.levels(), 3);
        let read = &event.reads()[0];
        let cube = &remainder * &remainder * &remainder;
        assert!(read.published().iter().all(Zero::is_zero));
        assert!(read.retained().iter().all(|value| value == &cube));
        assert_eq!(read.promoted(), read.retained());
        let (pair, carries) = constitution.rebase_pair(0, 1, event.levels()).unwrap();
        assert!(carries.iter().all(|carry| carry.0.is_empty()));
        assert_eq!(
            moment.pair_read(&field, 0, 1, &pair).unwrap().unwrap(),
            read.promoted(),
        );
        let coarser = constitution
            .rebase_pair(0, 1, event.levels() - 1)
            .unwrap()
            .0;
        let coarser = moment.pair_read(&field, 0, 1, &coarser).unwrap().unwrap();
        assert!(
            coarser
                .iter()
                .zip(read.retained())
                .all(|(promoted, retained)| { promoted == &(integer(8) * retained) })
        );
        assert!(!separates(read, &coarser));
    }

    #[test]
    fn source_precision_refuses_an_off_grid_carry_at_its_own_bound() {
        let (field, mut constitution, moment) = fixture(&[1], &[0, 0]);
        constitution = constitution
            .with_pair(0, 1, constant_pair(&field, Rat::zero()))
            .unwrap();
        let locus = Locus::SourcePort(0);
        let exponent = constitution.lattice(locus).unwrap().exponent();
        let remainder = constitution.lattice(locus).unwrap().unit() / integer(9);
        hold_output(&mut constitution, &field, 1, remainder);
        constitution.clocks.insert(locus, 1);
        let before = constitution.clone();
        let precision = BudgetedCarry::new(constitution.lattice(locus).unwrap(), 1).precision();
        assert_eq!(precision, 1);
        assert!(matches!(
            constitution.source_precision_event(&field, 0, &moment),
            Err(HnnError::SourcePrecision { ring: 0, exponent: found, precision: bound })
                if found == exponent && bound == precision
        ));
        assert_eq!(constitution, before);
    }
}
