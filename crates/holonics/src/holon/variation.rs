//! **The live columns of an executed tick: the first variation of a clocked Holon law, advanced
//! with the primal and keeping no history** (Refs #73 #63 #62).
//!
//! [definition; agent-inferred, October 11] A clocked Holon law executes one tick `W_(t+1) = T_t W_t
//! + B_t a_t` at a time. Its first variation along a parameter direction `d` is a column `J` of the
//! same chart as the state, and one executed tick carries it by the same affine map with the
//! parameter's sensitivity as its forcing:
//!
//! ```text
//! J_(t+1) = T_t J_t + b_t(d),     J_0 given (zero at a held opening),     b_t(d) = (∂ tick_t / ∂ d) at the executed point
//! ```
//!
//! Written as the executed solve (a midpoint tick `S W⁺ = R W + h F a`, `T = S⁻¹ R`) the column obeys
//! `S J⁺ = R J + f_t(d)`: the solve is the primal's own and never an inverse of `R` (`T` can be
//! singular). Which `T_t` and which `b_t(d)` is the medium's: the HNN's contact tick
//! ([`crate::hnn::word::variation`]: the full signed tick, then the contact's transit variation at the
//! tick's primal state and midpoint) and the acoustic passage's executed midpoint map
//! ([`crate::physics::fluid::medium`]: the map with the stiffness sensitivity as the right side) each
//! supply their own as a [`ColumnLaw`] over the tick they just executed.
//!
//! [definition] **One owner of the columns.** [`TickColumns`] holds the directions and the current
//! columns, one per direction, and nothing else: each tick replaces every column by its successor
//! (all or none, the old population dropped at the publication), so no state array, no multiplier, no per-occurrence chain of columns and no tape is kept. The tick it is
//! handed is the tick being executed; a consumer that reads a column after the passage ran from a
//! recorded tick has left this owner. The columns are the first jet of the executed passage along the
//! directions ([`crate::ratio`]'s jets), so two consumers' columns can differ only in their chart and
//! their forcing, never in what advancing them means.
//!
//! | Lean | Rust |
//! |---|---|
//! | `HNN/Propagation.word_variation_exact` (the variation of a word, tape-free) | [`TickColumns::advance`] at the Word's contact tick |
//! | `Holon/QuadraticMoment.contract_quadraticMoment_eq_enumerateQuadraticReceiver` (`φ` and `g` as contractions of `Σ_t z_t z_tᵀ`, `z = (n, J)`) | [`TickColumns::advance_read`] at the acoustic passage |
//!
//! [open] The shared column law `J_(t+1) = T_t J_t + b_t(d)` as one statement over a clocked Holon
//! law, and the equation that columns advanced in the live tick equal columns advanced from the
//! recorded ticks, are owed in #62.

use thiserror::Error;

/// Every refusal of the owner.
#[derive(Clone, Debug, Error, PartialEq, Eq)]
pub enum ColumnError {
    #[error("one column per direction: {directions} directions, {columns} columns")]
    Population { directions: usize, columns: usize },
    #[error("the ticks the columns have followed no longer fit their count")]
    TickCount,
}

/// [definition] **A medium's executed tick as the map on one column** `J ↦ T_t J + b_t(d)`: its
/// direction `d`, the column in the medium's own chart, and `tick`, the tick that was just executed
/// (its operator and forcing are the medium's: for example the primal point and midpoint, or the
/// before and after states). The law reads the tick only; it holds no earlier tick.
pub trait ColumnLaw<T: ?Sized> {
    type Direction;
    type Column;
    type Error;

    /// The column after the executed tick, in the column's own chart.
    fn transport(
        &self,
        tick: &T,
        direction: &Self::Direction,
        column: &Self::Column,
    ) -> Result<Self::Column, Self::Error>;
}

/// [definition; agent-inferred, October 11] **The live columns**: the directions `d_k` and the
/// current column `J_k` of each, advanced one executed tick at a time ([`ColumnLaw`]) and overwritten
/// in place. It counts the ticks the columns have followed since they were set, as bookkeeping and
/// never as a receiver's clock, and keeps no history. An advance is all or none: a refused tick
/// leaves every column and the count as they were.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TickColumns<D, C> {
    directions: Vec<D>,
    columns: Vec<C>,
    ticks: usize,
}

impl<D, C> TickColumns<D, C> {
    /// **Open the columns**: one column per direction, no tick followed.
    pub fn new(directions: Vec<D>, columns: Vec<C>) -> Result<Self, ColumnError> {
        if directions.len() != columns.len() {
            return Err(ColumnError::Population {
                directions: directions.len(),
                columns: columns.len(),
            });
        }
        Ok(Self {
            directions,
            columns,
            ticks: 0,
        })
    }

    pub fn directions(&self) -> &[D] {
        &self.directions
    }

    /// The current columns, one per direction: the first variation at the tick last followed. Not a
    /// history.
    pub fn columns(&self) -> &[C] {
        &self.columns
    }

    /// The executed ticks the columns have followed since they were set.
    pub fn ticks(&self) -> usize {
        self.ticks
    }

    /// The column-ticks followed: `ticks × directions`, or `None` past `usize`.
    pub fn column_ticks(&self) -> Option<usize> {
        self.ticks.checked_mul(self.directions.len())
    }

    /// **Set the columns anew** at a crossing or an opening (the directions stay, the ticks followed
    /// restart): one column per direction.
    pub fn set(&mut self, columns: Vec<C>) -> Result<(), ColumnError> {
        if columns.len() != self.directions.len() {
            return Err(ColumnError::Population {
                directions: self.directions.len(),
                columns: columns.len(),
            });
        }
        self.columns = columns;
        self.ticks = 0;
        Ok(())
    }

    /// **Advance every column through the tick just executed**, reading each column's change beside
    /// its advance: `read(J_k, J_k⁺)` sees the column before and after the tick and its result is
    /// returned in direction order. The complete next population is staged and published only when
    /// every column and every reading of the tick has succeeded, so a refused tick leaves the
    /// columns and their count exactly as they were (a retry never transports a column twice). The
    /// count is checked before anything is transported. The staged population is the current
    /// columns' successor, not a history: the old columns are dropped at the publication.
    pub fn advance_read<T, L, R>(
        &mut self,
        law: &L,
        tick: &T,
        mut read: impl FnMut(&C, &C) -> Result<R, L::Error>,
    ) -> Result<Vec<R>, L::Error>
    where
        T: ?Sized,
        L: ColumnLaw<T, Direction = D, Column = C>,
        L::Error: From<ColumnError>,
    {
        let ticks = self.ticks.checked_add(1).ok_or(ColumnError::TickCount)?;
        let mut next = Vec::with_capacity(self.columns.len());
        let mut readings = Vec::with_capacity(self.columns.len());
        for (direction, column) in self.directions.iter().zip(&self.columns) {
            let moved = law.transport(tick, direction, column)?;
            readings.push(read(column, &moved)?);
            next.push(moved);
        }
        self.columns = next;
        self.ticks = ticks;
        Ok(readings)
    }

    /// **Advance every column through the tick just executed**: `J_k ← T_t J_k + b_t(d_k)`, all or
    /// none ([`Self::advance_read`]).
    pub fn advance<T, L>(&mut self, law: &L, tick: &T) -> Result<(), L::Error>
    where
        T: ?Sized,
        L: ColumnLaw<T, Direction = D, Column = C>,
        L::Error: From<ColumnError>,
    {
        self.advance_read(law, tick, |_, _| Ok(())).map(|_| ())
    }

    /// The same all-or-none owner when co-present columns execute as one panel.
    /// The realization consumes the entire present population; its complete successor
    /// replaces that population only after its shape and tick count are admitted.
    pub fn advance_panel<E>(
        &mut self,
        transport: impl FnOnce(&[D], &[C]) -> Result<Vec<C>, E>,
    ) -> Result<(), E>
    where
        E: From<ColumnError>,
    {
        let ticks = self.ticks.checked_add(1).ok_or(ColumnError::TickCount)?;
        let next = transport(&self.directions, &self.columns)?;
        if next.len() != self.directions.len() {
            return Err(ColumnError::Population {
                directions: self.directions.len(), columns: next.len(),
            }.into());
        }
        self.columns = next;
        self.ticks = ticks;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ratio::Rat;
    use crate::ratio::rat;

    /// The affine tick `J ↦ a J + d` on a rational column: the smallest law with a direction.
    struct Affine(Rat);

    impl ColumnLaw<Rat> for Affine {
        type Direction = Rat;
        type Column = Rat;
        type Error = ColumnError;

        fn transport(&self, tick: &Rat, direction: &Rat, column: &Rat) -> Result<Rat, ColumnError> {
            Ok(&self.0 * column + tick * direction)
        }
    }

    /// The owner overwrites each column in place and keeps no history: after `n` ticks of
    /// `J ↦ aJ + t d` the column is the closed form `Σ_t a^(n−1−t) t d`, read exactly, and the
    /// owner holds one column per direction and the tick count.
    #[test]
    fn the_columns_follow_the_executed_ticks_and_keep_no_history() {
        let law = Affine(rat(1, 2));
        let mut owner =
            TickColumns::new(vec![rat(1, 1), rat(-3, 1)], vec![rat(0, 1), rat(0, 1)]).unwrap();
        let mut seen = Vec::new();
        for t in 1..=4 {
            let tick = rat(t, 1);
            let read = owner
                .advance_read(&law, &tick, |before, after| Ok((before.clone(), after.clone())))
                .unwrap();
            seen.push(read);
        }
        // d = 1: 1, 2.5, 4.25, 6.125 ... as exact ratios.
        let column = |t: usize, k: usize| seen[t][k].1.clone();
        assert_eq!(column(0, 0), rat(1, 1));
        assert_eq!(column(1, 0), rat(5, 2));
        assert_eq!(column(2, 0), rat(17, 4));
        assert_eq!(column(3, 0), rat(49, 8));
        assert_eq!(owner.columns()[0], rat(49, 8));
        assert_eq!(owner.columns()[1], rat(-147, 8));
        // The reading saw each column before the tick: the previous column.
        assert_eq!(seen[2][0].0, rat(5, 2));
        assert_eq!(owner.ticks(), 4);
        assert_eq!(owner.column_ticks(), Some(8));
        // `advance` is `advance_read` without the reading.
        let mut twin = TickColumns::new(vec![rat(1, 1), rat(-3, 1)], vec![rat(0, 1), rat(0, 1)]).unwrap();
        for t in 1..=4 {
            twin.advance(&law, &rat(t, 1)).unwrap();
        }
        assert_eq!(twin, owner);
    }

    /// A law that refuses on the second direction.
    struct Refusing(std::cell::Cell<usize>);

    impl ColumnLaw<Rat> for Refusing {
        type Direction = Rat;
        type Column = Rat;
        type Error = ColumnError;

        fn transport(&self, tick: &Rat, direction: &Rat, column: &Rat) -> Result<Rat, ColumnError> {
            self.0.set(self.0.get() + 1);
            if direction == &rat(2, 1) {
                return Err(ColumnError::Population { directions: 0, columns: 0 });
            }
            Ok(column + tick * direction)
        }
    }

    /// An advance is all or none: a refusal on the second direction leaves the first column, the
    /// second and the count as they were, so a retry cannot transport the first twice; and a count
    /// that no longer fits is refused before any column is transported.
    #[test]
    fn a_refused_tick_changes_no_column_and_no_count() {
        let law = Refusing(std::cell::Cell::new(0));
        let mut owner =
            TickColumns::new(vec![rat(1, 1), rat(2, 1)], vec![rat(5, 1), rat(7, 1)]).unwrap();
        let before = owner.clone();
        assert!(owner.advance(&law, &rat(3, 1)).is_err());
        assert_eq!(owner, before);
        assert_eq!(law.0.get(), 2, "the first direction was transported, then the second refused");
        assert!(owner.advance_read(&law, &rat(3, 1), |_, _| Ok(())).is_err());
        assert_eq!(owner, before);

        let calls = Refusing(std::cell::Cell::new(0));
        let mut full = TickColumns::new(vec![rat(1, 1)], vec![rat(0, 1)]).unwrap();
        full.ticks = usize::MAX;
        assert_eq!(full.advance(&calls, &rat(1, 1)), Err(ColumnError::TickCount));
        assert_eq!(calls.0.get(), 0, "the count is checked before anything is transported");
        assert_eq!(full.ticks(), usize::MAX);
        assert_eq!(full.columns()[0], rat(0, 1));
    }

    #[test]
    fn a_column_population_is_one_per_direction() {
        assert_eq!(
            TickColumns::new(vec![rat(1, 1)], Vec::<Rat>::new()).unwrap_err(),
            ColumnError::Population {
                directions: 1,
                columns: 0
            }
        );
        let mut owner = TickColumns::new(vec![rat(1, 1)], vec![rat(2, 1)]).unwrap();
        owner.advance(&Affine(rat(1, 1)), &rat(1, 1)).unwrap();
        assert_eq!(owner.ticks(), 1);
        assert!(owner.set(vec![]).is_err());
        owner.set(vec![rat(7, 1)]).unwrap();
        assert_eq!((owner.ticks(), owner.columns()[0].clone()), (0, rat(7, 1)));
    }
}
