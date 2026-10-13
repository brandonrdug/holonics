//! Actual power-conjugate exterior return on one nonloaded native storage port.
//!
//! [agent-inferred; Refs #73 #62] After the native full tick emits `a`, the actual
//! co-clock World returns `b`. Replacing that storage wave before the next tick supplies
//! `W_boundary = h Y (|b|²-|a|²)/4 = -W_World`. No source moment is deposited or
//! injected again. The intervention operands live only until this Word's conditional
//! return; the Resident retains the resulting current and actual World state.

use super::*;

/// One contemporary source-wave codec fibre, in the actual wave coordinate. It is
/// distinct from the interior contact solve fibre and from the World's raw return.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourceBoundaryCarry {
    ring: usize,
    tick: usize,
    h: Rat,
    y: Rat,
    quantum: Option<Rat>,
    remainder: Vec<Rat>,
}

impl SourceBoundaryCarry {
    pub fn ring(&self) -> usize {
        self.ring
    }
    pub fn tick(&self) -> usize {
        self.tick
    }
    pub fn remainder(&self) -> &[Rat] {
        &self.remainder
    }
    pub fn bits(&self) -> u64 {
        let width = |x: &Rat| x.numer().bits() + x.denom().bits();
        self.remainder.iter().map(width).sum::<u64>()
            + width(&self.h)
            + width(&self.y)
            + self.quantum.as_ref().map_or(1, width)
            + u64::from(usize::BITS - self.ring.leading_zeros())
            + u64::from(usize::BITS - self.tick.leading_zeros())
    }
    pub(crate) fn same_mesh(&self, other: &Self) -> bool {
        self.ring == other.ring
            && self.h == other.h
            && self.y == other.y
            && self.quantum == other.quantum
            && self.remainder.len() == other.remainder.len()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourceWaveReturn {
    /// Local full-tick count; the actual clock is `Word::opened_at() + tick`.
    pub tick: usize,
    pub ring: usize,
    pub incident: Vec<Rat>,
    pub reflected: Vec<Rat>,
    pub work: Rat,
    /// Actual returned representative and signed wave-codec defect, separate from World work.
    pub realized: Vec<Rat>,
    pub split: Rat,
    pub bound: Rat,
}

impl Word<'_> {
    pub fn source_returns(&self) -> &[SourceWaveReturn] {
        &self.source_returns
    }

    pub(crate) fn source_boundary_carry(
        &self,
        ring: usize,
    ) -> Result<SourceBoundaryCarry, HnnError> {
        self.admit_source_boundary(ring)?;
        self.admit_completed_recording()?;
        let quantum = self.transient().map(|l| l.unit().clone());
        let remainder = self.carried.storage[ring].clone();
        if quantum.as_ref().is_some_and(|q| {
            remainder
                .iter()
                .any(|r| integer(2) * r < -q || integer(2) * r >= *q)
        }) {
            return Err(HnnError::Unadmitted {
                reason: "the retained World wave remainder lies in its actual signed half-open cell",
            });
        }
        Ok(SourceBoundaryCarry {
            ring,
            tick: self.opened_at + self.ticks(),
            h: self.field.step().clone(),
            y: self.field.ring(ring).admittance().clone(),
            quantum,
            remainder,
        })
    }

    pub(crate) fn restore_source_boundary(
        &mut self,
        carry: &SourceBoundaryCarry,
    ) -> Result<(), HnnError> {
        let actual = self.source_boundary_carry(carry.ring)?;
        if self.ticks() != 0
            || !actual.same_mesh(carry)
            || actual.tick != carry.tick
            || (actual.remainder.iter().any(|r| !r.is_zero())
                && actual.remainder != carry.remainder)
        {
            return Err(HnnError::Unadmitted {
                reason: "a World boundary continues only its actual unrun clock and unchanged wave decoder",
            });
        }
        self.carried.storage[carry.ring] = carry.remainder.clone();
        self.peak_bits = self.peak_bits.max(self.state_bits());
        Ok(())
    }

    pub(crate) fn admit_source_boundary(&self, ring: usize) -> Result<(), HnnError> {
        if !self.field.sources().contains(&ring)
            || self
                .operands
                .resonators()
                .get(ring)
                .is_none_or(Option::is_some)
            || ( self.operands.lattice().is_some() && self.recording.is_none())
            || self.is_ended()
        {
            return Err(HnnError::Unadmitted {
                reason: "a nonloaded source storage port on the exact or actually recorded co-clock World boundary",
            });
        }
        Ok(())
    }

    pub(crate) fn source_wave(&self, ring: usize) -> Result<&[Rat], HnnError> {
        self.admit_source_boundary(ring)?;
        Ok(&self.storage[ring])
    }

    /// Read every fallible balance before publication; no partially changed native storage.
    pub(crate) fn return_source_wave(
        &mut self,
        ring: usize,
        native_tick: usize,
        incident: &[Rat],
        reflected: &[Rat],
        world_work: &Rat,
    ) -> Result<(), HnnError> {
        self.admit_source_boundary(ring)?;
        let tick = self.ticks();
        if tick == 0
            || self.opened_at.checked_add(tick) != Some(native_tick)
            || self.balances.len() != tick
            || self.fields.len() != tick
            || !self.balances.is_whole()
            || !self.fields.is_whole()
            || self.source_returns.last().is_some_and(|r| r.tick == tick)
            || self.storage[ring] != incident
            || reflected.len() != incident.len()
        {
            return Err(HnnError::Unadmitted {
                reason: "one actual returned wave on its just-executed source port and common clock",
            });
        }
        let work = self.field.step()
            * self.field.ring(ring).admittance()
            * (reflected.iter().map(|x| x * x).sum::<Rat>()
                - incident.iter().map(|x| x * x).sum::<Rat>())
            / integer(4);
        let before = self.power()?;
        let (realized, remainder) = split(
            self.transient().as_ref(),
            reflected.to_vec(),
            &self.carried.storage[ring],
        );
        let split_work = self.field.step()
            * self.field.ring(ring).admittance()
            * (realized.iter().map(|x| x * x).sum::<Rat>()
                - reflected.iter().map(|x| x * x).sum::<Rat>())
            / integer(4);
        // Exact posterior defect bound; it is an execution receipt, not an input-energy supply.
        let split_bound = split_work.abs();
        let mut change = self.change()?;
        change.storage[ring] = realized.clone();
        let after = global_power(
            &self.operands,
            &change.storage,
            &change.arrivals,
            &change.states,
        )?;
        if work != -world_work
            || &after - &before != & work + &split_work
            || !self.balances.last().is_some_and(|b| b.closes())
            || !self.fields.last().is_some_and(|b| b.closes())
        {
            return Err(HnnError::Unadmitted {
                reason: "the actual exterior wave exchange closes native storage and World port work",
            });
        }
        self.storage[ring] = realized.clone();
        self.carried.storage[ring] = remainder;
        // The just-executed tick's record (a recording Word's, checked above).
        if let Some(balance) = self.balances.last_mut() {
            balance.after = after.clone();
            balance.boundary += &work;
            balance.residual += &split_work;
            balance.bound += &split_bound;
        }
        if let Some(field) = self.fields.last_mut() {
            field.after = after.clone();
            field.boundary += &work;
            field.element_split += &split_work;
            field.bound += &split_bound;
        }
        self.settled = Some(after);
        self.source_returns.push(SourceWaveReturn {
            tick,
            ring,
            incident: incident.to_vec(),
            reflected: reflected.to_vec(),
            work,
            realized,
            split: split_work,
            bound: split_bound,
        });
        self.peak_bits = self.peak_bits.max(self.state_bits());
        Ok(())
    }
}
