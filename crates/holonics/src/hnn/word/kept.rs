//! [definition; agent-inferred, October 12; the held comparison's live-columns record §5, pin 2b]
//! **A Word's per-tick record, kept whole or folded.**
//!
//! A recording Word keeps every tick's record, for the readers that read its passage backwards (the
//! reverse sweep and its consumers). A live Word, opened for a consumer that reads its comparison in
//! the live tick ([`super::variation::gain::HeldRun`]), keeps none: each record is folded into its
//! running reading as the tick finishes. The count is kept; so is what the reading of the whole passage
//! needs: the first tick's opening terms, the last tick's closing terms and phase, and the sums of the
//! additive terms (a balance's work, a resonator's pump and port). Memory does not grow with the ticks.
//! A reader of an individual earlier tick finds none ([`Kept::get`] and [`Kept::whole`] refuse).

use crate::hnn::HnnError;

/// [definition] **How one tick's record folds into the reading of the ticks before it**: additive terms
/// sum, opening terms stay the first tick's, and closing terms and phases become the last tick's.
pub trait Folds: Clone {
    fn fold(&mut self, next: &Self);
}

/// [definition] **A per-tick record kept whole or folded** (module header).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Kept<T> {
    /// Every tick's record, in order: a recording Word.
    Whole(Vec<T>),
    /// The count and the fold of every record: a live Word.
    Folded { count: usize, fold: Option<T> },
}

impl<T> Default for Kept<T> {
    fn default() -> Self {
        Kept::Whole(Vec::new())
    }
}

impl<T: Folds> Kept<T> {
    /// An empty folded record.
    pub fn folded() -> Self {
        Kept::Folded {
            count: 0,
            fold: None,
        }
    }

    /// Record one tick: kept, or folded into the running reading.
    pub fn push(&mut self, record: T) {
        match self {
            Kept::Whole(records) => records.push(record),
            Kept::Folded { count, fold } => {
                *count += 1;
                match fold {
                    Some(reading) => reading.fold(&record),
                    None => *fold = Some(record),
                }
            }
        }
    }

    /// The ticks recorded.
    pub fn len(&self) -> usize {
        match self {
            Kept::Whole(records) => records.len(),
            Kept::Folded { count, .. } => *count,
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The records held in memory: every tick's when whole; at most the one running reading when
    /// folded, however many ticks have passed.
    pub fn stored(&self) -> usize {
        match self {
            Kept::Whole(records) => records.len(),
            Kept::Folded { fold, .. } => usize::from(fold.is_some()),
        }
    }

    /// Whether every tick's record is kept.
    pub fn is_whole(&self) -> bool {
        matches!(self, Kept::Whole(_))
    }

    /// The last tick's record, kept whole; folded, the running reading, whose closing terms and phases
    /// are the last tick's.
    pub fn last(&self) -> Option<&T> {
        match self {
            Kept::Whole(records) => records.last(),
            Kept::Folded { fold, .. } => fold.as_ref(),
        }
    }

    /// The last tick's record to complete, as [`Self::last`].
    pub fn last_mut(&mut self) -> Option<&mut T> {
        match self {
            Kept::Whole(records) => records.last_mut(),
            Kept::Folded { fold, .. } => fold.as_mut(),
        }
    }

    /// Tick `t`'s record, kept whole; folded, none (an earlier tick is not kept).
    pub fn get(&self, t: usize) -> Option<&T> {
        match self {
            Kept::Whole(records) => records.get(t),
            Kept::Folded { .. } => None,
        }
    }

    /// Every tick's record, kept whole; folded, none.
    pub fn as_slice(&self) -> &[T] {
        match self {
            Kept::Whole(records) => records,
            Kept::Folded { .. } => &[],
        }
    }

    /// Every tick's record to change, kept whole; folded, none.
    pub fn as_mut_slice(&mut self) -> &mut [T] {
        match self {
            Kept::Whole(records) => records,
            Kept::Folded { .. } => &mut [],
        }
    }

    /// Every tick's record, refused when folded.
    pub fn whole(&self) -> Result<&[T], HnnError> {
        match self {
            Kept::Whole(records) => Ok(records),
            Kept::Folded { .. } => Err(HnnError::Unadmitted {
                reason: "a live Word keeps no per-tick record; a reader of an earlier tick refuses",
            }),
        }
    }

    /// The reading of every tick: the fold of the whole record, or the running fold. `None` with no
    /// tick.
    pub fn reading(&self) -> Option<T> {
        match self {
            Kept::Whole(records) => {
                let mut records = records.iter();
                let mut reading = records.next()?.clone();
                for record in records {
                    reading.fold(record);
                }
                Some(reading)
            }
            Kept::Folded { fold, .. } => fold.clone(),
        }
    }

    /// The records a release reports: every tick's when whole, the one folded reading when folded.
    pub fn released(&self) -> Vec<T> {
        match self {
            Kept::Whole(records) => records.clone(),
            Kept::Folded { fold, .. } => fold.iter().cloned().collect(),
        }
    }

    /// The records a reader of the passage's balances reads: every tick's when whole, the one folded
    /// reading when folded.
    pub fn view(&self) -> &[T] {
        match self {
            Kept::Whole(records) => records,
            Kept::Folded { fold, .. } => fold.as_slice(),
        }
    }
}

/// A tick's passage folds to the last tick's: its record is read only at its own tick.
impl Folds for super::Passage {
    fn fold(&mut self, next: &Self) {
        *self = next.clone();
    }
}

/// A tick's break receipts fold to the last tick's.
impl Folds for Vec<Option<crate::hnn::contact::BreakReceipt>> {
    fn fold(&mut self, next: &Self) {
        *self = next.clone();
    }
}

/// A tick's balance: the work terms sum, `before` stays the first tick's and `after` becomes the last
/// tick's. The identity [`crate::hnn::propagation::TickBalance::closes`] telescopes, and the residual's
/// bound sums, so the fold of closing ticks closes.
impl Folds for crate::hnn::propagation::TickBalance {
    fn fold(&mut self, next: &Self) {
        self.after = next.after.clone();
        self.dissipation += &next.dissipation;
        self.resist += &next.resist;
        self.contrast += &next.contrast;
        self.loaded_port += &next.loaded_port;
        self.loaded_split += &next.loaded_split;
        self.boundary += &next.boundary;
        self.residual += &next.residual;
        self.bound += &next.bound;
    }
}

/// A tick's field balance: the work and defect terms and their bounds sum, the opening powers stay the
/// first tick's and the closing powers become the last tick's ([`super::FieldBalance::closes`]
/// telescopes).
impl Folds for super::FieldBalance {
    fn fold(&mut self, next: &Self) {
        self.after = next.after.clone();
        self.resonator_after = next.resonator_after.clone();
        for (sum, term) in [
            (&mut self.dissipation, &next.dissipation),
            (&mut self.resist, &next.resist),
            (&mut self.contrast, &next.contrast),
            (&mut self.junction, &next.junction),
            (&mut self.element_chart, &next.element_chart),
            (&mut self.element_split, &next.element_split),
            (&mut self.transit_chart, &next.transit_chart),
            (&mut self.transit_split, &next.transit_split),
            (&mut self.pump, &next.pump),
            (&mut self.port, &next.port),
            (&mut self.resonator_dissipation, &next.resonator_dissipation),
            (&mut self.resonator_integration, &next.resonator_integration),
            (&mut self.resonator_chart, &next.resonator_chart),
            (&mut self.resonator_split, &next.resonator_split),
            (&mut self.loaded_port, &next.loaded_port),
            (&mut self.loaded_split, &next.loaded_split),
            (&mut self.boundary, &next.boundary),
            (&mut self.interconnection, &next.interconnection),
            (&mut self.bound, &next.bound),
            (&mut self.resonator_bound, &next.resonator_bound),
        ] {
            *sum += term;
        }
    }
}

/// A resonator's tick: its work terms and bounds sum, `before` stays the first tick's, and its state,
/// rate, phase, drive and output become the last tick's (what the next opening and the release read).
impl Folds for crate::hnn::ring::ResonatorStep {
    fn fold(&mut self, next: &Self) {
        let before = self.before.clone();
        let sums = [
            &self.pump + &next.pump,
            &self.port + &next.port,
            &self.dissipation + &next.dissipation,
            &self.integration + &next.integration,
            &self.chart + &next.chart,
            &self.split + &next.split,
            &self.chart_bound + &next.chart_bound,
            &self.split_bound + &next.split_bound,
            &self.bound + &next.bound,
        ];
        *self = next.clone();
        self.before = before;
        let [pump, port, dissipation, integration, chart, split, chart_bound, split_bound, bound] =
            sums;
        self.pump = pump;
        self.port = port;
        self.dissipation = dissipation;
        self.integration = integration;
        self.chart = chart;
        self.split = split;
        self.chart_bound = chart_bound;
        self.split_bound = split_bound;
        self.bound = bound;
    }
}

impl Kept<super::FieldBalance> {
    /// **Every tick's field balance closes**: each recorded tick's, or, for a live Word, the fold of
    /// ticks each of which closed as it executed ([`super::Word::without_record`] refuses a tick that
    /// does not). With no tick, vacuously.
    pub fn closes(&self) -> bool {
        match self {
            Kept::Whole(ticks) => ticks.iter().all(super::FieldBalance::closes),
            Kept::Folded { fold, .. } => fold.as_ref().is_none_or(super::FieldBalance::closes),
        }
    }
}
