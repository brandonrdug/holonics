//! The same recorded publication guards, retained until every disjoint member is prepared.
//! No member is a cloned Resident, another issuer or a replayed occurrence.

use super::super::ingress::RecordedSourceBinding;
use super::publication::PreparedReceptionPublication;
use super::*;
use crate::hnn::word::variation::HeldContactVariation;

#[must_use = "all cohort publications must prepare before any member commits"]
pub(crate) struct PreparedRecordedReceptionPublication<'r> {
    common: PreparedReceptionPublication<'r>,
    recording: crate::hnn::word::RecordingCarry,
    source: RecordedSourceBinding,
}

impl<'r> PreparedRecordedReceptionPublication<'r> {
    pub(super) fn new(
        common: PreparedReceptionPublication<'r>,
        recording: crate::hnn::word::RecordingCarry,
        source: RecordedSourceBinding,
    ) -> Self {
        Self {
            common,
            recording,
            source,
        }
    }
    /// The all-before-any caller reaches this only after every fallible preparation.
    /// No backend callback or numerical check occurs between member writes.
    pub(crate) fn commit(self) {
        self.common.commit_recorded(self.recording, self.source);
    }
}

impl Resident {
    pub(crate) fn prepare_recorded_cohort_publication(
        &mut self,
        point: HolonState<ReceptionCarry>,
        charts: Charts,
        chart: &Encoded,
        recording: crate::hnn::word::RecordingCarry,
        variation: HeldContactVariation,
        source: crate::hnn::word::continuation::RecordedSourceOperand,
    ) -> Result<PreparedRecordedReceptionPublication<'_>, HnnError> {
        self.prepare_recorded_reception_on(
            None,
            point,
            Some(charts),
            None,
            chart,
            recording,
            Some(variation),
            source,
            false,
        )
    }
}
