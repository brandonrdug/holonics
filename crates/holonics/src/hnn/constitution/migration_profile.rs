//! Opt-in exterior cost readings for the owned migration diagnostic.
//! Only operation names, indices, widths and integer elapsed nanoseconds leave.
//! This observer cannot choose a mesh, alter a value or bypass an admission.

use std::sync::OnceLock;
use std::time::Instant;

#[allow(clippy::disallowed_methods, reason = "an opt-in exterior diagnostic flag controls payload-free cost readings only, never native arithmetic or admission")]
fn enabled() -> bool {
    static ENABLED: OnceLock<bool> = OnceLock::new();
    *ENABLED.get_or_init(|| std::env::var_os("HOLONICS_MIGRATION_PROFILE").is_some())
}

pub(crate) struct Span {
    stage: &'static str,
    index: Option<usize>,
    started: Instant,
}
impl Span {
    pub(crate) fn begin(stage: &'static str, index: Option<usize>) -> Option<Self> {
        if !enabled() { return None; }
        eprintln!("migration_operation stage={stage} event=begin index={index:?}");
        Some(Self { stage, index, started: Instant::now() })
    }
    pub(crate) fn operand(&self, role: &'static str, index: usize, numerator_bits: u64, denominator_bits: u64) {
        eprintln!("migration_operation stage={} event=width index={index} role={role} numerator_bits={numerator_bits} denominator_bits={denominator_bits}", self.stage);
    }
}
impl Drop for Span {
    fn drop(&mut self) {
        eprintln!("migration_operation stage={} event=end index={:?} elapsed_ns={} outcome=scope_exit", self.stage, self.index, self.started.elapsed().as_nanos());
    }
}
