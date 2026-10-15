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
        if !enabled() && !(response_enabled() && ["response.", "normal.", "prepare.", "compare.", "compose.", "publication.", "capture."].iter().any(|prefix| stage.starts_with(prefix))) { return None; }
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


#[allow(clippy::disallowed_methods, reason = "opt-in exterior width/timing observer only; it never selects arithmetic or admission")]
fn response_enabled() -> bool {
    static ENABLED: OnceLock<bool> = OnceLock::new();
    *ENABLED.get_or_init(|| std::env::var_os("HOLONICS_RESPONSE_PROFILE").is_some())
}

impl Span {
    /// Metadata only: no clone, arithmetic, normalization, stringified value or execution.
    #[allow(dead_code, reason = "the shared observer is also compiled by the checkpoint example, which uses timing but not native operand width access")]
    pub(crate) fn rats<'a>(stage: &'static str, role: &'static str,
        values: impl IntoIterator<Item = &'a super::Rat>) {
        if !enabled() && !response_enabled() { return; }
        let (mut count, mut zero, mut numerator_bits, mut denominator_bits, mut odd_denominator_bits) = (0usize,0usize,0u64,0u64,0u64);
        for value in values {
            count += 1;
            let n = value.numer().bits();
            let d = value.denom().bits();
            zero += usize::from(n == 0);
            numerator_bits = numerator_bits.max(n);
            denominator_bits = denominator_bits.max(d);
            odd_denominator_bits = odd_denominator_bits.max(d.saturating_sub(value.denom().trailing_zeros().unwrap_or(0)));
        }
        eprintln!("migration_operation stage={stage} event=width role={role} count={count} zero={zero} numerator_bits={numerator_bits} denominator_bits={denominator_bits} odd_denominator_bits={odd_denominator_bits}");
    }

    #[allow(dead_code, reason = "the shared observer is also compiled by the checkpoint example, which uses timing but not native operand width access")]
    pub(crate) fn integers<'a>(stage: &'static str, role: &'static str,
        values: impl IntoIterator<Item = &'a num_bigint::BigInt>, exponent: u32) {
        if !enabled() && !response_enabled() { return; }
        let (mut count, mut numerator_bits) = (0usize,0u64);
        for value in values { count += 1; numerator_bits = numerator_bits.max(value.bits()); }
        eprintln!("migration_operation stage={stage} event=width role={role} count={count} numerator_bits={numerator_bits} decoder_exponent={exponent}");
    }
}
