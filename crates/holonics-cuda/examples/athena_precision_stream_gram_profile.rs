//! Matched placement measurement of the existing repaired stream consumer.
//! Select `HOLONICS_GRAM_PROFILE_BACKEND=host|cuda`; all native argv and laws
//! are unchanged. Readings contain extents and timings, never source payloads.

#[path = "../../holonics/examples/athena_precision_stream.rs"]
mod native_consumer;

use holonics::hnn::{
    HnnError,
    constitution::response::realization::{HostLocalResponseArithmetic, LocalResponseArithmetic},
};
use holonics::ratio::Rat;
use num_bigint::BigInt;
use holonics_cuda::hnn::{Card, learner::ResidentGram};
use std::time::Instant;

struct Profile<'c> {
    device: Option<ResidentGram<'c>>,
    calls: u128,
    contractions_ns: u128,
}

impl LocalResponseArithmetic for Profile<'_> {
    fn chart_norms(&mut self, blocks: &[Vec<BigInt>], gram: &[BigInt], width: usize,
        shifts: &[u32]) -> Result<Vec<BigInt>, HnnError> {
        let start=Instant::now();
        let result=match self.device.as_mut() {
            Some(device)=>device.chart_norm_batch(blocks,gram,width,shifts),
            None=>HostLocalResponseArithmetic.chart_norms(blocks,gram,width,shifts),
        };
        eprintln!("CHART_PROFILE candidates={} width={} inclusive_ns={} succeeded={} device={:?}",
            blocks.len(),width,start.elapsed().as_nanos(),result.is_ok(),
            self.device.as_ref().map(ResidentGram::last_chart_timing));
        result
    }

    fn gram(&mut self, rows: &[Vec<Rat>], metric: &[Vec<Rat>]) -> Result<Rat, HnnError> {
        let input_bits = rows
            .iter()
            .flatten()
            .chain(metric.iter().flatten())
            .map(|x| x.numer().bits().max(x.denom().bits()))
            .max()
            .unwrap_or(0);
        let start = Instant::now();
        let result = match self.device.as_mut() {
            Some(device) => device.gram(rows, metric),
            None => HostLocalResponseArithmetic.gram(rows, metric),
        };
        let elapsed = start.elapsed().as_nanos();
        self.calls += 1;
        self.contractions_ns += elapsed;
        eprintln!(
            "GRAM_PROFILE call={} backend={} rows={} dimension={} max_input_integer_bits={} inclusive_ns={} succeeded={} device={:?}",
            self.calls,
            if self.device.is_some() {
                "cuda"
            } else {
                "host"
            },
            rows.len(),
            metric.len(),
            input_bits,
            elapsed,
            result.is_ok(),
            self.device.as_ref().map(ResidentGram::last_timing)
        );
        result
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let total = Instant::now();
    let backend = std::env::var("HOLONICS_GRAM_PROFILE_BACKEND")?;
    if !matches!(backend.as_str(), "host" | "cuda") {
        return Err("HOLONICS_GRAM_PROFILE_BACKEND must be host or cuda".into());
    }
    let setup = Instant::now();
    let card = if backend == "cuda" {
        Some(Card::open(0)?)
    } else {
        None
    };
    let setup_ns = setup.elapsed().as_nanos();
    eprintln!(
        "GRAM_PROFILE_BEGIN backend={backend} setup_ns={setup_ns} census={:?}",
        card.as_ref().map(Card::census)
    );
    let mut profile = Profile {
        device: card.as_ref().map(ResidentGram::new),
        calls: 0,
        contractions_ns: 0,
    };
    let result = native_consumer::run_with_arithmetic(&mut profile);
    let calls = profile.calls;
    let contractions_ns = profile.contractions_ns;
    let launches = profile
        .device
        .as_ref()
        .map_or(0, ResidentGram::total_launches);
    let teardown = Instant::now();
    drop(profile);
    drop(card);
    let teardown_ns = teardown.elapsed().as_nanos();
    eprintln!(
        "GRAM_PROFILE_END backend={backend} calls={calls} contractions_inclusive_ns={contractions_ns} device_launches={launches} setup_ns={setup_ns} teardown_ns={teardown_ns} whole_ns={} succeeded={}",
        total.elapsed().as_nanos(),
        result.is_ok()
    );
    result
}
