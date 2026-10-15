//! Same continuing source/return/local-publication consumer, with prepared Gram
//! and chart-certificate arithmetic placed on the card. Native precision selection,
//! the selected full residual check, and material publication keep their owners.
//! No separate learner, authored predictor, or recorded-packet replay lives here.

#[path = "../../holonics/examples/athena_precision_stream.rs"]
mod native_consumer;

use holonics_cuda::hnn::{Card, learner::ResidentGram};
use std::time::Instant;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let start = Instant::now();
    let card = Card::open(0)?;
    eprintln!(
        "learner_realization scope=prepared_local_gram_and_chart_certificates census={:?}",
        card.census()
    );
    let mut arithmetic = ResidentGram::new(&card);
    let result = native_consumer::run_with_arithmetic(&mut arithmetic);
    eprintln!(
        "learner_realization whole_ns={} device_launches={} last_contraction={:?} last_chart_certificates={:?} host_laws=preparation_rate_priors_factors_precision_selection_selected_residual_admission_publication",
        start.elapsed().as_nanos(),
        arithmetic.total_launches(),
        arithmetic.last_timing(),
        arithmetic.last_chart_timing()
    );
    result
}
