//! Host entry for the one continuing listener: the sections of
//! `listener/sections.rs` on the octet chart of `listener/octets.rs`, learned and released by the
//! host reference realization.
//!
//! `cargo run --release -p holonics --example listener -- --learn LEARN.hlsn [--learn-count N]
//! [--release RELEASE.hlsn --keys KEYS.bin [--release-count N]] [--population N]
//! [--max-release-octets N] [--reception carry|rest] [--checkpoint-dir DIR
//! --checkpoint-every 1,2,4,...] [--checkpoint-latest STATE --wall-seconds SECS]
//! [--checkpoint-in STATE --population N --learn-from N] [--arrival-context]`
//!
//! The receiving layout stays at the original single-map default unless `--arrival-context`
//! explicitly selects the paired finite-candidate layout used by the v26 MNIST comparison.
//! Teacher-forced `--read` and question-only `--release` require separate processes; release
//! frames with nonempty targets are refused before any model setup or ingestion.
//!
//! `--reception` declares what each reception's word opens on (`Reception`): `carry`, the
//! production default (the carry at `A = 0`, opening on the continuing motion), or `rest`
//! (`A = I`, every word opened at rest).

#[path = "listener/octets.rs"]
mod octets;
#[path = "listener/sections.rs"]
mod sections;

use holonics::hnn::Reference;
use holonics::hnn::reference::Reception;
use std::error::Error;

fn main() -> std::result::Result<(), Box<dyn Error>> {
    let mut args: Vec<_> = std::env::args().skip(1).collect();
    let mut port = Reference::new(4, octets::BUDGET);
    let mut reception = "carry";
    if let Some(at) = args.iter().position(|arg| arg == "--reception") {
        let value = args.get(at + 1).ok_or("--reception needs carry or rest")?;
        match value.as_str() {
            "carry" => {}
            "rest" => {
                port = port.with_reception(Reception::Rest);
                reception = "rest";
            }
            other => return Err(format!("--reception {other}: expected carry or rest").into()),
        }
        args.drain(at..at + 2);
    }
    println!("execution_backend=host_reference gpu_used=false reception={reception}");
    octets::run(
        &port,
        &args,
        |field, current, material| port.mount_with(field, current, material),
        |field, current, material, state| port.mount_continued(field, current, material, state),
    )
}
