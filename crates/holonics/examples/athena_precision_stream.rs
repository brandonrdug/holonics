//! Actual byte streams through the same native joint Word, source emission, independent actual
//! return and whole-comparison certified precision deposition. The codec is a byte's eight bits, not semantic labels.
//! This is a bounded measurement consumer, not a useful-language or future cross-pair claim.

use holonics::compression::landmark::context::{BaseMeasure, StopPrior};
use holonics::geometry::{RatVec3, screw::ScrewGenerator};
use holonics::hnn::constitution::FactorGradient;
use holonics::hnn::constitution::coarsening::{
    ReceivingPrecisionActionFamily, ReceivingPrecisionCell, ReceivingPrecisionFamily,
    ReceivingPrecisionScanBudget,
};
use holonics::hnn::constitution::{Lattice, Locus, gamma_length};
use holonics::hnn::encoding::{BoundaryIncidence, DrivenEntrance};
use holonics::hnn::field::{
    ConstitutionRead, ContactDeclaration, CribDeclaration, ReceiverDeclaration,
};
use holonics::hnn::port::{ExecutionPort, Handle, MomentId, PendingId};
use holonics::hnn::receiving::ReceivingPhases;
use holonics::hnn::reference::{JointEmissionAcknowledgement, Reference, Resident};
use holonics::hnn::{
    Constitution, Current, Encoded, Field, FieldDeclaration, HnnError, RingDeclaration,
};
use holonics::ratio::{Rat, integer, rat};
use num_traits::{Signed, Zero};
use std::{env, fs, time::Instant};

fn field() -> Field {
    let ring = |lock| RingDeclaration {
        period: 2,
        screw: ScrewGenerator::new(RatVec3::from_i64(0, 0, 1), RatVec3::zero()),
        placements: (0..2)
            .map(|node| FieldDeclaration::quarter_turn(node, 2))
            .collect(),
        lock,
        reflector: vec![0, 1],
        admittance: integer(2),
        initial: 0,
    };
    Field::declare(
        FieldDeclaration {
            rings: vec![ring(vec![0, 1]), ring(vec![])],
            contacts: vec![ContactDeclaration {
                from: 0,
                to: 1,
                channel: vec![(0, 0), (1, 1)],
                admittance: integer(2),
                exponent: integer(0),
            }],
            loops: vec![],
            sources: vec![0],
            offsets: vec![1],
            alphabet: 2,
            step: integer(1),
            exponent_grain: 1,
            receivers: vec![ReceiverDeclaration {
                ring: 1,
                aperture: 4,
                tolerance: rat(1, 16),
                depth: 2,
                prior: StopPrior::half(),
                mass: 1,
                base: BaseMeasure::Even,
                receiving_prior: 0,
            }],
            crib: CribDeclaration {
                window: 16,
                offset: 1,
            },
            population: 1 << 16,
            lattice: Default::default(),
        }
        .by_lattice_rule(),
    )
    .expect("the measured native bit boundary")
}

fn bits(bytes: &[u8]) -> Vec<usize> {
    bytes
        .iter()
        .flat_map(|byte| {
            (0..u8::BITS)
                .rev()
                .map(move |bit| usize::from((byte >> bit) & 1))
        })
        .collect()
}

fn packet(field: &Field, entrance: &DrivenEntrance, values: &[usize]) -> Encoded {
    entrance
        .admit(field, &[values.to_vec()])
        .expect("a bit in its actual chart")
        .remove(0)
}

fn close(reference: &Reference, resident: &mut Resident) -> Result<(), HnnError> {
    let family = resident.admitted().to_vec();
    reference.close_aeon(resident, &family)?;
    Ok(())
}

fn enter_with(
    reference: &Reference,
    resident: &mut Resident,
    mut moment: Option<MomentId>,
    input: &Encoded,
) -> Result<MomentId, HnnError> {
    let mut at = 0;
    while at < input.len() {
        let (id, receipt) =
            reference.ingest(resident, moment.as_ref(), &input.part(at..input.len())?)?;
        at += receipt.forward.cells;
        moment = Some(id);
        if receipt.forward.carry_out {
            close(reference, resident)?;
        }
    }
    moment.ok_or(HnnError::Unadmitted {
        reason: "a byte stream has a nonempty actual source",
    })
}

fn finish_emission(
    reference: &Reference,
    resident: &mut Resident,
    entrance: &DrivenEntrance,
    pending: PendingId,
    mut receipt: JointEmissionAcknowledgement,
) -> Result<(), HnnError> {
    loop {
        if let Some(error) = receipt.refusal.take() {
            return Err(error);
        }
        if receipt
            .arrival
            .as_ref()
            .is_some_and(|r| r.forward.carry_out)
        {
            close(reference, resident)?;
        }
        if receipt.complete() {
            return Ok(());
        }
        receipt = reference.resume_joint_emission(resident, pending, entrance)?;
    }
}

fn actual_return(
    reference: &Reference,
    resident: &mut Resident,
    pending: PendingId,
    actual: &Encoded,
) -> Result<(), HnnError> {
    loop {
        let mut receipt = reference.return_section(resident, pending, actual)?;
        if let Some(error) = receipt.refusal.take() {
            return Err(error);
        }
        if receipt
            .arrival
            .as_ref()
            .is_some_and(|r| r.forward.carry_out)
        {
            close(reference, resident)?;
        }
        if receipt.complete() {
            return Ok(());
        }
    }
}

// An exterior control over actual source fragments. It observes the native decomposition;
// no gradient, material factor or source count is altered to manufacture a contrast.
fn pair_control(
    reference: &Reference,
    field: &Field,
    theta: &Constitution,
    entrance: &DrivenEntrance,
    source: &[u8],
    offsets: [usize; 2],
    width: usize,
) -> Result<(), Box<dyn std::error::Error>> {
    let phases = ReceivingPhases::declare(
        field,
        theta,
        &Current::at_rest(field),
        &field.receivers()[0],
    )?;
    let mut arms = Vec::new();
    for offset in offsets {
        let end = offset.checked_add(width).ok_or("control extent overflow")?;
        let actual = source
            .get(offset..end)
            .ok_or("control outside actual source")?;
        let mut resident = reference.mount_with(field, &Current::at_rest(field), theta.clone())?;
        let moment = enter_with(
            reference,
            &mut resident,
            None,
            &packet(field, entrance, &bits(actual)),
        )?;
        let pending = reference.refine(&mut resident, &moment, &phases)?.0;
        let family = reference.prepare_joint_stream_section(&resident, pending, entrance)?;
        arms.push((resident, moment, family));
    }
    let (left, left_id, left_family) = &arms[0];
    let (right, right_id, right_family) = &arms[1];
    let left_source = left.moment(left_id).ok_or("control source lost")?;
    let right_source = right.moment(right_id).ok_or("control source lost")?;
    let period = usize::try_from(field.ring(0).period())?;
    let counts_equal = (0..period).all(|phase| {
        left_source.phase_counts(0, phase).ok() == right_source.phase_counts(0, phase).ok()
    });
    let pair_counts_equal = (0..period).all(|phase| {
        left_source.offset_counts(0, 1, phase).ok() == right_source.offset_counts(0, 1, phase).ok()
    });
    let (left_marginal, left_pair) = left_source.open_parts(field, theta, left.current(), 0)?;
    let (right_marginal, right_pair) = right_source.open_parts(field, theta, right.current(), 0)?;
    let different_responses = left_family
        .family()
        .responses()
        .iter()
        .zip(right_family.family().responses())
        .filter(|(a, b)| a.faces != b.faces)
        .count();
    println!(
        "actual_pair_control source_offsets={offsets:?} source_bytes={width} phase_counts_equal={counts_equal} pair_counts_equal={pair_counts_equal} current_equal={} address_equal={} marginal_opening_equal={} pair_opening_equal={} whole_responses_different={different_responses} left_support={:?} right_support={:?} left_emitted={:?} right_emitted={:?}",
        left.current() == right.current(),
        left.address() == right.address(),
        left_marginal == right_marginal,
        left_pair == right_pair,
        left_family.family().support(),
        right_family.family().support(),
        left_family.family().emitted(),
        right_family.family().emitted(),
    );
    println!("actual_pair_opening left={left_pair:?} right={right_pair:?}");
    Ok(())
}

#[allow(
    clippy::disallowed_methods,
    reason = "the exterior byte consumer saves its measured output; no file operation enters a native law"
)]
fn keep_reading(
    path: Option<&str>,
    bytes: &[u8],
    residue: &[usize],
    separated: &[(usize, Vec<usize>)],
    held: usize,
) -> Result<(), Box<dyn std::error::Error>> {
    if let Some(path) = path {
        fs::write(
            path,
            format!(
                "actual raw bytes {bytes:02x?}\nunresolved bits {residue:?}\nseparated bit fragments {separated:?}\nheld regions {held}\n"
            ),
        )?;
    }
    Ok(())
}

#[allow(
    clippy::disallowed_methods,
    reason = "the exterior byte consumer admits files at its boundary; the native source/deposition laws receive typed cells only"
)]
fn run() -> Result<(), Box<dyn std::error::Error>> {
    let args = env::args().skip(1).collect::<Vec<_>>();
    if args.len() < 3 {
        return Err("usage: athena_precision_stream SOURCE SEED_BYTES ACTUAL_SECTIONS [--withhold] [--private-input] [--pair-control LEFT_OFFSET RIGHT_OFFSET BYTES] [--append-source SOURCE SEED_BYTES ACTUAL_SECTIONS] [--warm-parity]".into());
    }
    let seed_bytes = args[1].parse::<usize>()?;
    let sections = args[2].parse::<usize>()?;
    let withhold = args.iter().any(|s| s == "--withhold");
    let private = args.iter().any(|s| s == "--private-input");
    let output = args
        .iter()
        .position(|s| s == "--output-reading")
        .map(|at| {
            args.get(at + 1)
                .map(String::as_str)
                .ok_or("missing output path")
        })
        .transpose()?;
    let unit_upper = args
        .iter()
        .position(|s| s == "--unit-upper-ns")
        .map(|at| -> Result<u128, Box<dyn std::error::Error>> {
            Ok(args
                .get(at + 1)
                .ok_or("missing measured unit upper")?
                .parse::<u128>()?)
        })
        .transpose()?;
    let control = args
        .iter()
        .position(|s| s == "--pair-control")
        .map(|at| {
            if private {
                return Err("the readable pair control requires a public source".into());
            }
            let value = |n: usize| {
                args.get(at + n)
                    .ok_or("missing pair control extent")?
                    .parse::<usize>()
                    .map_err(Box::<dyn std::error::Error>::from)
            };
            Ok::<_, Box<dyn std::error::Error>>(([value(1)?, value(2)?], value(3)?))
        })
        .transpose()?;
    let bytes = fs::read(&args[0])?;
    let field = field();
    let reference = Reference::new(8, u64::MAX);
    let theta = Constitution::initial(&field, 1 << 40)?;
    let entrance = DrivenEntrance::found(&field, 0, BoundaryIncidence::declared(vec![0, 1])?)?;
    let phases = ReceivingPhases::declare(
        &field,
        &theta,
        &Current::at_rest(&field),
        &field.receivers()[0],
    )?;
    let mut streams = vec![(bytes.clone(), seed_bytes, sections)];
    for at in args
        .iter()
        .enumerate()
        .filter_map(|(at, flag)| (flag == "--append-source").then_some(at))
    {
        let path = args.get(at + 1).ok_or("missing appended source")?;
        let seed = args
            .get(at + 2)
            .ok_or("missing appended seed")?
            .parse::<usize>()?;
        let sections = args
            .get(at + 3)
            .ok_or("missing appended section count")?
            .parse::<usize>()?;
        streams.push((fs::read(path)?, seed, sections));
    }
    let mut resident = reference.mount_with(&field, &Current::at_rest(&field), theta)?;
    let mut moment = None;
    let mut complete_sections = 0;
    let mut entered_seed_bits = 0;
    let initial_pair = resident
        .constitution()
        .pair_port(0, 1)
        .ok_or("missing pair material")?
        .clone();
    let mut decoded = Vec::<u8>::new();
    let mut residue = Vec::<usize>::new();
    let mut separated_residues = Vec::<(usize, Vec<usize>)>::new();
    let mut reached_pair_sections = 0usize;
    let mut released = 0usize;
    let mut held = 0usize;
    for (stream, (bytes, seed_bytes, sections)) in streams.iter().enumerate() {
        let source = bits(bytes);
        let seed = seed_bytes
            .checked_mul(u8::BITS as usize)
            .ok_or("source extent overflow")?;
        let end = sections
            .checked_mul(phases.aperture())
            .and_then(|n| seed.checked_add(n))
            .ok_or("workload extent overflow")?;
        if seed == 0 || end > source.len() {
            return Err("the declared workload exceeds the actual source".into());
        }
        let seed_start = Instant::now();
        moment = Some(enter_with(
            &reference,
            &mut resident,
            moment,
            &packet(&field, &entrance, &source[..seed]),
        )?);
        entered_seed_bits += seed;
        println!(
            "stream={} source_bytes={} seed_bits={} seed_ns={} sections={} native_family_responses=17 family_reads_per_section=2 publication={}",
            stream + 1,
            bytes.len(),
            seed,
            seed_start.elapsed().as_nanos(),
            sections,
            if withhold { "withheld" } else { "native" }
        );
        // Independent source products do not turn a leftover half-byte into a whole byte.
        if !residue.is_empty() {
            separated_residues.push((complete_sections, std::mem::take(&mut residue)));
        }
        let moment = moment.as_ref().ok_or("source lost")?;
        for actual_values in source[seed..end].chunks(phases.aperture()) {
            let start = Instant::now();
            let pending = reference.refine(&mut resident, moment, &phases)?.0;
            let prepared = reference.prepare_joint_stream_section(&resident, pending, &entrance)?;
            let (precision, _) = precision_family(&reference, &resident, &field, pending, &phases);
            let support = prepared.family().support().len();
            let generated = prepared.family().emitted().map(<[usize]>::to_vec);
            let commit = reference.commit_joint_section(&mut resident, prepared, &entrance)?;
            if let Some(receipt) = commit.emission {
                finish_emission(&reference, &mut resident, &entrance, pending, receipt)?;
                released += 1;
                residue.extend(generated.ok_or("emission has no complete native word")?);
                while residue.len() >= u8::BITS as usize {
                    let byte = residue[..u8::BITS as usize]
                        .iter()
                        .fold(0u8, |value, &bit| (value << 1) | bit as u8);
                    decoded.push(byte);
                    residue.drain(..u8::BITS as usize);
                }
            } else {
                held += 1;
                // A held gap breaks adjacency; never join glyphs across an unproduced region.
                if !residue.is_empty() {
                    separated_residues.push((complete_sections, std::mem::take(&mut residue)));
                }
            }
            let actual = packet(&field, &entrance, actual_values);
            actual_return(&reference, &mut resident, pending, &actual)?;
            if withhold {
                // Withhold before comparison: no Arrived teaching path is left for a later close.
                reference.discard(&mut resident, Handle::Pending(pending))?;
            } else {
                let material = resident.constitution().clone();
                let had_codec = material.receiving_precision_mesh(phases.ring()).is_some();
                let (staged, comparison) = reference.compare(&mut resident, pending, &actual)?;
                let reached_pair = comparison.deposit.factors().iter().any(|step| {
                    matches!(&step.gradient, FactorGradient::PairPort {outputs,current,earlier,..}
                        if outputs.iter().chain(current).chain(earlier).flatten().any(|x|!x.is_zero()))
                });
                reached_pair_sections += usize::from(reached_pair);
                let source_before = resident.moment(moment).ok_or("source lost")?.clone();
                let current_before = resident.current().clone();
                let carry_before = resident.carried().cloned();
                let handles_before = reference.read(&resident)?;
                let state_before = format!("{resident:?}");
                let returned = reference.deposit_with_receiving_precision(
                    &mut resident,
                    staged,
                    &comparison,
                    &precision,
                )?;
                if let Some(publication) = returned.publication.as_ref() {
                    let selected = &returned.action.candidates[returned
                        .action
                        .selected
                        .ok_or("publication has no selected full endpoint")?];
                    let tree_steps = comparison
                        .deposit
                        .landmarks()
                        .iter()
                        .filter(|s| s.ring == phases.ring())
                        .count() as u64;
                    let population_steps = u64::try_from(comparison.deposit.receiving().len())?;
                    assert_eq!(
                        resident
                            .constitution()
                            .landmarks(phases.ring())
                            .unwrap()
                            .passed(),
                        material.landmarks(phases.ring()).unwrap().passed() + tree_steps
                    );
                    assert_eq!(
                        resident
                            .constitution()
                            .population(phases.ring())
                            .unwrap()
                            .cells(),
                        material.population(phases.ring()).unwrap().cells() + population_steps
                    );
                    println!(
                        "full_publication unit={} selected={:?} had_codec={} landmarks={} tree_passed={}->{} population_cells={}->{} pair_reached={} pair_moved={} retained_bits={} material_bits={} loci={:?}",
                        complete_sections + 1,
                        selected.cell,
                        had_codec,
                        publication.deposit.landmarks,
                        material.landmarks(phases.ring()).unwrap().passed(),
                        resident
                            .constitution()
                            .landmarks(phases.ring())
                            .unwrap()
                            .passed(),
                        material.population(phases.ring()).unwrap().cells(),
                        resident
                            .constitution()
                            .population(phases.ring())
                            .unwrap()
                            .cells(),
                        reached_pair,
                        material.pair_port(0, 1) != resident.constitution().pair_port(0, 1),
                        resident.state_bits(),
                        resident.constitution().exact_bits(),
                        publication.deposit.loci
                    );
                } else {
                    assert_eq!(format!("{resident:?}"), state_before);
                    assert_eq!(reference.read(&resident)?, handles_before);
                    println!(
                        "full_hold unit={} had_codec={} reason={:?} staged_preserved=true source_ACK_preserved=true",
                        complete_sections + 1,
                        had_codec,
                        returned.action.hold
                    );
                    keep_reading(output, &decoded, &residue, &separated_residues, held)?;
                    // A fixed measurement stops at actual Hold rather than pretending later
                    // source intake was trained or discarding its preserved comparison.
                    return Err(format!(
                        "incomplete: full comparison held at unit {} with {:?}",
                        complete_sections + 1,
                        returned.action.hold
                    )
                    .into());
                }
                assert_eq!(resident.current(), &current_before);
                assert_eq!(resident.moment(moment), Some(&source_before));
                assert_eq!(resident.carried(), carry_before.as_ref());
            }
            let elapsed_ns = start.elapsed().as_nanos();
            println!(
                "unit={} support={} released={} held={} elapsed_ns={} source_cells={} source_pairs={} commit={}",
                complete_sections + 1,
                support,
                released,
                held,
                elapsed_ns,
                resident.moment(moment).ok_or("source lost")?.cells(),
                resident
                    .moment(moment)
                    .ok_or("source lost")?
                    .pair_population(0, 1)?,
                resident.constitution().commit()
            );
            complete_sections += 1;
            if unit_upper.is_some_and(|upper| elapsed_ns > upper) {
                keep_reading(output, &decoded, &residue, &separated_residues, held)?;
                return Err(format!("incomplete: unit {complete_sections} measured {elapsed_ns} ns exceeds fixed per-unit projection {} ns", unit_upper.unwrap()).into());
            }
        }
    }
    let pair_changed = resident
        .constitution()
        .pair_port(0, 1)
        .ok_or("pair material lost")?
        != &initial_pair;
    println!(
        "source_streams={} entered_seed_bits={} complete_source_sections={} observed_pair_covectors={} pair_material_changed={} generated_bytes={} unresolved_bits={}",
        streams.len(),
        entered_seed_bits,
        complete_sections,
        reached_pair_sections,
        pair_changed,
        decoded.len(),
        residue.len()
    );
    keep_reading(output, &decoded, &residue, &separated_residues, held)?;
    if private {
        println!("private generated reading omitted from public stdout");
    } else {
        println!(
            "actual generated raw bytes {:02x?}; unresolved bit residue {:?}; residues before held regions {:?}",
            decoded, residue, separated_residues
        );
        if held > 0 {
            println!("held source regions remain unglued; no whole UTF8 reading issued");
        } else {
            match std::str::from_utf8(&decoded) {
                Ok(text) => println!("actual UTF8 reading {text:?}"),
                Err(error) => println!(
                    "UTF8 unresolved at byte {}; complete raw bytes retained",
                    error.valid_up_to()
                ),
            }
        }
    }
    if args.iter().any(|s| s == "--warm-parity") {
        let mut fork = resident.fork()?;
        let fork_moment = fork.moments().next().ok_or("fork lost source")?;
        let live_moment = moment.as_ref().ok_or("source lost")?;
        let live_pending = reference.refine(&mut resident, live_moment, &phases)?.0;
        let fork_pending = reference.refine(&mut fork, &fork_moment, &phases)?.0;
        let live_family =
            reference.prepare_joint_stream_section(&resident, live_pending, &entrance)?;
        let fork_family = reference.prepare_joint_stream_section(&fork, fork_pending, &entrance)?;
        if live_family.family() != fork_family.family()
            || resident.current() != fork.current()
            || resident.constitution() != fork.constitution()
            || resident.moment(live_moment) != fork.moment(&fork_moment)
        {
            return Err("complete warm native source/current/material/family parity failed".into());
        }
        reference.discard(&mut resident, Handle::Pending(live_pending))?;
        reference.discard(&mut fork, Handle::Pending(fork_pending))?;
        println!("complete_warm_native_source_current_material_family_parity=PASS");
    }
    if let Some((offsets, width)) = control {
        pair_control(
            &reference,
            &field,
            resident.constitution(),
            &entrance,
            &bytes,
            offsets,
            width,
        )?;
    }
    Ok(())
}

fn precision_family(
    reference: &Reference,
    resident: &Resident,
    field: &Field,
    pending: PendingId,
    phases: &ReceivingPhases,
) -> (ReceivingPrecisionActionFamily, ReceivingPrecisionFamily) {
    let theta = resident.constitution();
    let locus = Locus::ReceivingMap(phases.ring());
    let carrier = reference.receiving_carrier(resident, &pending).unwrap();
    let (m, n, s) = (
        2 * field.alphabet(),
        field.ring(phases.ring()).width(),
        phases.aperture(),
    );
    assert_eq!(carrier.carriers.len(), s);
    assert!(carrier.carriers.iter().all(|f| f.len() == n));
    let box_rows = (0..n)
        .map(|i| {
            carrier
                .carriers
                .iter()
                .map(|f| f[i].abs())
                .max()
                .unwrap_or_else(Rat::zero)
        })
        .collect::<Vec<_>>();
    let fine = theta
        .lattice(locus)
        .unwrap()
        .finer(gamma_length(theta.clock(locus) + 1))
        .unwrap();
    let cells = vec![
        ReceivingPrecisionCell::Native,
        ReceivingPrecisionCell::Fixed(Lattice::new(0)),
        ReceivingPrecisionCell::Fixed(fine),
    ];
    // Four station-sized repreview units per moved/held fixed family member.
    // This is a finite work partition, not an all-target admission theorem.
    let previews = 2 * cells.len() * s;
    let depth = theta.chart_rule(locus).unwrap().target_exponent() as usize;
    let carrier_bits = carrier
        .carriers
        .iter()
        .flatten()
        .map(|x| x.numer().bits() + x.denom().bits() + 1)
        .sum::<u64>();
    let input_bits = theta.exact_bits() + carrier_bits + u64::from(fine.exponent()) + 1;
    // Existing rule r=a+ceil_log2(D+ceil_log2(n)+2)+4. Allocate a
    // description-sized finite norm-work partition before truth or g exists;
    // an actual larger prior/chart workload must refuse, never raise this bound.
    let norm_work = usize::try_from(input_bits).unwrap() + depth + n + s;
    let products = (previews + 1) * 6 * n * n * n * (norm_work + 1)
        + previews * m * n * (n + 12 * s + 4)
        + s * n * (n + m);
    let workspace = input_bits * u64::try_from((m * n + n * n + s * m + 3) * previews * 8).unwrap();
    let budget = ReceivingPrecisionScanBudget {
        cells: cells.len(),
        row_products: products,
        bits: workspace,
    };
    // A fixed additional description allocation for these complete native stats;
    // never chosen from an actual alignment, price, eta or target.
    let margin = Rat::from_integer(num_bigint::BigInt::from(workspace));
    let family = ReceivingPrecisionFamily::declare(
        phases.ring(),
        phases.grain(),
        cells.clone(),
        box_rows.clone(),
        margin.clone(),
        Rat::zero(),
        budget,
    )
    .unwrap();
    let native = ReceivingPrecisionFamily::declare(
        phases.ring(),
        phases.grain(),
        vec![ReceivingPrecisionCell::Native],
        box_rows.clone(),
        margin,
        Rat::zero(),
        ReceivingPrecisionScanBudget { cells: 1, ..budget },
    )
    .unwrap();
    eprintln!(
        "combined_declaration cells={:?} box={:?} preview_units={} product_budget={} workspace_bits={} phase_margin=0",
        cells, box_rows, previews, products, workspace
    );
    (
        ReceivingPrecisionActionFamily::declare(family, previews).unwrap(),
        native,
    )
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    run()
}
