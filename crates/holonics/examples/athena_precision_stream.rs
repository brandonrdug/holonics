//! Actual byte streams through the same native joint Word, source emission, independent actual
//! return and whole-comparison certified precision deposition. The codec is a byte's eight bits, not semantic labels.
//! This is a bounded measurement consumer, not a useful-language or future cross-pair claim.

use holonics::compression::landmark::context::{BaseMeasure, StopPrior};
use holonics::geometry::{RatVec3, screw::ScrewGenerator};
use holonics::hnn::constitution::FactorGradient;
use holonics::hnn::constitution::response::LocalResponseLaw;
use holonics::hnn::constitution::coarsening::{
    ReceivingPrecisionActionFamily, ReceivingPrecisionCell, ReceivingPrecisionFamily,
    ReceivingPrecisionProgress, ReceivingPrecisionScanBudget,
};
use holonics::hnn::constitution::{ContinuingState, Lattice, Locus, gamma_length, text_residue};
use holonics::hnn::encoding::{BoundaryIncidence, DrivenEntrance};
use holonics::hnn::field::{
    ConstitutionRead, ContactDeclaration, CribDeclaration, ReceiverDeclaration,
};
use holonics::hnn::port::{ExecutionPort, Handle, MomentId, PendingId};
use holonics::hnn::receiving::ReceivingPhases;
use holonics::hnn::reference::{JointEmissionAcknowledgement, LocalResponseAudit, LocalResponseAuditRequest, Reference, Resident};
use holonics::hnn::{
    Constitution, Current, Encoded, Field, FieldDeclaration, HnnError, RingDeclaration,
};
use holonics::ratio::{Rat, integer, rat};
use num_traits::{Signed, Zero};
use std::{env, fs, sync::Arc, time::Instant};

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
    if resident.ledger().complete_balance().is_some() {
        reference.close_aeon(resident, &family)?;
    } else {
        reference.close_aeon_observed(resident, &family)?;
    }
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

// A single exterior source cursor and output-codec residue accompany the whole
// native safe-boundary state. No previous arrival is replayed on restoration.
struct BoundaryCheckpoint {
    stream: usize,
    section: usize,
    complete: usize,
    seed_bits: usize,
    pair_sections: usize,
    released: usize,
    held: usize,
    decoded: Vec<u8>,
    residue: Vec<usize>,
    fragments: Vec<(usize, Vec<usize>)>,
    state: ContinuingState,
}

fn source_binding(streams: &[(Vec<u8>, usize, usize)]) -> String {
    let mut text = format!("sources {}\n", streams.len());
    for (bytes, seed, sections) in streams {
        // Existing exact text residue is an exterior consistency binding here;
        // private file identity and payload never enter a native prediction.
        text.push_str(&format!(
            "source {seed} {sections} {} {:x}\n",
            bytes.len(),
            text_residue(&format!("{bytes:02x?}"))
        ));
    }
    text
}

#[allow(
    clippy::disallowed_methods,
    reason = "one atomically replaced exterior checkpoint contains native safe-boundary state and source cursor; file operations are outside native laws"
)]
fn save_boundary(
    path: &str,
    checkpoint: &BoundaryCheckpoint,
    binding: &str,
    withhold: bool,
) -> Result<(), Box<dyn std::error::Error>> {
    let mut text = format!(
        "athena-source-boundary 1\nwithheld {}\ncursor {} {} {} {} {} {} {}\n",
        usize::from(withhold),
        checkpoint.stream,
        checkpoint.section,
        checkpoint.complete,
        checkpoint.seed_bits,
        checkpoint.pair_sections,
        checkpoint.released,
        checkpoint.held
    );
    text.push_str(binding);
    text.push_str(&format!(
        "decoded {}\n",
        checkpoint
            .decoded
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect::<Vec<_>>()
            .join(" ")
    ));
    text.push_str(&format!(
        "residue {}\n",
        checkpoint
            .residue
            .iter()
            .map(usize::to_string)
            .collect::<Vec<_>>()
            .join(" ")
    ));
    text.push_str(&format!("fragments {}\n", checkpoint.fragments.len()));
    for (unit, bits) in &checkpoint.fragments {
        text.push_str(&format!(
            "fragment {unit} {}\n",
            bits.iter()
                .map(usize::to_string)
                .collect::<Vec<_>>()
                .join(" ")
        ));
    }
    text.push_str("NATIVE_STATE\n");
    text.push_str(&checkpoint.state.to_text());
    let temporary = format!("{path}.new");
    fs::write(&temporary, text)?;
    fs::rename(&temporary, path)?;
    Ok(())
}

#[allow(
    clippy::disallowed_methods,
    reason = "exterior checkpoint decoding delegates native state validation to ContinuingState and mount_continued"
)]
fn load_boundary(
    path: &str,
    binding: &str,
    withhold: bool,
    adopt_local: bool,
) -> Result<BoundaryCheckpoint, Box<dyn std::error::Error>> {
    let text = fs::read_to_string(path)?;
    let (header, native) = text
        .split_once("NATIVE_STATE\n")
        .ok_or("checkpoint has no complete native state")?;
    let mut lines = header.lines().peekable();
    if lines.next() != Some("athena-source-boundary 1")
        || lines.next() != Some(format!("withheld {}", usize::from(withhold)).as_str())
    {
        return Err("checkpoint version or publication arm differs".into());
    }
    let cursor = lines
        .next()
        .ok_or("checkpoint has no cursor")?
        .strip_prefix("cursor ")
        .ok_or("invalid checkpoint cursor")?
        .split_whitespace()
        .map(str::parse::<usize>)
        .collect::<Result<Vec<_>, _>>()?;
    if cursor.len() != 7 {
        return Err("incomplete checkpoint cursor".into());
    }
    for expected in binding.lines() {
        // An explicit change of the exterior control law may adopt a legacy completed
        // native boundary. Source/cursor/native state still match exactly; an existing
        // different local declaration is never silently replaced.
        if adopt_local && expected.starts_with("local-response ")
            && lines.peek().is_some_and(|line| line.starts_with("decoded ")) {
            continue;
        }
        if lines.next() != Some(expected) {
            return Err("checkpoint actual source bindings differ".into());
        }
    }
    let decoded = lines
        .next()
        .ok_or("missing decoded boundary")?
        .strip_prefix("decoded ")
        .ok_or("invalid decoded boundary")?
        .split_whitespace()
        .map(|hex| u8::from_str_radix(hex, 16))
        .collect::<Result<Vec<_>, _>>()?;
    let residue = lines
        .next()
        .ok_or("missing boundary residue")?
        .strip_prefix("residue ")
        .ok_or("invalid boundary residue")?
        .split_whitespace()
        .map(str::parse::<usize>)
        .collect::<Result<Vec<_>, _>>()?;
    let count = lines
        .next()
        .ok_or("missing fragments")?
        .strip_prefix("fragments ")
        .ok_or("invalid fragments")?
        .parse::<usize>()?;
    let mut fragments = Vec::new();
    for _ in 0..count {
        let row = lines
            .next()
            .ok_or("missing fragment")?
            .strip_prefix("fragment ")
            .ok_or("invalid fragment")?
            .split_whitespace()
            .map(str::parse::<usize>)
            .collect::<Result<Vec<_>, _>>()?;
        if row.is_empty() {
            return Err("invalid empty fragment".into());
        }
        fragments.push((row[0], row[1..].to_vec()));
    }
    if lines.next().is_some()
        || residue.len() >= u8::BITS as usize
        || residue.iter().any(|&bit| bit > 1)
        || fragments
            .iter()
            .any(|(_, bits)| bits.len() >= u8::BITS as usize || bits.iter().any(|&bit| bit > 1))
    {
        return Err("invalid complete boundary codec residue".into());
    }
    Ok(BoundaryCheckpoint {
        stream: cursor[0],
        section: cursor[1],
        complete: cursor[2],
        seed_bits: cursor[3],
        pair_sections: cursor[4],
        released: cursor[5],
        held: cursor[6],
        decoded,
        residue,
        fragments,
        state: ContinuingState::from_text(native)?,
    })
}

fn measured<T>(
    unit: usize,
    name: &str,
    action: impl FnOnce() -> Result<T, HnnError>,
) -> Result<T, HnnError> {
    let start = Instant::now();
    eprintln!("phase_begin unit={unit} operation={name}");
    let result = action();
    eprintln!(
        "phase_end unit={unit} operation={name} elapsed_ns={} succeeded={}",
        start.elapsed().as_nanos(),
        result.is_ok()
    );
    result
}


// [agent-inferred] The already-published saved successor is the learned arm.
// Reconstruct only the same preceding physical passage in the withheld arm;
// discard its actual comparison. Neither arm deposits again. Symmetric later
// observations have identical source exposure and declared native work; control
// reconstruction and restore costs are reported separately.
fn observe_boundaries(
    reference: &Reference, field: &Field, theta: &Constitution,
    entrance: &DrivenEntrance, phases: &ReceivingPhases,
    streams: &[(Vec<u8>, usize, usize)],
    old: BoundaryCheckpoint, new: BoundaryCheckpoint, future: usize,
) -> Result<(), Box<dyn std::error::Error>> {
    if new.complete != old.complete + 1 || new.stream != old.stream
        || new.section != old.section + 1 || new.seed_bits != old.seed_bits
        || future == 0 || future > streams.len() || future - 1 <= old.stream {
        return Err("observer boundaries declare one same-source step and a later unentered seed".into());
    }
    let setup = Instant::now();
    let mut withheld = reference.mount_continued(field, &Current::at_rest(field), theta.clone(), &old.state)?;
    let mut learned = reference.mount_continued(field, &Current::at_rest(field), theta.clone(), &new.state)?;
    let withheld_moment = withheld.moments().next().ok_or("earlier source absent")?;
    let learned_moment = learned.moments().next().ok_or("later source absent")?;
    let seed = streams[old.stream].1 * u8::BITS as usize;
    let begin = seed + old.section * phases.aperture();
    let end = begin + phases.aperture();
    let source = bits(&streams[old.stream].0[..end.div_ceil(u8::BITS as usize)]);
    let pending = reference.refine(&mut withheld, &withheld_moment, phases)?.0;
    let prepared = reference.prepare_joint_stream_section(&withheld, pending, entrance)?;
    let result = reference.commit_joint_section(&mut withheld, prepared, entrance)?;
    if let Some(receipt) = result.emission {
        finish_emission(reference, &mut withheld, entrance, pending, receipt)?;
    }
    let actual = packet(field, entrance, &source[begin..end]);
    actual_return(reference, &mut withheld, pending, &actual)?;
    let (staged, _) = reference.compare(&mut withheld, pending, &actual)?;
    reference.discard(&mut withheld, Handle::Staged(staged))?;
    let source_equal = withheld.moment(&withheld_moment) == learned.moment(&learned_moment);
    let current_equal = withheld.current() == learned.current();
    let carry_equal = withheld.carried() == learned.carried();
    println!("observer_control_setup prior={} published={} no_new_deposition=true source_equal={} current_equal={} carry_equal={} setup_ns={}", old.complete, new.complete, source_equal, current_equal, carry_equal, setup.elapsed().as_nanos());
    if !(source_equal && current_equal && carry_equal) {
        return Err("withheld reconstruction differs from the actual published source/current/carry".into());
    }
    for (label, resident) in [("withheld", &withheld), ("published", &learned)] {
        let before = format!("{resident:?}");
        let start = Instant::now();
        match reference.observe_arrived(resident) {
            Ok(observed) => println!("observer_score arm={} lower={} upper={} phase={} workspace_bits={} dense_products={} elapsed_ns={}", label, observed.reading.code.lower, observed.reading.code.upper, observed.reading.ratio.excess(), observed.workspace_bits, observed.dense_products, start.elapsed().as_nanos()),
            Err(error) => println!("observer_score_deferred arm={} reason={:?} elapsed_ns={}", label, error, start.elapsed().as_nanos()),
        }
        assert_eq!(before, format!("{resident:?}"));
    }
    let incoming = &streams[future - 1];
    let future_seed = incoming.1 * u8::BITS as usize;
    let source = bits(&incoming.0[..incoming.1]);
    let input = packet(field, entrance, &source);
    println!("observer_future_source stream={} source_prefix_bits={} target_cells_supplied=0 same_input=true", future, future_seed);
    let mut observations = Vec::new();
    let mut families = Vec::new();
    for (label, resident, previous) in [("withheld", &mut withheld, withheld_moment), ("published", &mut learned, learned_moment)] {
        let start = Instant::now();
        let moment = enter_with(reference, resident, Some(previous), &input)?;
        let pending = reference.refine(resident, &moment, phases)?.0;
        let before = format!("{resident:?}");
        let observation = reference.observe_pending_contribution(resident, pending)?;
        assert_eq!(before, format!("{resident:?}"));
        let prepared = reference.prepare_joint_stream_section(resident, pending, entrance)?;
        let family = prepared.family().clone();
        let raw_leaders = |values: &[Rat]| {
            let top = values.iter().step_by(2).max();
            values.iter().step_by(2).enumerate().filter_map(|(i, x)| (Some(x) == top).then_some(i)).collect::<Vec<_>>()
        };
        let cell_leaders = |face: &holonics::hnn::ratio::Face| {
            let top = face.cells().iter().map(|c| (&c.carry, c.phase)).max();
            face.cells().iter().enumerate().filter_map(|(i,c)| (Some((&c.carry,c.phase)) == top).then_some(i)).collect::<Vec<_>>()
        };
        for j in 0..observation.native.logits.len() {
            let native = &observation.native.logits[j];
            let tree = holonics::hnn::receiving::grain_logits(&observation.trees[j]);
            let combined = &observation.combined.logits[j];
            assert!(native.iter().zip(&tree).zip(combined).all(|((n,t),c)| n+t == *c));
            println!("observer_station arm={} station={} native_real_gap={} tree_real_gap={} combined_real_gap={} native_raw_leaders={:?} native_cell_leaders={:?} combined_raw_leaders={:?} combined_cell_leaders={:?} native_fibres={:?} combined_fibres={:?} native_imag_gap={} combined_imag_gap={}", label,j,&native[0]-&native[2],&tree[0]-&tree[2],&combined[0]-&combined[2],raw_leaders(native),cell_leaders(&observation.native.faces[j]),raw_leaders(combined),cell_leaders(&observation.combined.faces[j]),observation.native.faces[j].fibres(),observation.combined.faces[j].fibres(),&native[1]-&native[3],&combined[1]-&combined[3]);
        }
        println!("observer_future arm={} support={:?} emitted={:?} elapsed_ns={} refined_words=1 family_responses=17 family_forward_words=33", label,family.support(),family.emitted(),start.elapsed().as_nanos());
        observations.push(observation);
        families.push(family);
        reference.discard(resident, Handle::Pending(pending))?;
    }
    let changed_native = observations[0].native.logits.iter().zip(&observations[1].native.logits).filter(|(a,b)| a!=b).count();
    let changed_tree = observations[0].trees.iter().zip(&observations[1].trees).filter(|(a,b)| a!=b).count();
    let changed_combined = observations[0].combined.faces.iter().zip(&observations[1].combined.faces).filter(|(a,b)| a!=b).count();
    let changed_family = families[0].responses().iter().zip(families[1].responses()).filter(|(a,b)| a.faces != b.faces).count();
    println!("observer_matched_result native_stations_changed={} tree_stations_changed={} combined_stations_changed={} family_responses_changed={} emitted_equal={} support_equal={} no_new_deposition=true",changed_native,changed_tree,changed_combined,changed_family,families[0].emitted()==families[1].emitted(),families[0].support()==families[1].support());
    Ok(())
}

#[allow(
    clippy::disallowed_methods,
    reason = "the exterior byte consumer admits files at its boundary; the native source/deposition laws receive typed cells only"
)]
fn run() -> Result<(), Box<dyn std::error::Error>> {
    let args = env::args().skip(1).collect::<Vec<_>>();
    if args.len() < 3 {
        return Err("usage: athena_precision_stream SOURCE SEED_BYTES ACTUAL_SECTIONS [--withhold] [--private-input] [--pair-control LEFT_OFFSET RIGHT_OFFSET BYTES] [--append-source SOURCE SEED_BYTES ACTUAL_SECTIONS] [--warm-parity] [--local-response MOBILITY EXCURSION_SQUARED] [--local-audit] [--adopt-local-response]".into());
    }
    let seed_bytes = args[1].parse::<usize>()?;
    let sections = args[2].parse::<usize>()?;
    let withhold = args.iter().any(|s| s == "--withhold");
    let local_law = args.iter().position(|s| s == "--local-response").map(|at| {
        let mobility = args.get(at + 1).ok_or("missing exact local mobility")?.parse::<Rat>()?;
        let excursion = args.get(at + 2).ok_or("missing exact local squared excursion")?.parse::<Rat>()?;
        Ok::<_, Box<dyn std::error::Error>>(LocalResponseLaw::new(mobility, excursion)?)
    }).transpose()?;
    let local_audit = args.iter().any(|s| s == "--local-audit");
    if local_audit && local_law.is_none() {
        return Err("--local-audit requires an explicit --local-response declaration".into());
    }
    let path_flag = |name: &str| -> Result<Option<&str>, Box<dyn std::error::Error>> {
        args.iter()
            .position(|s| s == name)
            .map(|at| {
                args.get(at + 1)
                    .map(String::as_str)
                    .ok_or_else(|| "missing checkpoint path".into())
            })
            .transpose()
    };
    let checkpoint_path = path_flag("--checkpoint")?;
    let resume_path = path_flag("--resume-checkpoint")?;
    let adopt_local = args.iter().any(|s| s == "--adopt-local-response");
    if adopt_local && (local_law.is_none() || resume_path.is_none()) {
        return Err("--adopt-local-response requires an explicit local law and a completed checkpoint".into());
    }
    let trace_unit = path_flag("--trace-unit")?
        .map(str::parse::<usize>)
        .transpose()?;
    let stop_after = path_flag("--stop-after-sections")?
        .map(str::parse::<usize>)
        .transpose()?;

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
    let mut binding = source_binding(&streams);
    if let Some(law) = &local_law {
        binding.push_str(&format!("local-response {} {} {}\n", law.mobility(), law.excursion_squared(), usize::from(local_audit)));
    }
    if let Some(at) = args.iter().position(|s| s == "--observe-boundaries") {
        let old_path = args.get(at + 1).ok_or("missing earlier observer boundary")?;
        let new_path = args.get(at + 2).ok_or("missing later observer boundary")?;
        let future = args.get(at + 3).ok_or("missing observer source index")?.parse::<usize>()?;
        if withhold || local_law.is_none() { return Err("paired observation requires the original local-response source binding".into()); }
        let old = load_boundary(old_path, &binding, false, false)?;
        let new = load_boundary(new_path, &binding, false, false)?;
        return observe_boundaries(&reference, &field, &theta, &entrance, &phases, &streams, old, new, future);
    }
    let mut resumed = resume_path
        .map(|path| load_boundary(path, &binding, withhold, adopt_local))
        .transpose()?;
    let mut resident = if let Some(saved) = &resumed {
        reference.mount_continued(&field, &Current::at_rest(&field), theta, &saved.state)?
    } else {
        reference.mount_with(&field, &Current::at_rest(&field), theta)?
    };
    let phases = resident
        .admitted()
        .iter()
        .find(|p| p.ring() == phases.ring())
        .cloned()
        .ok_or("restored boundary lost its admitted receiver")?;

    let mut moment = None;
    let mut complete_sections = 0;
    let mut entered_seed_bits = 0;
    let initial_pair = Constitution::initial(&field, 1 << 40)?
        .pair_port(0, 1)
        .ok_or("missing pair material")?
        .clone();
    let mut decoded = Vec::<u8>::new();
    let mut residue = Vec::<usize>::new();
    let mut separated_residues = Vec::<(usize, Vec<usize>)>::new();
    let mut reached_pair_sections = 0usize;
    let mut released = 0usize;
    let mut held = 0usize;
    let (resume_stream, resume_section) = if let Some(saved) = resumed.take() {
        if saved.stream >= streams.len()
            || saved.section == 0
            || saved.section > streams[saved.stream].2
            || streams[..saved.stream].iter().map(|s| s.2).sum::<usize>() + saved.section
                != saved.complete
            || streams[..=saved.stream]
                .iter()
                .map(|s| s.1 * u8::BITS as usize)
                .sum::<usize>()
                != saved.seed_bits
        {
            return Err("checkpoint source cursor does not fit declared actual extent".into());
        }
        moment = Some(
            resident
                .moments()
                .next()
                .ok_or("checkpoint has no source moment")?,
        );
        complete_sections = saved.complete;
        entered_seed_bits = saved.seed_bits;
        reached_pair_sections = saved.pair_sections;
        released = saved.released;
        held = saved.held;
        decoded = saved.decoded;
        residue = saved.residue;
        separated_residues = saved.fragments;
        let expected = entered_seed_bits + phases.aperture() * (complete_sections + released);
        if resident
            .moment(moment.as_ref().unwrap())
            .ok_or("checkpoint source lost")?
            .cells()
            != u64::try_from(expected)?
        {
            return Err(
                "checkpoint actual/generated source extent differs from its native moment".into(),
            );
        }
        println!(
            "restored_boundary completed_sections={} stream={} stream_sections={} actual_source_prefix_replay=false native_occurrence_reissued=true",
            complete_sections,
            saved.stream + 1,
            saved.section
        );
        (Some(saved.stream), saved.section)
    } else {
        (None, 0)
    };
    for (stream, (bytes, seed_bytes, sections)) in streams.iter().enumerate() {
        if resume_stream.is_some_and(|previous| stream < previous) {
            continue;
        }

        let seed = seed_bytes
            .checked_mul(u8::BITS as usize)
            .ok_or("source extent overflow")?;
        let end = sections
            .checked_mul(phases.aperture())
            .and_then(|n| seed.checked_add(n))
            .ok_or("workload extent overflow")?;
        if seed == 0
            || end
                > bytes
                    .len()
                    .checked_mul(u8::BITS as usize)
                    .ok_or("source extent overflow")?
        {
            return Err("the declared workload exceeds the actual source".into());
        }
        // Only the declared exterior prefix enters the native passage. Avoid
        // expanding the unread file tail into host-side bit coordinates.
        let source = bits(&bytes[..end.div_ceil(u8::BITS as usize)]);
        if resume_stream != Some(stream) {
            let seed_start = Instant::now();
            moment = Some(enter_with(
                &reference,
                &mut resident,
                moment,
                &packet(&field, &entrance, &source[..seed]),
            )?);
            entered_seed_bits += seed;
            println!(
                "stream={} source_bytes={} seed_bits={} seed_ns={} sections={} whole_partition_responses=17 generation_forward_words=33 refine_words=1 publication={}",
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
        }
        let moment = moment.as_ref().ok_or("source lost")?;
        let skip = if resume_stream == Some(stream) {
            resume_section
        } else {
            0
        };
        for (section, actual_values) in source[seed..end]
            .chunks(phases.aperture())
            .enumerate()
            .skip(skip)
        {
            let start = Instant::now();
            let unit = complete_sections + 1;
            let pending = measured(unit, "refine", || {
                reference.refine(&mut resident, moment, &phases)
            })?
            .0;
            let prepared = measured(unit, "prepare_joint_stream_section", || {
                reference.prepare_joint_stream_section(&resident, pending, &entrance)
            })?;
            println!("conditional_work unit={} {:?}", unit, prepared.family().conditional_work());
            let precision = if local_law.is_none() {
                Some(precision_family(&reference, &resident, &field, pending, &phases).0)
            } else { None };
            let support = prepared.family().support().len();
            let generated = prepared.family().emitted().map(<[usize]>::to_vec);
            let commit = measured(unit, "commit_joint_section", || {
                reference.commit_joint_section(&mut resident, prepared, &entrance)
            })?;
            if let Some(receipt) = commit.emission {
                measured(unit, "finish_emission_ACK", || {
                    finish_emission(&reference, &mut resident, &entrance, pending, receipt)
                })?;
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
            measured(unit, "actual_return_ACK", || {
                actual_return(&reference, &mut resident, pending, &actual)
            })?;
            if withhold {
                // Withhold before comparison: no Arrived teaching path is left for a later close.
                reference.discard(&mut resident, Handle::Pending(pending))?;
            } else {
                let material = resident.constitution().clone();
                let had_codec = material.receiving_precision_mesh(phases.ring()).is_some();
                let (staged, comparison) = measured(unit, "compare_actual", || {
                    reference.compare(&mut resident, pending, &actual)
                })?;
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
                if let Some(law) = &local_law {
                    let audit = if local_audit { LocalResponseAuditRequest::SameTarget } else { LocalResponseAuditRequest::NotRequested };
                    let publication = measured(unit, "respond_locally", || reference.respond_locally(&mut resident, staged, law, audit))?;
                    let tree_steps = u64::try_from(comparison.deposit.landmarks().iter().filter(|s| s.ring == phases.ring()).count())?;
                    let population_steps = u64::try_from(comparison.deposit.receiving().len())?;
                    assert_eq!(resident.constitution().landmarks(phases.ring()).unwrap().passed(),
                        material.landmarks(phases.ring()).unwrap().passed() + tree_steps);
                    assert_eq!(resident.constitution().population(phases.ring()).unwrap().cells(),
                        material.population(phases.ring()).unwrap().cells() + population_steps);
                    let audit_status = match &publication.audit {
                        LocalResponseAudit::NotRequested => "not_requested",
                        LocalResponseAudit::Deferred { .. } => "deferred",
                        LocalResponseAudit::Completed { .. } => "completed",
                    };
                    println!("local_publication unit={} commit={} mobility={} excursion_squared={} audit={} landmarks={} receiving={} pair_reached={} pair_moved={} material_bits={} loci={:?}",
                        unit, publication.response.commit, law.mobility(), law.excursion_squared(), audit_status,
                        publication.response.landmarks, publication.response.receiving, reached_pair,
                        material.pair_port(0, 1) != resident.constitution().pair_port(0, 1),
                        publication.response.bits, publication.response.loci);
                    for family in &publication.response.families {
                        println!("local_family unit={} locus={:?} family={:?} quadrance={} requested={} applied={} disposition={:?} actual_delta={:?}",
                            unit, family.locus, family.family, family.quadrance, family.requested_step,
                            family.applied_step, family.disposition, family.actual_delta);
                    }
                    println!("local_material unit={} work={:?} carries={:?} released={:?}", unit,
                        publication.response.material_work, publication.response.carries, publication.response.released);
                    if let LocalResponseAudit::Deferred { reason, attempted_work } = &publication.audit {
                        println!("local_audit_deferred unit={} completed_material=true reason={:?} attempted_work={:?}", unit, reason, attempted_work);
                    }
                } else {
                let precision = precision.as_ref().ok_or("missing certified precision family")?;
                let observation_start = Instant::now();
                let returned = measured(unit, "deposit_full_precision", || {
                    if trace_unit.is_some_and(|selected| selected == unit) {
                        reference.deposit_with_receiving_precision_observed(&mut resident, staged, &comparison, precision,
                            Arc::new(move |progress: &ReceivingPrecisionProgress| {
                                // Sparse exterior reporting preserves starts and actual counts;
                                // nothing observed supplies a native branch or step control.
                                if progress.previews < 16 || progress.previews.is_power_of_two()
                                    || progress.certificate_passes.is_power_of_two()
                                    || matches!(progress.stage,
                                        "fixed-cell positive tail:proved"
                                        | "same actual Delta own-R obstruction:proved") {
                                    eprintln!("precision_progress unit={} elapsed_ns={} stage={} cell={:?} prior_moving={} previews={} passes={} row_products={} workspace_bits={} locus={:?} family={:?} exponent={:?} numerator_bits={:?} denominator_bits={:?}", unit, observation_start.elapsed().as_nanos(), progress.stage, progress.cell, progress.prior_moving, progress.previews, progress.certificate_passes, progress.row_products, progress.workspace_bits, progress.locus, progress.family, progress.step_exponent, progress.numerator_bits, progress.denominator_bits);
                                }
                            }))
                    } else {
                        reference.deposit_with_receiving_precision(
                            &mut resident,
                            staged,
                            &comparison,
                            precision,
                        )
                    }
                })?;
                println!(
                    "full_work unit={} previews={} candidates={} row_products={} workspace_bits={} setup_bits={} work_series={:?}",
                    complete_sections + 1,
                    returned.action.previews,
                    returned.action.candidates.len(),
                    returned.action.row_products,
                    returned.action.workspace_bits,
                    returned.action.setup_bits,
                    returned.action.work_series
                );
                if trace_unit == Some(complete_sections + 1) {
                    for candidate in &returned.action.candidates {
                        println!("full_candidate unit={} cell={:?} prior_moving={} refusal={:?} certified={} retained_bits={} attempted_eta_numerator_bits={} attempted_eta_denominator_bits={}",
                            complete_sections + 1, candidate.cell, candidate.prior_moving,
                            candidate.refusal, candidate.certificate.is_some(), candidate.retained_bits,
                            candidate.eta.numer().bits(), candidate.eta.denom().bits());
                    }
                }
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
            let boundary_started = Instant::now();
            keep_reading(output, &decoded, &residue, &separated_residues, held)?;
            if let Some(path) = checkpoint_path {
                let state = resident.continuing_state(field.sources()[0])?;
                save_boundary(
                    path,
                    &BoundaryCheckpoint {
                        stream,
                        section: section + 1,
                        complete: complete_sections,
                        seed_bits: entered_seed_bits,
                        pair_sections: reached_pair_sections,
                        released,
                        held,
                        decoded: decoded.clone(),
                        residue: residue.clone(),
                        fragments: separated_residues.clone(),
                        state,
                    },
                    &binding,
                    withhold,
                )?;
                println!(
                    "checkpoint_complete unit={} stream={} stream_sections={} native_state=true pending_or_staged=false",
                    complete_sections,
                    stream + 1,
                    section + 1
                );
            }
            let boundary_io_ns = boundary_started.elapsed().as_nanos();
            let inclusive_unit_ns = elapsed_ns + boundary_io_ns;
            println!(
                "boundary_cost unit={} native_and_observer_ns={} checkpoint_output_ns={} inclusive_unit_ns={}",
                complete_sections, elapsed_ns, boundary_io_ns, inclusive_unit_ns
            );
            if unit_upper.is_some_and(|upper| inclusive_unit_ns > upper) {
                keep_reading(output, &decoded, &residue, &separated_residues, held)?;
                return Err(format!("incomplete: unit {complete_sections} measured inclusive {inclusive_unit_ns} ns exceeds fixed per-unit projection {} ns", unit_upper.unwrap()).into());
            }
            if stop_after == Some(complete_sections) {
                println!(
                    "declared_boundary_stop complete_sections={} recoverable_checkpoint={}",
                    complete_sections,
                    checkpoint_path.is_some()
                );
                return Ok(());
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
    // Preserve the original receiving-only descriptor/margin allocation.
    let receiving_previews = 2 * cells.len() * s;
    let native_loci = resident.retention().len();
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
    // Six endpoints here (each cell with moving/held prior) may revisit R
    // throughout full native certificate and joint-ray halving. Allocate one
    // description-sized preview partition per endpoint and retained locus,
    // using ONLY material/carrier/chart information available before truth.
    // This finite offline caller allowance is not a theorem bounding all
    // possible backtracking. Actual counters and preserved Hold distinguish it
    // from the unchanged phase, price, row-product and bit admissions below.
    let previews = (2 * cells.len())
        .checked_mul(native_loci)
        .and_then(|count| count.checked_mul(norm_work + 1))
        .unwrap();
    let products = (receiving_previews + 1) * 6 * n * n * n * (norm_work + 1)
        + receiving_previews * m * n * (n + 12 * s + 4)
        + s * n * (n + m);
    let workspace =
        input_bits * u64::try_from((m * n + n * n + s * m + 3) * receiving_previews * 8).unwrap();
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
        "combined_declaration cells={:?} box={:?} receiving_preview_units={} retained_loci={} full_preview_units={} product_budget={} workspace_bits={} phase_margin=0",
        cells, box_rows, receiving_previews, native_loci, previews, products, workspace
    );
    (
        ReceivingPrecisionActionFamily::declare(family, previews).unwrap(),
        native,
    )
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    run()
}
