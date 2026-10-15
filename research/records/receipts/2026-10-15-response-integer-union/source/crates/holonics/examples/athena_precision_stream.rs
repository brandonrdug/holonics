//! Actual byte streams through the same native joint Word, source emission, independent actual
//! return and whole-comparison certified precision deposition. The codec is a byte's eight bits, not semantic labels.
//! This is a bounded measurement consumer, not a useful-language or future cross-pair claim.

use holonics::hnn::constitution::coarsening::{
    ReceivingPrecisionActionFamily, ReceivingPrecisionCell, ReceivingPrecisionFamily,
    ReceivingPrecisionProgress, ReceivingPrecisionScanBudget,
};
use holonics::hnn::constitution::response::LocalResponseLaw;
use holonics::hnn::constitution::{Lattice, Locus, gamma_length, text_residue};
use holonics::hnn::constitution::{FactorGradient, LinearLocus};
use holonics::hnn::encoding::{BoundaryIncidence, DrivenEntrance};
use holonics::hnn::field::{
    ConstitutionRead,
};
use holonics::hnn::port::{CompareReturn, ExecutionPort, Handle, MomentId, PendingId};
use holonics::hnn::receiving::ReceivingPhases;
use holonics::hnn::reference::{
    DeclarationReserve, ModeBirthOutcome,
    JointEmissionAcknowledgement, LocalResponseAudit, LocalResponseAuditRequest, Reference,
    Resident,
};
use holonics::hnn::{
    Constitution, Current, Encoded, Field, HnnError,
};
use holonics::ratio::{Rat, integer, rat};
use num_traits::{Signed, Zero};
use std::{env, fs, sync::Arc, time::Instant};

#[path = "athena_precision_stream/field.rs"]
mod declared_field;
pub use declared_field::field;
#[path = "athena_precision_stream/construction_checkpoint.rs"]
mod construction_checkpoint;
use construction_checkpoint::NativeCheckpoint;
#[path = "athena_precision_stream/atomic_checkpoint.rs"]
mod atomic_checkpoint;
#[path = "athena_precision_stream/situated.rs"]
mod situated_receipts;
#[path = "athena_precision_stream/bounded_map.rs"]
mod bounded_map;
#[path = "../src/hnn/constitution/migration_profile.rs"]
mod migration_profile;

fn report_mode_birth(unit: usize, birth: &ModeBirthOutcome) {
    match birth {
        ModeBirthOutcome::Admitted(r) => println!("physical_mode_birth unit={unit} ring={} added_coordinates={} declaration_bits={} retained_bits={} resident_bits={} code_admitted={} phase_admitted={} onset_work={} material_identity={:x} admission_ns={}", r.ring, r.added_state_coordinates, r.declaration_after_bits, r.retained_mutable_bits, r.complete_resident_bits, r.gate.code_certified, r.gate.phase_certified, r.onset_work, r.extended_material_identity, r.admission_ns),
        ModeBirthOutcome::Held { ring, gate, admission_ns, .. } => println!("physical_mode_held unit={unit} ring={ring} gate_read={} code_admitted={} phase_admitted={} admission_ns={admission_ns}", gate.is_some(), gate.as_ref().is_some_and(|g| g.code_certified), gate.as_ref().is_some_and(|g| g.phase_certified)),
    }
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
    println!("lifecycle event=aeon_close_begin commit={} state_bits={}", resident.constitution().commit(), resident.state_bits());
    if resident.ledger().complete_balance().is_some() {
        reference.close_aeon(resident, &family)?;
    } else {
        reference.close_aeon_observed(resident, &family)?;
    }
    println!("lifecycle event=aeon_close_complete commit={} state_bits={}", resident.constitution().commit(), resident.state_bits());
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

// These are the issued comparison's own scored operands, read at its original
// population. The copies below never become the resident's learned population.
fn report_temporal_score(
    role: &str, unit: usize, updates: usize, material: &Constitution,
    comparison: &CompareReturn, ring: usize,
) -> Result<(), Box<dyn std::error::Error>> {
    let mut population = material.population(ring).ok_or("missing scored population")?.clone();
    let mut model = Vec::new();
    let mut tree = Vec::new();
    for step in comparison.deposit.receiving() {
        if step.ring != ring { return Err("unexpected scored receiving ring".into()); }
        model.push(population.code_of(&step.faces())?);
        tree.push(holonics::compression::landmark::context::code_length(&step.tree)?);
        population.receive(&step.faces())?;
    }
    let combined: Vec<_> = comparison.forward.phases().iter().map(|p| p.code_length.clone()).collect();
    let phase: Vec<_> = comparison.forward.phases().iter().map(|p| p.excess.clone()).collect();
    println!("temporal_score role={} unit={} updates_before={} comparison_commit={} scored_stations={} model_series={:?} tree_series={:?} combined_series={:?} phase_excess_series={:?}",
        role, unit, updates, material.commit(), model.len(), model, tree, combined, phase);
    Ok(())
}

// A genuine continuation of the learned point, with no exterior target or
// comparison supplied. Every released section enters the fork's own source.
fn autonomous_continuation(
    reference: &Reference, parent: &Resident, entrance: &DrivenEntrance,
    phases: &ReceivingPhases, updates: usize, sections: usize,
    private: bool, output: Option<&str>,
) -> Result<(), Box<dyn std::error::Error>> {
    let mut fork = parent.fork()?;
    let moment = fork.moments().next().ok_or("continuation has no reissued source")?;
    let mut decoded = Vec::new();
    let mut residue = Vec::new();
    let mut emitted = 0;
    let mut held = false;
    println!("autonomous_begin updates={} declared_sections={} parent_commit={} fork_occurrence_fresh={}", updates, sections, parent.constitution().commit(), fork.occurrence() != parent.occurrence());
    for section in 0..sections {
        let pending = reference.refine(&mut fork, &moment, phases)?.0;
        let prepared = reference.prepare_joint_stream_section(&fork, pending, entrance)?;
        let word = prepared.family().emitted().map(<[usize]>::to_vec);
        println!("autonomous_decision updates={} section={} support={} released={} conditional_work={:?}", updates, section + 1, prepared.family().support().len(), word.is_some(), prepared.family().conditional_work());
        let returned = reference.commit_joint_section(&mut fork, prepared, entrance)?;
        if let Some(emission) = returned.emission {
            finish_emission(reference, &mut fork, entrance, pending, emission)?;
            reference.discard(&mut fork, Handle::Pending(pending))?;
            residue.extend(word.ok_or("committed continuation has no word")?);
            emitted += 1;
            while residue.len() >= u8::BITS as usize {
                decoded.push(residue[..u8::BITS as usize].iter().fold(0u8, |v, &b| (v << 1) | b as u8));
                residue.drain(..u8::BITS as usize);
            }
        } else {
            reference.discard(&mut fork, Handle::Pending(pending))?;
            held = true;
            break;
        }
    }
    let path = output.map(|base| format!("{base}.autonomous-{updates}"));
    keep_reading(path.as_deref(), &decoded, &residue, &[], usize::from(held))?;
    println!("autonomous_end updates={} emitted_sections={} output_whole_bytes={} unresolved_bits={} held={} comparison_updates=0 parent_commit={}", updates, emitted, decoded.len(), residue.len(), held, parent.constitution().commit());
    if !private { println!("autonomous_output updates={} raw_bytes={:02x?} unresolved_bits={:?} UTF8={:?}", updates, decoded, residue, std::str::from_utf8(&decoded)); }
    Ok(())
}

// The evolving physical/source context is a fork; Θ is held throughout this
// evaluation. Any existing close path that changes it is an explicit failure.
fn temporal_evaluation(
    reference: &Reference, parent: &Resident, entrance: &DrivenEntrance,
    phases: &ReceivingPhases, updates: usize, evaluation: usize,
    bytes: &[u8], seed_bytes: usize, sections: usize,
) -> Result<(), Box<dyn std::error::Error>> {
    let seed = seed_bytes.checked_mul(u8::BITS as usize).ok_or("evaluation seed overflow")?;
    let end = sections.checked_mul(phases.aperture()).and_then(|n| n.checked_add(seed)).ok_or("evaluation extent overflow")?;
    if seed == 0 || end > bytes.len().checked_mul(u8::BITS as usize).ok_or("evaluation length overflow")? {
        return Err("declared evaluation exceeds its actual source".into());
    }
    let classes = bits(&bytes[..end.div_ceil(u8::BITS as usize)]);
    let mut fork = parent.fork()?;
    let theta = fork.constitution().clone();
    let previous = fork.moments().next();
    let moment = enter_with(reference, &mut fork, previous, &packet(parent.field(), entrance, &classes[..seed]))?;
    println!("evaluation_begin id={} updates={} seed_bits={} actual_sections={} parent_commit={} teacher_depositions=false", evaluation, updates, seed, sections, theta.commit());
    for (section, actual) in classes[seed..end].chunks(phases.aperture()).enumerate() {
        if fork.constitution() != &theta { return Err("evaluation material changed before prediction".into()); }
        let pending = reference.refine(&mut fork, &moment, phases)?.0;
        println!("evaluation_prediction id={} section={} updates={} commit={} future_current_class_unentered=true", evaluation, section + 1, updates, fork.constitution().commit());
        let actual = packet(parent.field(), entrance, actual);
        actual_return(reference, &mut fork, pending, &actual)?;
        if fork.constitution() != &theta { return Err("evaluation actual return/close changed held material".into()); }
        let (staged, comparison) = reference.compare(&mut fork, pending, &actual)?;
        report_temporal_score("evaluation", section + 1, updates, &theta, &comparison, phases.ring())?;
        reference.discard(&mut fork, Handle::Staged(staged))?;
        if fork.constitution() != &theta { return Err("evaluation comparison/discard changed held material".into()); }
    }
    println!("evaluation_end id={} updates={} scored_actual_sections={} theta_unchanged=true parent_commit={}", evaluation, updates, sections, parent.constitution().commit());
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
    state: NativeCheckpoint,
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
    let _cost = migration_profile::Span::begin("capture.save_boundary", None);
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
    let to_text_cost = migration_profile::Span::begin("capture.native_to_text", None);
    text.push_str(&checkpoint.state.to_text());
    drop(to_text_cost);
    let _replace_cost = migration_profile::Span::begin("capture.atomic_replace_sync", None);
    atomic_checkpoint::replace(std::path::Path::new(path), text.as_bytes())?;
    Ok(())
}

#[allow(
    clippy::disallowed_methods,
    reason = "exterior checkpoint decoding delegates to the explicit current native state or declared construction and their native mounts"
)]
fn load_boundary(
    path: &str,
    binding: &str,
    withhold: bool,
    adopt_local: bool,
    adopt_situated: bool,
    adopt_bounded: bool,
) -> Result<BoundaryCheckpoint, Box<dyn std::error::Error>> {
    let _profile = migration_profile::Span::begin("restore.load_decode", None);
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
        if bounded_map::may_adopt_binding(expected, lines.peek().copied(), adopt_bounded) {
            continue;
        }
        if adopt_situated && expected == "situated 1"
            && lines.peek().is_none_or(|line| !line.starts_with("situated ")) {
            continue;
        }
        if adopt_situated && expected.starts_with("integrated ") {
            let actual = lines.next().ok_or("checkpoint has no original integrated declaration")?;
            let actual = actual.split_whitespace().collect::<Vec<_>>();
            let wanted = expected.split_whitespace().collect::<Vec<_>>();
            // Only the explicit release cadence changes. Contact policy and
            // full-material continuation remain the saved declaration's.
            if actual.len() != 6 || actual[..3] != wanted[..3] {
                return Err("situated adoption cannot silently change contact/material policy".into());
            }
            continue;
        }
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
        state: {
            let _profile = migration_profile::Span::begin("restore.native_decode", None);
            NativeCheckpoint::from_text(native)?
        },
    })
}

fn measured<T, E>(
    unit: usize,
    name: &str,
    action: impl FnOnce() -> Result<T, E>,
) -> Result<T, E> {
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
    let mut withheld = old.state.mount(reference, field, theta.clone())?;
    let mut learned = new.state.mount(reference, field, theta.clone())?;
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
pub fn run_with_arithmetic(
    arithmetic: &mut dyn holonics::hnn::constitution::response::realization::LocalResponseArithmetic,
) -> Result<(), Box<dyn std::error::Error>> {
    run_with_arithmetic_and_ack(arithmetic, &mut |_| Ok(()))
}

/// A full device-continuation consumer supplies its actual publication/layout ACK.
/// A Gram-only arithmetic placement has no device-owned Resident to acknowledge.
#[allow(clippy::disallowed_methods, reason = "this exterior stream caller reads source files before passing exact native encodings through the owned publication/capture/ACK lifecycle")]
pub fn run_with_arithmetic_and_ack(
    arithmetic: &mut dyn holonics::hnn::constitution::response::realization::LocalResponseArithmetic,
    acknowledge: &mut dyn FnMut(&holonics::hnn::reference::PublicationImage) -> Result<(), HnnError>,
) -> Result<(), Box<dyn std::error::Error>> {
    let args = env::args().skip(1).collect::<Vec<_>>();
    if args.len() < 3 {
        return Err("usage: athena_precision_stream SOURCE SEED_BYTES ACTUAL_SECTIONS [--withhold] [--private-input] [--append-source SOURCE SEED_BYTES ACTUAL_SECTIONS] [--local-response MOBILITY EXCURSION_SQUARED] [--consolidate] [--retain-material-across-aeons] [--temporal-scores] [--generation-after-sections N --generation-every-sections N --generation-span-sections N] [--autonomous-every-sections N --autonomous-sections N] [--evaluation-source SOURCE SEED_BYTES ACTUAL_SECTIONS --evaluation-every-sections N] [--checkpoint PATH --checkpoint-every-sections N] [--output-reading PATH] [--detail-every-sections N] [--warm-parity]".into());
    }
    let seed_bytes = args[1].parse::<usize>()?;
    let sections = args[2].parse::<usize>()?;
    let withhold = args.iter().any(|s| s == "--withhold");
    let situated = args.iter().any(|s| s == "--situated");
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
    let count_flag = |name: &str, default: usize| -> Result<usize, Box<dyn std::error::Error>> {
        Ok(path_flag(name)?.map(str::parse::<usize>).transpose()?.unwrap_or(default))
    };
    let population = path_flag("--population")?.map(str::parse::<u64>).transpose()?.unwrap_or(1 << 16);
    if population == 0 { return Err("the declared full-workload population must be positive".into()); }
    let bounded_map_ring = path_flag("--bounded-map")?.map(str::parse::<usize>).transpose()?;
    let adopt_bounded = args.iter().any(|s| s == "--adopt-bounded-map");
    let passive_mode_ring = path_flag("--passive-mode")?.map(str::parse::<usize>).transpose()?;
    if passive_mode_ring.is_some() && (withhold || local_law.is_none()) {
        return Err("an explicit passive-mode action requires actual native local learning".into());
    }
    let consolidate = args.iter().any(|s| s == "--consolidate");
    let temporal_scores = args.iter().any(|s| s == "--temporal-scores");
    let retain_material = situated || args.iter().any(|s| s == "--retain-material-across-aeons");
    if args.iter().any(|s| s == "--boundary-memory") {
        return Err("the current contact field is outside native boundary-memory admission; material continuation is a separate declared future".into());
    }
    if consolidate && local_law.is_none() {
        return Err("--consolidate requires the declared --local-response law".into());
    }
    let checkpoint_every = count_flag("--checkpoint-every-sections", 1)?;
    let detail_every = count_flag("--detail-every-sections", 1)?;
    let generation_every = count_flag("--generation-every-sections", 1)?;
    let generation_span = count_flag("--generation-span-sections", 1)?;
    let generation_after = count_flag("--generation-after-sections", 0)?;
    let autonomous_every = count_flag("--autonomous-every-sections", 0)?;
    let autonomous_sections = count_flag("--autonomous-sections", 0)?;
    let evaluation_every = count_flag("--evaluation-every-sections", 0)?;
    if (autonomous_every == 0) != (autonomous_sections == 0) {
        return Err("autonomous continuation requires both its positive cadence and section extent".into());
    }
    if checkpoint_every == 0 || detail_every == 0 || generation_every == 0
        || generation_span == 0 || generation_span > generation_every {
        return Err("positive exterior cadences are required; production span cannot exceed its period".into());
    }
    let scheduled_generation = generation_every != 1 || generation_span != 1 || generation_after != 0;
    if situated && (local_law.is_none() || scheduled_generation) {
        return Err("--situated requires --local-response and release before EVERY actual section".into());
    }
    if situated {
        println!("situated_contract release_before_reveal=true target=actual_return next_context=actual_returned_past release_port=exterior_prediction source_cells=actual_return_only actuator_transport=none tolerance=1/16 held_is_separate=true scoring=prequential developer_seen_repository=true cross_reference_code=unsupported");
    }
    let checkpoint_path = path_flag("--checkpoint")?;
    if situated && checkpoint_path.is_none() {
        return Err("--situated requires --checkpoint for its owned publication/capture/ACK boundary".into());
    }
    if situated && checkpoint_path.is_some() && checkpoint_every != 1 {
        return Err("situated durable progress captures each completed learned boundary".into());
    }
    let resume_path = path_flag("--resume-checkpoint")?;
    if bounded_map_ring.is_some() && (!situated || withhold || local_law.is_none() || resume_path.is_none()) {
        return Err("--bounded-map requires an actual situated local continuation from a saved boundary".into());
    }
    if adopt_bounded && (bounded_map_ring.is_none() || checkpoint_path.is_none()
        || args.iter().any(|s| s == "--observe-boundaries")) {
        return Err("--adopt-bounded-map requires --bounded-map, a durable checkpoint and no observer command".into());
    }
    let adopt_situated = args.iter().any(|s| s == "--adopt-situated");
    if adopt_situated && (!situated || resume_path.is_none()) {
        return Err("--adopt-situated requires --situated and an existing learned checkpoint".into());
    }
    let explicit_situated_journal = path_flag("--situated-journal")?;
    let default_situated_journal = checkpoint_path.map(|p| format!("{p}.situated-releases"));
    let situated_journal = explicit_situated_journal.or(default_situated_journal.as_deref());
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
    let field = field(population);
    let mut reference = Reference::new(8, u64::MAX);
    if consolidate {
        reference = reference.with_confidence_transport(&field, 0, LinearLocus::SourcePort(0), LinearLocus::Receiving(1))?;
    }
    if retain_material {
        reference = reference.with_material_continuation();
    }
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
    let mut evaluations = Vec::new();
    for at in args.iter().enumerate().filter_map(|(at, flag)| (flag == "--evaluation-source").then_some(at)) {
        let path = args.get(at + 1).ok_or("missing evaluation source")?;
        let seed = args.get(at + 2).ok_or("missing evaluation seed")?.parse::<usize>()?;
        let count = args.get(at + 3).ok_or("missing evaluation section extent")?.parse::<usize>()?;
        if count == 0 { return Err("evaluation requires a nonempty declared passage".into()); }
        evaluations.push((fs::read(path)?, seed, count));
    }
    if evaluations.is_empty() != (evaluation_every == 0) {
        return Err("evaluation requires both its positive cadence and actual source(s)".into());
    }
    let mut binding = source_binding(&streams);
    if population != 1 << 16 { binding.push_str(&format!("population {population}\n")); }
    if let Some(law) = &local_law {
        binding.push_str(&format!("local-response {} {} {}\n", law.mobility(), law.excursion_squared(), usize::from(local_audit)));
    }
    if consolidate || retain_material || scheduled_generation {
        binding.push_str(&format!("integrated {} {} {} {} {}\n", usize::from(consolidate), usize::from(retain_material), generation_after, generation_every, generation_span));
    }
    if situated { binding.push_str("situated 1\n"); }
    if let Some(ring) = bounded_map_ring { binding.push_str(&format!("bounded-map {ring}\n")); }
    if autonomous_every > 0 || evaluation_every > 0 {
        binding.push_str(&format!("observations {} {} {}\n", autonomous_every, autonomous_sections, evaluation_every));
        binding.push_str(&source_binding(&evaluations));
    }
    println!("run_declaration population={} consolidation={} retain_material={} generation_after_sections={} generation_every_sections={} generation_span_sections={} checkpoint_every_sections={} detail_every_sections={} actual_learning=immediate_after_each_return",
        population, consolidate, retain_material, generation_after, generation_every, generation_span, checkpoint_every, detail_every);
    println!("observation_declaration autonomous_every_sections={} autonomous_sections={} evaluation_every_sections={} evaluation_sources={} temporal_scores={}", autonomous_every, autonomous_sections, evaluation_every, evaluations.len(), temporal_scores);
    if let Some(at) = args.iter().position(|s| s == "--observe-boundaries") {
        let old_path = args.get(at + 1).ok_or("missing earlier observer boundary")?;
        let new_path = args.get(at + 2).ok_or("missing later observer boundary")?;
        let future = args.get(at + 3).ok_or("missing observer source index")?.parse::<usize>()?;
        if withhold || local_law.is_none() { return Err("paired observation requires the original local-response source binding".into()); }
        let old = load_boundary(old_path, &binding, false, false, false, false)?;
        let new = load_boundary(new_path, &binding, false, false, false, false)?;
        return observe_boundaries(&reference, &field, &theta, &entrance, &phases, &streams, old, new, future);
    }
    let mut resumed = resume_path
        .map(|path| load_boundary(path, &binding, withhold, adopt_local, adopt_situated, adopt_bounded))
        .transpose()?;
    let mount_profile = migration_profile::Span::begin("restore.native_mount", None);
    let mut resident = if let Some(saved) = &resumed {
        saved.state.mount(&reference, &field, theta)?
    } else {
        reference.mount_with(&field, &Current::at_rest(&field), theta)?
    };
    drop(mount_profile);
    println!("lifecycle event=resident_mounted restored={} commit={} declaration_rings={} alphabet={} station_aperture={}",
        resume_path.is_some(), resident.constitution().commit(), field.rings().len(), field.alphabet(), phases.aperture());
    let phases = resident
        .admitted()
        .iter()
        .find(|p| p.ring() == phases.ring())
        .cloned()
        .ok_or("restored boundary lost its admitted receiver")?;
    if let Some(ring) = bounded_map_ring {
        if ring != phases.ring() {
            return Err("--bounded-map names this continuation's actual receiving ring".into());
        }
        if adopt_bounded {
            let saved = resumed.as_mut().ok_or("bounded Map migration needs its actual saved cursor")?;
            let start = Instant::now();
            let declaration = bounded_map::migrate(&reference, &mut resident, ring, saved,
                checkpoint_path.expect("bounded migration checkpoint declared"), &binding)?;
            let width_series = declaration.migration.iter().map(|(carrier, coordinate, e)|
                (*carrier, *coordinate, e.numer().bits(), e.denom().bits())).collect::<Vec<_>>();
            println!("bounded_map_migration_capture ring={ring} cursor_stream={} cursor_section={} complete={} commit_before={} commit_after={} native_clock={} B={} migration_parts={} migration_width_series={width_series:?} captured=true same_cursor=true prospective_requests=0 learning_publications=0 elapsed_ns={}",
                saved.stream, saved.section, saved.complete, declaration.before_commit, declaration.commit,
                declaration.release.clock(), declaration.release.radius(), declaration.migration.len(), start.elapsed().as_nanos());
            bounded_map::report_state(&resident, ring, saved.complete, "migration")?;
            println!("bounded_map_migration_only complete={} next_actual_section={} new_source_cells=0 device_learning_ACK=not_issued", saved.complete, saved.complete.checked_add(1).ok_or("section count overflow")?);
            return Ok(());
        }
        if resident.constitution().receiving_map_release(ring)?.is_none() {
            return Err("bounded Map continuation requires its already captured declaration; explicitly adopt it first".into());
        }
    }
    let mut consolidation_held_counts = std::collections::BTreeMap::new();
    // Allocate the complete contemporary declaration after mounting, before
    // prospective actual targets. An existing learned mode is never replaced.
    let mut passive_candidate = passive_mode_ring.map(|ring| {
        let candidate = declared_field::passive_candidate(&field, ring)?;
        let current = resident.constitution();
        let declared = if current.ring_resonator(ring).is_some() {
            current.clone()
        } else { current.clone().with_ring_resonator(&field, ring, candidate.clone())? };
        let bits = u64::try_from(declared.describe_physics().len())?;
        let reserve = DeclarationReserve::allocate(bits)?;
        println!("physical_declaration_allocation ring={ring} bits={bits} allocated_bytes={} candidate_fixed_before_targets=true", reserve.allocated_bytes());
        Ok::<_, Box<dyn std::error::Error>>((ring, candidate, reserve))
    }).transpose()?;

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
        let source_releases = usize::try_from(resident.native_source_releases())?;
        let expected = entered_seed_bits + phases.aperture() * (complete_sections + source_releases);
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
        if situated { println!("situated_adoption historical_source_release_arrivals={} new_predictions_enter_source=false", source_releases); }
        (Some(saved.stream), saved.section)
    } else {
        (None, 0)
    };
    for (stream, (bytes, seed_bytes, sections)) in streams.iter().enumerate() {
        if resume_stream.is_some_and(|previous| stream < previous) {
            continue;
        }
        // A return to an earlier payload is another source block, not another
        // distinct payload. This exterior count never enters the native field.
        let distinct_payloads = streams[..=stream].iter().map(|(b, _, _)| b.as_slice())
            .collect::<std::collections::BTreeSet<_>>().len();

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
            println!("source_begin stream={} distinct_payloads={} source_bytes={} native_seed_bits={} completed_prior_sections={} prior_actual_updates={} material_commit={} material_reinitialized=false",
                stream + 1, distinct_payloads, bytes.len(), seed, complete_sections, if withhold { 0 } else { complete_sections }, resident.constitution().commit());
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
            // The matched untrained reading uses the SAME declared evaluation
            // passages after the first genuine seed and before any actual
            // training comparison. Each fork leaves this parent untouched.
            if complete_sections == 0 && autonomous_every > 0 {
                measured(0, "baseline_autonomous_continuation", || autonomous_continuation(
                    &reference, &resident, &entrance, &phases, 0, autonomous_sections, private, output
                ))?;
            }
            if complete_sections == 0 && evaluation_every > 0 {
                println!("evaluation_baseline updates=0 point=after_first_actual_seed");
                for (index, (bytes, seed, count)) in evaluations.iter().enumerate() {
                    measured(0, "baseline_temporal_evaluation", || temporal_evaluation(
                        &reference, &resident, &entrance, &phases, 0, index + 1, bytes, *seed, *count
                    ))?;
                }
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
            let updates_before = if withhold { 0 } else { complete_sections };
            let produce = complete_sections >= generation_after
                && (complete_sections - generation_after) % generation_every < generation_span;
            let detail = unit % detail_every == 0 || section == 0 || section + 1 == *sections;
            println!("exposure_before unit={} stream={} source_section={} updates={} external_bits={} requested_generation={} material_commit={}",
                unit, stream + 1, section + 1, updates_before, entered_seed_bits + complete_sections * phases.aperture(), produce, resident.constitution().commit());
            let mut situated_section = if situated {
                Some(measured(unit, "situated_refine", || {
                    reference.situated_section(&mut resident, moment, &phases)
                })?)
            } else { None };
            let pending = if let Some(section) = &situated_section {
                section.pending()
            } else {
                measured(unit, "refine", || reference.refine(&mut resident, moment, &phases))?.0
            };
            if bounded_map_ring.is_some() {
                measured(unit, "bounded_map_actual_reference_observation", ||
                    bounded_map::report_pending(&reference, &resident, pending, unit))?;
            }
            let prepared = if produce && !situated {
                Some(measured(unit, "prepare_joint_stream_section", || {
                    reference.prepare_joint_stream_section(&resident, pending, &entrance)
                })?)
            } else { None };
            if let Some(prepared) = &prepared {
                println!("conditional_work unit={} {:?}", unit, prepared.family().conditional_work());
            }
            let precision = if local_law.is_none() {
                Some(precision_family(&reference, &resident, &field, pending, &phases).0)
            } else { None };
            if let Some(section) = &mut situated_section {
                measured(unit, "situated_decide_before_reveal", || {
                    section.decide(&reference, &resident, &entrance).map(|_| ())
                })?;
                let family = section.family().ok_or("situated release has no decision")?;
                situated_receipts::record(situated_journal, &format!("situated_release_sealed unit={} issuer={:?} comparison_commit={} clock={:?} support={:?} decision={:?} word={:?} family_residue={} conditional_work={:?} restored_learned_cursor={:?}",
                    unit, section.pending().resident(), section.issuing_commit(), section.issuing_clock(), family.support(), family.decision(), family.emitted(),
                    text_residue(&format!("{family:?}")), family.conditional_work(), resume_path.map(|_| skip)))?;
                measured(unit, "situated_prediction_release", || {
                    section.release(&reference, &mut resident, &entrance).map(|_| ())
                })?;
            }
            let family = situated_section.as_ref().and_then(|s| s.family())
                .or_else(|| prepared.as_ref().map(|p| p.family()));
            let support = family.map(|f| f.support().len());
            let generated = family.and_then(|f| f.emitted()).map(<[usize]>::to_vec);
            if produce {
                println!("prediction unit={} updates_before={} support={} released={} output_bytes_before={} output_residue_bits_before={}", unit, updates_before, support.unwrap(), generated.is_some(), decoded.len(), residue.len());
                if !private { println!("prediction_word unit={} actual_generated={:?}", unit, generated); }
            }
            let emission = if let Some(prepared) = prepared {
                measured(unit, "commit_joint_section", || reference.commit_joint_section(&mut resident, prepared, &entrance))?.emission
            } else { None };
            let emitted = if let Some(receipt) = emission {
                measured(unit, "finish_emission_ACK", || {
                    finish_emission(&reference, &mut resident, &entrance, pending, receipt)
                })?;
                true
            } else { situated && generated.is_some() };
            if emitted {
                released += 1;
                residue.extend(generated.clone().ok_or("emission has no complete native word")?);
                while residue.len() >= u8::BITS as usize {
                    let byte = residue[..u8::BITS as usize]
                        .iter()
                        .fold(0u8, |value, &bit| (value << 1) | bit as u8);
                    decoded.push(byte);
                    residue.drain(..u8::BITS as usize);
                }
            } else {
                if produce { held += 1; }
                // A held gap breaks adjacency; never join glyphs across an unproduced region.
                if !residue.is_empty() {
                    separated_residues.push((complete_sections, std::mem::take(&mut residue)));
                }
            }
            let actual = packet(&field, &entrance, actual_values);
            if let Some(situated_step) = &mut situated_section {
                measured(unit, "situated_actual_return_ACK", || situated_step.receive(&reference, &mut resident, &actual))?;
                let agreement = generated.as_ref().map(|word| word.iter().zip(actual_values).map(|(a,b)| a == b).collect::<Vec<_>>());
                let outcome = match &agreement {
                    None => "Held",
                    Some(series) if series.iter().all(|a| *a) => "ReleasedAgree",
                    Some(_) => "ReleasedDisagree",
                };
                situated_receipts::record(situated_journal, &format!("situated_return unit={} outcome={} agreement_series={:?} ingress_cursor={} learned_cursor={} actual_bits={} source_span_bits={:?} held_before_native_reveal=true",
                    unit, outcome, agreement, unit, if withhold { 0 } else { complete_sections }, actual_values.len(),
                    (seed + section * phases.aperture())..(seed + (section + 1) * phases.aperture())))?;
            } else {
                measured(unit, "actual_return_ACK", || actual_return(&reference, &mut resident, pending, &actual))?;
            }
            if withhold {
                // Withhold before comparison: no Arrived teaching path is left for a later close.
                if let Some(section) = &mut situated_section { section.withhold(&reference, &mut resident)?; }
                else { reference.discard(&mut resident, Handle::Pending(pending))?; }
            } else {
                let material = resident.constitution().clone();
                let had_codec = material.receiving_precision_mesh(phases.ring()).is_some();
                let (staged, comparison) = if let Some(section) = &mut situated_section {
                    (None, measured(unit, "situated_compare_actual", || section.compare(&reference, &mut resident, &actual))?)
                } else {
                    let (staged, comparison) = measured(unit, "compare_actual", || reference.compare(&mut resident, pending, &actual))?;
                    (Some(staged), comparison)
                };
                if temporal_scores || situated {
                    report_temporal_score("train", unit, updates_before, &material, &comparison, phases.ring())?;
                }
                let reached_pair = comparison.deposit.factors().iter().any(|step| {
                    matches!(&step.gradient, FactorGradient::PairPort {outputs,current,earlier,..}
                        if outputs.iter().chain(current).chain(earlier).flatten().any(|x|!x.is_zero()))
                });
                reached_pair_sections += usize::from(reached_pair);
                let source_before = resident.moment(moment).ok_or("source lost")?.clone();
                let current_before = resident.current().clone();
                let carry_before = resident.carried().cloned();
                let full_hold_before = if local_law.is_none() {
                    Some((reference.read(&resident)?, format!("{resident:?}")))
                } else {
                    None
                };
                if let Some(law) = &local_law {
                    let audit = if local_audit {
                        LocalResponseAuditRequest::SameTarget
                    } else {
                        LocalResponseAuditRequest::NotRequested
                    };
                    let publication = if let Some(situated_step) = &mut situated_section {
                        let context = holonics::hnn::reference::CaptureContext::declare(
                            "athena-source-boundary-1".into(),
                            format!("binding={binding:?} stream={stream} section={} complete={} seed_bits={entered_seed_bits} pair_sections={reached_pair_sections} released={released} held={held} decoded={decoded:?} residue={residue:?} fragments={separated_residues:?}", section + 1, complete_sections + 1).into_bytes(),
                        )?;
                        let staged = situated_step.staged().ok_or("situated actual comparison lost its staged handle")?;
                        let mode_action = if let Some((ring, material, _)) = &passive_candidate
                            && resident.constitution().resonator(*ring).is_none() {
                            if let Ok(port) = reference.reached_mode_port(&resident, staged, *ring) {
                                Some(reference.prepare_reached_mode(&resident, &port, material.clone())?)
                            } else {
                                println!("physical_mode_ineligible unit={unit} ring={ring} actual_reached_port_admitted=false ordinary_learning=true");
                                None
                            }
                        } else { None };
                        let (next, publication, acknowledgment, birth) = measured(unit, "situated_publish_capture_ACK", || {
                            let (awaiting, birth) = if let Some(candidate) = &mode_action {
                                let (_, _, reserve) = passive_candidate.as_mut().expect("declared passive candidate");
                                let (awaiting, birth) = situated_step.respond_locally_with_reached_mode_capturable(
                                    &reference, resident, candidate, field.sources()[0], context, law, audit,
                                    consolidate, reserve, arithmetic,
                                ).map_err(|failed| format!("unpublished situated passive response: {}", failed.reason))?;
                                (awaiting, Some(birth))
                            } else {
                                (situated_step.respond_locally_capturable(&reference, resident,
                                    field.sources()[0], context, law, audit, consolidate, arithmetic)
                                    .map_err(|failed| format!("unpublished situated response: {}", failed.reason))?, None)
                            };
                            let captured = awaiting.try_capture(|image| {
                                save_boundary(checkpoint_path.expect("situated checkpoint declared"), &BoundaryCheckpoint {
                                    stream, section: section + 1, complete: complete_sections + 1,
                                    seed_bits: entered_seed_bits, pair_sections: reached_pair_sections,
                                    released, held, decoded: decoded.clone(), residue: residue.clone(),
                                    fragments: separated_residues.clone(),
                                    state: NativeCheckpoint::Publication(image.clone()),
                                }, &binding, withhold)
                            }).map_err(|failed| format!("situated capture incomplete: {:?}", failed.error()))?;
                            let (next, publication, acknowledgment) = captured.acknowledge(|image| acknowledge(image))
                                .map_err(|failed| format!("situated continuation ACK incomplete: {:?}", failed.error()))?;
                            Ok::<_, String>((next, publication, acknowledgment, birth))
                        })?;
                        resident = next;
                        situated_step.acknowledge_capture(&acknowledgment)?;
                        if let Some(birth) = &birth { report_mode_birth(unit, birth); }
                        publication
                    } else { measured(unit, "respond_locally", || {
                        if let Some((ring, material, reserve)) = &mut passive_candidate
                            && resident.constitution().resonator(*ring).is_none() {
                            if let Ok(port) = reference.reached_mode_port(&resident, staged.expect("ordinary comparison staged"), *ring) {
                                let candidate = reference.prepare_reached_mode(&resident, &port, material.clone())?;
                                let published = reference.respond_locally_with_reached_mode_realized(
                                    &mut resident, &candidate, law, consolidate, audit, reserve, arithmetic,
                                )?;
                                report_mode_birth(unit, &published.birth);
                                return Ok(published.ordinary);
                            }
                            println!("physical_mode_ineligible unit={unit} ring={ring} actual_reached_port_admitted=false ordinary_learning=true");
                        }
                        if consolidate {
                            reference.respond_locally_consolidating_realized(
                                &mut resident,
                                staged.expect("ordinary comparison staged"),
                                law,
                                audit,
                                arithmetic,
                            )
                        } else {
                            reference.respond_locally_realized(
                                &mut resident,
                                staged.expect("ordinary comparison staged"),
                                law,
                                audit,
                                arithmetic,
                            )
                        }
                    })? };
                    if let Some((ring, _, _)) = &passive_candidate
                        && resident.constitution().ring_resonator(*ring).is_some()
                    {
                        let carry=resident.carried().ok_or("physical publication lost native carry")?;
                        let state=carry.change.resonators.get(*ring).and_then(Option::as_ref);
                        let momentum=carry.resonator_momenta.get(*ring).and_then(Option::as_ref);
                        let energy=holonics::hnn::word::PowerForm::read(&field,resident.constitution(),resident.current())?
                            .resonator_power(&carry.change)?;
                        println!("physical_mode_motion unit={unit} ring={ring} state_present={} nonzero_state={} nonzero_momentum={} positive_stored_energy={}",
                            state.is_some(),state.is_some_and(|s|s.iter().flatten().any(|q|!q.is_zero())),
                            momentum.is_some_and(|m|m.iter().any(|q|!q.is_zero())),energy>Rat::zero());
                    }
                    if let Some(ring) = bounded_map_ring {
                        bounded_map::report_publication(&resident, ring, unit, &publication.response, &mut consolidation_held_counts)?;
                    }
                    let tree_steps = u64::try_from(
                        comparison
                            .deposit
                            .landmarks()
                            .iter()
                            .filter(|s| s.ring == phases.ring())
                            .count(),
                    )?;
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
                    let audit_status = match &publication.audit {
                        LocalResponseAudit::NotRequested => "not_requested",
                        LocalResponseAudit::Deferred { .. } => "deferred",
                        LocalResponseAudit::Completed { .. } => "completed",
                    };
                    println!(
                        "local_publication unit={} commit={} mobility={} excursion_squared={} audit={} landmarks={} receiving={} pair_reached={} pair_moved={} material_bits={} loci={:?}",
                        unit,
                        publication.response.commit,
                        law.mobility(),
                        law.excursion_squared(),
                        audit_status,
                        publication.response.landmarks,
                        publication.response.receiving,
                        reached_pair,
                        material.pair_port(0, 1) != resident.constitution().pair_port(0, 1),
                        publication.response.bits,
                        publication.response.loci
                    );
                    println!(
                        "consolidation unit={} reading={:?}",
                        unit, publication.response.consolidation
                    );
                    if detail {
                        for family in &publication.response.families {
                            println!(
                                "local_family unit={} locus={:?} family={:?} quadrance={} requested={} applied={} disposition={:?} actual_delta={:?}",
                                unit,
                                family.locus,
                                family.family,
                                family.quadrance,
                                family.requested_step,
                                family.applied_step,
                                family.disposition,
                                family.actual_delta
                            );
                        }
                        println!(
                            "local_material unit={} work={:?} carries={:?} released={:?}",
                            unit,
                            publication.response.material_work,
                            publication.response.carries,
                            publication.response.released
                        );
                    }
                    if let LocalResponseAudit::Deferred {
                        reason,
                        attempted_work,
                    } = &publication.audit
                    {
                        println!(
                            "local_audit_deferred unit={} completed_material=true reason={:?} attempted_work={:?}",
                            unit, reason, attempted_work
                        );
                    }
                } else {
                    let precision = precision
                        .as_ref()
                        .ok_or("missing certified precision family")?;
                    let observation_start = Instant::now();
                    let returned = measured(unit, "deposit_full_precision", || {
                        if trace_unit.is_some_and(|selected| selected == unit) {
                            reference.deposit_with_receiving_precision_observed(&mut resident, staged.expect("ordinary comparison staged"), &comparison, precision,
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
                                staged.expect("ordinary comparison staged"),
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
                            println!(
                                "full_candidate unit={} cell={:?} prior_moving={} refusal={:?} certified={} retained_bits={} attempted_eta_numerator_bits={} attempted_eta_denominator_bits={}",
                                complete_sections + 1,
                                candidate.cell,
                                candidate.prior_moving,
                                candidate.refusal,
                                candidate.certificate.is_some(),
                                candidate.retained_bits,
                                candidate.eta.numer().bits(),
                                candidate.eta.denom().bits()
                            );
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
                        let (handles_before, state_before) = full_hold_before
                            .as_ref()
                            .ok_or("missing full-precision hold observation")?;
                        assert_eq!(&format!("{resident:?}"), state_before);
                        assert_eq!(&reference.read(&resident)?, handles_before);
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
            let completed = complete_sections + 1;
            let updates_after = if withhold { 0 } else { completed };
            if autonomous_every > 0 && completed % autonomous_every == 0 {
                measured(unit, "autonomous_continuation", || autonomous_continuation(
                    &reference, &resident, &entrance, &phases, updates_after, autonomous_sections, private, output
                ))?;
            }
            if evaluation_every > 0 && completed % evaluation_every == 0 {
                for (index, (bytes, seed, count)) in evaluations.iter().enumerate() {
                    measured(unit, "temporal_evaluation", || temporal_evaluation(
                        &reference, &resident, &entrance, &phases, updates_after, index + 1, bytes, *seed, *count
                    ))?;
                }
            }
            let elapsed_ns = start.elapsed().as_nanos();
            let unit_report = format!(
                "unit={} support={} released={} held={} elapsed_ns={} source_cells={} source_pairs={} commit={}",
                complete_sections + 1,
                support.map_or_else(|| "unrequested".to_owned(), |n| n.to_string()),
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
            let external_bits = entered_seed_bits + complete_sections * phases.aperture();
            let exposure_report = format!("exposure_after unit={} stream={} source_section={} actual_updates={} source_breadth={} source_blocks={} external_whole_bytes={} external_residue_bits={} compared_actual_bits={} generated_sections={} held_sections={} output_whole_bytes={} output_residue_bits={} output_separated_fragments={} material_commit={}",
                complete_sections, stream + 1, section + 1, if withhold { 0 } else { complete_sections }, distinct_payloads, stream + 1,
                external_bits / u8::BITS as usize, external_bits % u8::BITS as usize,
                if withhold { 0 } else { complete_sections * phases.aperture() }, released, held, decoded.len(), residue.len(), separated_residues.len(), resident.constitution().commit());
            let boundary_started = Instant::now();
            let boundary_due = complete_sections % checkpoint_every == 0
                || section + 1 == *sections || stop_after == Some(complete_sections);
            if boundary_due {
            if let Some(path) = checkpoint_path.filter(|_| !situated || withhold) {
                let state = NativeCheckpoint::Construction(reference.continuing_construction(&resident, field.sources()[0])?);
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
            }
            if let Some(section) = &situated_section {
                // The native state/cursor replacement precedes any fallible
                // outward learning ACK. Runtime and durable progress stay explicit.
                situated_receipts::record(situated_journal, &format!("situated_learning_ACK unit={} ingress_cursor={} learned_cursor={} progress={:?} native_durable={} handles_checkpointed=false", unit, complete_sections,
                    if section.progress().learned { complete_sections } else { 0 }, section.progress(), checkpoint_path.is_some() && boundary_due))?;
            }
            if boundary_due || produce {
                keep_reading(output, &decoded, &residue, &separated_residues, held)?;
            }
            let boundary_io_ns = boundary_started.elapsed().as_nanos();
            // With per-unit checkpoints, outward completed-unit reporting follows
            // the synchronized whole-current/cursor/output replacement.
            println!("{unit_report}");
            println!("{exposure_report}");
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
        println!("source_end stream={} complete_actual_sections={} cumulative_actual_updates={} output_whole_bytes={} unresolved_output_bits={} held_sections={} material_commit={}",
            stream + 1, complete_sections, if withhold { 0 } else { complete_sections }, decoded.len(), residue.len(), held, resident.constitution().commit());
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
        if held > 0 || scheduled_generation {
            println!("held or unrequested source regions remain unglued; no whole UTF8 reading issued");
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
        let complete = reference.continuing_construction(&resident, field.sources()[0])?;
        let decoded = holonics::hnn::reference::ContinuingConstruction::from_text(&complete.to_text())?;
        let mut fork = reference.mount_construction(
            &field, &Current::at_rest(&field), Constitution::initial(&field, 1 << 40)?, &decoded,
        )?;
        if reference.continuing_construction(&fork, field.sources()[0])? != complete {
            return Err("complete cold native construction equality failed".into());
        }
        let fork_moment = fork.moments().next().ok_or("fork lost source")?;
        let live_moment = moment.as_ref().ok_or("source lost")?;
        let live_pending = reference.refine(&mut resident, live_moment, &phases)?.0;
        let fork_pending = reference.refine(&mut fork, &fork_moment, &phases)?.0;
        let live_family =
            reference.prepare_joint_stream_section(&resident, live_pending, &entrance)?;
        let fork_family = reference.prepare_joint_stream_section(&fork, fork_pending, &entrance)?;
        if live_family.family() != fork_family.family()
            || resident.current() != fork.current()
            || resident.carried() != fork.carried()
            || resident.constitution() != fork.constitution()
            || resident.moment(live_moment) != fork.moment(&fork_moment)
        {
            return Err("complete warm native source/current/material/family parity failed".into());
        }
        reference.discard(&mut resident, Handle::Pending(live_pending))?;
        reference.discard(&mut fork, Handle::Pending(fork_pending))?;
        if reference.continuing_construction(&resident, field.sources()[0])?
            != reference.continuing_construction(&fork, field.sources()[0])? {
            return Err("complete later cold native construction equality failed".into());
        }
        println!("complete_warm_native_source_current_material_family_parity=PASS");
        println!("complete_cold_construction_later_native_current_carry_family_parity=PASS");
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
    run_with_arithmetic(
        &mut holonics::hnn::constitution::response::realization::HostLocalResponseArithmetic,
    )
}
