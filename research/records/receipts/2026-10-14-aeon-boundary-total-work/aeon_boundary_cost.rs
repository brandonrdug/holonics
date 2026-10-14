// Exterior measurement of accepted aeon-boundary public library paths only.
// No production law changes, input archive, counterfactual teacher or predicted motion.
use holonics::compression::landmark::context::{BaseMeasure, StopPrior};
use holonics::geometry::{RatVec3, screw::ScrewGenerator};
use holonics::hnn::constitution::ContinuingState;
use holonics::hnn::field::{CribDeclaration, ReceiverDeclaration, RingDeclaration};
use holonics::hnn::word::{
    ReceptionCarry,
    work::{self, WorkRead},
};
use holonics::hnn::{
    Constitution, Current, Encoded, ExecutionPort, Field, FieldDeclaration, Handle, MomentId,
    Reference, Resident,
};
use holonics::holarchy::terrain::{CyclicLaw, KnownTruth};
use holonics::ratio::{Rat, integer, linear::ExactRatMatrix, rat, work::ExactWork};
use num_traits::{One, Zero};
use std::{collections::BTreeMap, hint::black_box, time::Instant};

// Two native source rings and two actual receiving ports. Their independent
// physical laws are retained when the quiet receiver hears only the first.
// This is a boundary-representation control, not an authored task predictor.
fn fixture() -> (Field, Constitution, Reference, Resident, MomentId) {
    let ring = || RingDeclaration {
        period: 2,
        screw: ScrewGenerator::new(RatVec3::from_i64(0, 0, 1), RatVec3::zero()),
        placements: (0..2)
            .map(|node| FieldDeclaration::quarter_turn(node, 2))
            .collect(),
        lock: vec![0],
        reflector: vec![0, 1],
        admittance: integer(2),
        initial: 0,
    };
    let declaration = FieldDeclaration {
        rings: vec![ring(), ring()],
        contacts: Vec::new(),
        loops: Vec::new(),
        sources: vec![0, 1],
        offsets: vec![1],
        alphabet: 2,
        step: integer(1),
        exponent_grain: 1,
        receivers: (0..2)
            .map(|ring| ReceiverDeclaration {
                ring,
                aperture: 1,
                tolerance: rat(1, 16),
                depth: 2,
                prior: StopPrior::half(),
                mass: 1,
                base: BaseMeasure::Even,
                receiving_prior: 0,
            })
            .collect(),
        crib: CribDeclaration {
            window: 16,
            offset: 1,
        },
        population: 1 << 16,
        lattice: Default::default(),
    }
    .by_lattice_rule();
    let field = Field::declare(declaration).unwrap();
    assert!(
        field.word_lattice().is_some(),
        "the consumer uses a declared production lattice"
    );
    let mut opening = Constitution::initial(&field, u64::MAX).unwrap();
    for ring in 0..2 {
        let n = field.ring(ring).width();
        let zero = ExactRatMatrix::zero(n, n).unwrap();
        // H H^T = 2 I, hence the passive Cayley image is zero on
        // ring 1; ring 0 is the identity. Both solves are exact dyadic
        // points of the ordinary declared Word chart, with no test override.
        let passive = if ring == 0 {
            zero.clone()
        } else {
            ExactRatMatrix::shaped(
                n,
                n,
                (0..n)
                    .map(|i| {
                        (0..n)
                            .map(|j| {
                                if i / 2 != j / 2 {
                                    Rat::zero()
                                } else if i % 2 == 1 && j % 2 == 1 {
                                    -Rat::one()
                                } else {
                                    Rat::one()
                                }
                            })
                            .collect()
                    })
                    .collect(),
            )
            .unwrap()
        };
        opening = opening
            .with_element(
                ring,
                passive,
                zero,
                vec![(vec![Rat::zero(); n], vec![Rat::zero(); n]); n],
            )
            .unwrap();
    }
    let reference = Reference::new(16, u64::MAX).with_boundary_memory();
    let mut resident = reference
        .mount_with(&field, &Current::at_rest(&field), opening.clone())
        .unwrap();
    let truth = KnownTruth::cyclic(CyclicLaw::Line, 1, 0, 1, field.population() as usize).unwrap();
    let encoded = Encoded::identity(&truth, &field).unwrap().remove(0);
    let (moment, _) = reference
        .ingest(&mut resident, None, &encoded.part(0..1).unwrap())
        .unwrap();
    let phases = resident.admitted()[0].clone();
    let (pending, _) = reference.refine(&mut resident, &moment, &phases).unwrap();
    reference
        .discard(&mut resident, Handle::Pending(pending))
        .unwrap();
    assert!(
        resident.carried().unwrap().change.storage[1]
            .iter()
            .any(|x| !x.is_zero()),
        "the unopened interior is actually nonzero, supplied by the same actual source intake"
    );
    let (_, arrival) = reference
        .ingest(
            &mut resident,
            Some(&moment),
            &encoded.part(1..encoded.len()).unwrap(),
        )
        .unwrap();
    assert!(arrival.forward.carry_out);
    (field, opening, reference, resident, moment)
}

struct Stage {
    ns: u128,
    owners: WorkRead,
}

fn timed<T>(
    stages: &mut BTreeMap<&'static str, Stage>,
    name: &'static str,
    f: impl FnOnce() -> T,
) -> T {
    let owners = work::read();
    let start = Instant::now();
    let value = f();
    let ns = start.elapsed().as_nanos();
    stages.insert(
        name,
        Stage {
            ns,
            owners: work::read().since(owners).unwrap(),
        },
    );
    value
}

fn quote(value: &str) -> String {
    let mut result = String::from("\"");
    for c in value.chars() {
        match c {
            '"' => result.push_str("\\\""),
            '\\' => result.push_str("\\\\"),
            '\n' => result.push_str("\\n"),
            '\r' => result.push_str("\\r"),
            '\t' => result.push_str("\\t"),
            c if c.is_control() => result.push_str(&format!("\\u{:04x}", c as u32)),
            c => result.push(c),
        }
    }
    result.push('"');
    result
}

fn owners_json(w: WorkRead) -> String {
    format!(
        "{{\"material_cut_attempts\":{},\"material_cuts\":{},\"word_open_attempts\":{},\"words_opened\":{},\"junction_attempts\":{},\"junctions\":{},\"full_ticks\":{},\"return_attempts\":{},\"returns\":{},\"overflowed\":{}}}",
        w.material_cut_attempts,
        w.material_cuts,
        w.word_open_attempts,
        w.words_opened,
        w.junction_attempts,
        w.junctions,
        w.full_ticks,
        w.return_attempts,
        w.returns,
        w.overflowed
    )
}

fn numerical_json(w: &ExactWork) -> String {
    format!(
        "{{\"additions\":{},\"multiplications\":{},\"divisions\":{},\"entries_written\":{},\"cumulative_bits\":{},\"peak_bits\":{},\"resident_entries\":{},\"dependency_span\":{}}}",
        w.additions,
        w.multiplications,
        w.divisions,
        w.entries_written,
        w.cumulative_bits,
        w.peak_bits,
        w.resident_entries,
        w.dependency_span
    )
}

fn carry_width(carry: &ReceptionCarry) -> (u64, u64, u64) {
    // The accepted unloaded/no-contact domain has exactly the storage coordinates.
    assert!(carry.change.arrivals.is_empty() && carry.change.states.is_empty());
    assert!(carry.change.resonators.iter().all(Option::is_none));
    assert!(carry.conductances.is_empty() && carry.momenta.is_empty());
    assert!(carry.resonator_momenta.iter().all(Option::is_none));
    assert!(carry.contact_feedback.is_none());
    let mut sum = 0;
    let mut peak = 0;
    let mut count = 0;
    for value in carry.change.storage.iter().flatten() {
        let width = value.numer().bits() + value.denom().bits();
        sum += width;
        peak = peak.max(width);
        count += 1;
    }
    (count, sum, peak)
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    assert_eq!(args.len(), 3, "arm and quiet horizon");
    let arm = &args[1];
    assert!(arm == "immediate" || arm == "deferred");
    let ticks: u64 = args[2].parse().unwrap();
    assert!([0, 1, 2, 5, 16, 64, 256, 1024].contains(&ticks));
    let all_start = Instant::now();
    let mut stages = BTreeMap::new();
    let (field, opening, reference, mut origin, old_moment) =
        timed(&mut stages, "fixture", fixture);
    let family = vec![origin.admitted()[0].clone()];
    let close = timed(&mut stages, "close_construct_check", || {
        reference.close_aeon(&mut origin, &family).unwrap()
    });
    assert!(
        close
            .forward
            .present()
            .unwrap()
            .collapse
            .released
            .is_empty()
    );
    assert!(origin.has_boundary_memory());
    let origin_bits = origin.state_bits();
    let mut resident = timed(&mut stages, "fork_copy", || origin.fork().unwrap());
    let moment = resident.reissued(old_moment).unwrap();
    drop(origin);
    let original_count = resident.moment(&moment).unwrap().cells();
    let source_lift = resident.current().clone();
    let early = timed(&mut stages, "early_reopen", || {
        if arm == "immediate" {
            reference.reopen_boundary_current(&mut resident).unwrap()
        } else {
            ExactWork::nothing()
        }
    });
    let before_bits = resident.state_bits();
    let reading = timed(&mut stages, "quiet_and_implicit_observation", || {
        reference
            .advance_boundary_current(&mut resident, ticks)
            .unwrap()
    });
    assert_eq!(
        reading.native_ticks,
        if arm == "immediate" { ticks } else { 0 }
    );
    assert_eq!(
        stages["quiet_and_implicit_observation"].owners.full_ticks,
        reading.native_ticks
    );
    assert_eq!(resident.current(), &source_lift);
    assert_eq!(resident.moment(&moment).unwrap().cells(), original_count);
    let after_bits = resident.state_bits();
    let observation = timed(&mut stages, "explicit_zero_tick_observation", || {
        reference
            .advance_boundary_current(&mut resident, 0)
            .unwrap()
    });
    assert_eq!(observation.faces, reading.faces);
    assert_eq!(observation.physical_ticks, [reading.physical_ticks[1]; 2]);
    assert_eq!(observation.native_ticks, 0);
    let saved = timed(&mut stages, "cold_capture_check", || {
        resident.continuing_state(0).unwrap()
    });
    let (parsed, saved_bytes) = timed(&mut stages, "cold_encode_parse", || {
        let text = saved.to_text();
        (ContinuingState::from_text(&text).unwrap(), text.len())
    });
    assert_eq!(parsed, saved);
    let mut cold = timed(&mut stages, "cold_mount_rebuild_check", || {
        reference
            .mount_continued(&field, &Current::at_rest(&field), opening, &parsed)
            .unwrap()
    });
    assert_eq!(cold.continuing_state(0).unwrap(), saved);
    let cold_reopen = timed(&mut stages, "cold_reopen", || {
        reference.reopen_boundary_current(&mut cold).unwrap()
    });
    let late = timed(&mut stages, "late_reopen", || {
        reference.reopen_boundary_current(&mut resident).unwrap()
    });
    assert_eq!(cold.carried(), resident.carried());
    assert_eq!(cold.current(), resident.current());
    assert_eq!(cold.constitution(), resident.constitution());
    let (coordinate_count, rational_sum_bits, rational_peak_bits) =
        carry_width(resident.carried().unwrap());
    let reopened = format!("{:?}", resident.carried().unwrap());
    let reopened_state = resident.continuing_state(0).unwrap().to_text();
    let reopened_bits = resident.state_bits();
    let next = timed(&mut stages, "later_source_construction", || {
        let truth = KnownTruth::cyclic(CyclicLaw::Line, 2, 17, 1, 1).unwrap();
        Encoded::identity(&truth, &field).unwrap().remove(0)
    });
    let arrival = timed(&mut stages, "actual_later_ingress", || {
        reference
            .ingest(&mut resident, Some(&moment), &next)
            .unwrap()
            .1
    });
    let cold_moment = cold.moments().next().unwrap();
    let cold_arrival = timed(&mut stages, "cold_actual_later_ingress", || {
        reference
            .ingest(&mut cold, Some(&cold_moment), &next)
            .unwrap()
            .1
    });
    assert_eq!(arrival, cold_arrival);
    assert_eq!(resident.carried(), cold.carried());
    assert_eq!(resident.current(), cold.current());
    assert_eq!(resident.address(), cold.address());
    assert_eq!(
        resident.moment(&moment).unwrap().cells(),
        original_count + 1
    );
    assert!(!resident.has_boundary_memory());
    let timed_work_through_parity_ns = all_start.elapsed().as_nanos();
    let primary_names = [
        "fixture",
        "close_construct_check",
        "fork_copy",
        "early_reopen",
        "quiet_and_implicit_observation",
        "explicit_zero_tick_observation",
        "late_reopen",
        "later_source_construction",
        "actual_later_ingress",
    ];
    let primary_ns: u128 = primary_names.iter().map(|name| stages[name].ns).sum();
    let cold_names = [
        "cold_capture_check",
        "cold_encode_parse",
        "cold_mount_rebuild_check",
        "cold_reopen",
        "cold_actual_later_ingress",
    ];
    let cold_ns: u128 = cold_names.iter().map(|name| stages[name].ns).sum();
    let stage_json: Vec<_> = stages
        .iter()
        .map(|(name, s)| {
            format!(
                "{}:{{\"ns\":{},\"owners\":{}}}",
                quote(name),
                s.ns,
                owners_json(s.owners)
            )
        })
        .collect();
    let signature = format!(
        "{{\"faces\":{},\"physical_ticks\":{},\"source_lift\":{},\"reopened_carry\":{},\"reopened_state\":{},\"arrival_forward\":{},\"arrival_order\":{},\"arrival_detail\":{},\"final_carry\":{},\"final_source_current\":{},\"final_address\":{},\"final_moment\":{},\"source_cells\":[{},{}]}}",
        quote(&format!("{:?}", reading.faces)),
        quote(&format!("{:?}", reading.physical_ticks)),
        quote(&format!("{:?}", reading.source_lift)),
        quote(&reopened),
        quote(&reopened_state),
        quote(&format!("{:?}", arrival.forward)),
        quote(&format!("{:?}", arrival.order)),
        quote(&format!("{:?}", arrival.receipt.detail)),
        quote(&format!("{:?}", resident.carried())),
        quote(&format!("{:?}", resident.current())),
        quote(&format!("{:?}", resident.address())),
        quote(&format!("{:?}", resident.moment(&moment).unwrap())),
        original_count,
        resident.moment(&moment).unwrap().cells()
    );
    let result = format!(
        "{{\"arm\":{},\"horizon\":{},\"primary_stage_sum_ns\":{},\"cold_stage_sum_ns\":{},\"timed_work_through_parity_ns\":{},\"unassigned_within_timer_ns\":{},\"stages\":{{{}}},\"state_bits\":{{\"closed_fold\":{},\"before_quiet\":{},\"after_quiet\":{},\"after_reopen\":{}}},\"saved_text_bytes\":{},\"reopened_coordinate_count\":{},\"rational_sum_bits\":{},\"rational_peak_bits\":{},\"numeric_work\":{{\"close\":{},\"early_reopen\":{},\"quiet\":{},\"observation\":{},\"late_reopen\":{},\"cold_reopen\":{}}},\"cold_state_and_arrival_parity\":true,\"signature\":{}}}",
        quote(arm),
        ticks,
        primary_ns,
        cold_ns,
        timed_work_through_parity_ns,
        timed_work_through_parity_ns - primary_ns - cold_ns,
        stage_json.join(","),
        origin_bits,
        before_bits,
        after_bits,
        reopened_bits,
        saved_bytes,
        coordinate_count,
        rational_sum_bits,
        rational_peak_bits,
        numerical_json(&close.receipt.work),
        numerical_json(&early),
        numerical_json(&reading.work),
        numerical_json(&observation.work),
        numerical_json(&late),
        numerical_json(&cold_reopen),
        signature
    );
    println!("{}", black_box(result));
}
