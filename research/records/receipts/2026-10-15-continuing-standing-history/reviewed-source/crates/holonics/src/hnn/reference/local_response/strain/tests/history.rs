//! One continuing native Reference history, never fresh target arms.
//! Refs #73, #62. Test-only observations do not change the accepted response law.
//! A no-turn result is an outcome, not a reason to change its target or rate.

use super::*;
use crate::hnn::constitution::{Carrier, FactorGradient, Family, Locus, gamma_length};
use crate::hnn::propagation::element_material;
use crate::ratio::algebraic::ExactInterval;

fn remainder(theta: &Constitution, locus: Locus, carrier: Carrier, index: usize) -> Rat {
    theta
        .carried_remainders()
        .into_iter()
        .find(|(l, c, i, _)| *l == locus && *c == carrier && *i == index)
        .map_or_else(Rat::zero, |(_, _, _, x)| x)
}

fn refusal_intervals(attained: &ExactInterval) {
    use crate::holon::deposition::strictly_better;
    let a = attained.lower.clone();
    let b = attained.upper.clone();
    assert!(a <= b);
    // One bit is only an exterior predicate-control span if the attained code
    // is a point. These intervals never become a teacher or native gate reading.
    let w = if a < b { &b - &a } else { Rat::one() };
    let equal = attained.clone();
    let touching = ExactInterval {
        lower: &a - &w,
        upper: a.clone(),
    };
    let overlapping = ExactInterval {
        lower: &a - &w / rat(2, 1),
        upper: &a + &w / rat(2, 1),
    };
    assert!(!strictly_better(attained, &equal));
    assert!(!strictly_better(attained, &touching));
    assert!(!strictly_better(attained, &overlapping));
    println!(
        "history_interval_refusals attained={attained:?} equal={equal:?} touching={touching:?} overlapping={overlapping:?} predicate_only=true"
    );
}

fn enter_same_source(reference: &Reference, resident: &mut Resident, moment: &mut MomentId) {
    let field = resident.field.clone();
    let source = encoded(&field, &[0, 2, 0]);
    let mut at = 0;
    while at < source.len() {
        let (id, received) = reference
            .ingest(
                resident,
                Some(moment),
                &source.part(at..source.len()).unwrap(),
            )
            .unwrap();
        *moment = id;
        assert!(received.forward.cells > 0 || received.forward.carry_out);
        at += received.forward.cells;
        if received.forward.carry_out {
            let admitted = resident.admitted().to_vec();
            let before = resident.constitution.commit();
            reference.close_aeon_observed(resident, &admitted).unwrap();
            println!(
                "history_aeon_close commit_before={before} commit_after={} source_moment_retained=true",
                resident.constitution.commit()
            );
        }
    }
}

// Exterior test transport only. The validation harness owns filesystem custody;
// no filesystem/process API or exception is introduced inside HNN (guard 7).
fn emit_boundary(resident: &Resident, arrivals: usize) {
    let saved = resident.continuing_state(0).unwrap();
    let text = format!("test-history-arrivals {arrivals}\n{}", saved.to_text());
    println!(
        "history_state_begin arrival={arrivals}\n{text}\nhistory_state_end arrival={arrivals}"
    );
}

fn read_boundary() -> String {
    let mut text = String::new();
    std::io::Read::read_to_string(&mut std::io::stdin().lock(), &mut text).unwrap();
    text
}

#[test]
fn one_continuing_reference_reports_release_retention_and_any_natural_turn() {
    // Four is a development observation count, not a clock or threshold law.
    // A later invocation may continue this SAME saved native state under a new
    // measured work partition; no completed arrival is replayed.
    let steps: usize = std::env::var("HOLONICS_STRAIN_HISTORY_STEPS")
        .map(|v| v.parse().unwrap())
        .unwrap_or(4);
    assert!(steps > 0);
    let capture = std::env::var("HOLONICS_STRAIN_HISTORY_CAPTURE").is_ok_and(|v| v == "yes");
    let resume = std::env::var("HOLONICS_STRAIN_HISTORY_RESUME").is_ok_and(|v| v == "yes");
    let law = LocalResponseLaw::new(rat(1, 8), Rat::one()).unwrap();
    let (reference, mut live, mut moment, mut staged, start) = if resume {
        let text = read_boundary();
        let (header, native) = text.split_once('\n').unwrap();
        let start: usize = header
            .strip_prefix("test-history-arrivals ")
            .unwrap()
            .parse()
            .unwrap();
        let saved = ContinuingState::from_text(native).unwrap();
        let field = chain();
        let reference = Reference::new(32, 1 << 40);
        let live = reference
            .mount_continued(
                &field,
                &Current::at_rest(&field),
                Constitution::initial(&field, 1 << 40).unwrap(),
                &saved,
            )
            .unwrap();
        assert_eq!(live.continuing_state(0).unwrap(), saved);
        let moment = *live
            .moments
            .keys()
            .next()
            .expect("one retained source moment");
        println!(
            "history_resumed completed_arrivals={start} commit={} native_state_equal=true",
            live.constitution.commit()
        );
        (reference, live, moment, None, start)
    } else {
        // The existing unchanged chain/generic9/canonical-Standing fixture has
        // predicted before receiving this fixed a-priori actual target.
        let (reference, live, moment, staged) = fixture(&[0, 0]);
        (reference, live, moment, Some(staged), 0)
    };
    let mut offered = 0;
    let mut turned = 0;
    let mut natural_refusals = 0;
    let mut all_released = 0;
    let mut retained = 0;
    let mut raw_moved = 0;
    let mut sheet_element_changed = 0;
    for offset in 0..steps {
        let begin = std::time::Instant::now();
        let arrival = start + offset + 1;
        if staged.is_none() {
            enter_same_source(&reference, &mut live, &mut moment);
            let phases = ReceivingPhases::declare(
                &live.field,
                &live.constitution,
                &live.current,
                &live.field.receivers()[0],
            )
            .unwrap();
            let pending = reference.refine(&mut live, &moment, &phases).unwrap().0;
            // Attained future observation before its target: no teacher enters
            // this release, and no hypothetical source word is deposited.
            println!(
                "history_next_faces arrival={arrival} faces={:?}",
                reference.release_faces(&live, &pending).unwrap()
            );
            staged = Some(
                reference
                    .compare(&mut live, pending, &encoded(&chain(), &[0, 0]))
                    .unwrap()
                    .0,
            );
        }
        let staged_id = staged.take().unwrap();
        let before = live.constitution.clone();
        let current = live.current.clone();
        let carried = live.carried.clone();
        let before_code = match live.ledger.observed_balance().observation() {
            crate::aeon::CodeObservation::Read(code) => code.clone(),
            _ => panic!("the actual newly arrived comparison has an attained code"),
        };
        if offset == 0 {
            refusal_intervals(&before_code);
        }
        let factors = live.staged[&staged_id].deposit.factors().to_vec();
        let before_contrast = before.standing_contrasts();
        let out = reference
            .respond_locally(
                &mut live,
                staged_id,
                &law,
                LocalResponseAuditRequest::SameTarget,
            )
            .unwrap();
        assert_eq!(live.constitution.commit(), before.commit() + 1);
        assert_eq!(live.current, current);
        println!(
            "history_publication arrival={arrival} current_unchanged=true carried_unchanged={}",
            live.carried == carried
        );
        assert!(!live.staged.contains_key(&staged_id));
        let after = &live.constitution;
        let after_contrast = after.standing_contrasts();
        let mut requested: Vec<Vec<Rat>> = live
            .field
            .rings()
            .iter()
            .map(|r| vec![Rat::zero(); r.width()])
            .collect();
        let mut accepted = requested.clone();
        for family in out
            .response
            .families
            .iter()
            .filter(|f| f.family == Family::Standing)
        {
            let Locus::Standing(ring) = family.locus else {
                panic!("Standing locus");
            };
            let fraction = if family.requested_step.is_zero() {
                Rat::zero()
            } else {
                &family.applied_step / &family.requested_step
            };
            requested[ring] = family.requested_delta.clone();
            accepted[ring] = family
                .requested_delta
                .iter()
                .map(|x| x * &fraction)
                .collect();
            let mut releases = vec![Rat::zero(); accepted[ring].len()];
            for (l, c, i, x) in &out.response.released {
                if *l == family.locus && *c == Carrier::Standing {
                    releases[*i] += x;
                }
            }
            let mut old_r = Vec::new();
            let mut new_r = Vec::new();
            for i in 0..accepted[ring].len() {
                let r0 = remainder(&before, family.locus, Carrier::Standing, i);
                let r1 = remainder(after, family.locus, Carrier::Standing, i);
                assert_eq!(
                    &after.standing(ring)[i] + &r1 + &releases[i],
                    &before.standing(ring)[i] + &r0 + &accepted[ring][i]
                );
                old_r.push(r0);
                new_r.push(r1);
            }
            let nonzero = accepted[ring].iter().any(|x| !x.is_zero());
            if nonzero {
                assert_eq!(after.clock(family.locus), before.clock(family.locus) + 1);
            }
            let q_same = before.standing(ring) == after.standing(ring);
            if nonzero && q_same && old_r == new_r {
                all_released += 1;
            }
            if new_r.iter().any(|x| !x.is_zero()) {
                retained += 1;
            }
            if !q_same {
                raw_moved += 1;
            }
            let factor = factors
                .iter()
                .find(|f| {
                    matches!(&f.gradient, FactorGradient::Standing { .. })
                        && f.gradient.locus() == family.locus
                })
                .unwrap();
            println!(
                "history_standing arrival={arrival} locus={:?} clock_before={} clock_after={} gamma={} h_before={} h_after={} h_carry_before={} h_carry_after={} gradient={:?} energy={} eta={} applied={} requested={:?} accepted={:?} q_before={:?} q_after={:?} r_before={old_r:?} r_after={new_r:?} released={releases:?}",
                family.locus,
                before.clock(family.locus),
                after.clock(family.locus),
                gamma_length(after.clock(family.locus)),
                before.ring_scales(ring)[0],
                after.ring_scales(ring)[0],
                remainder(&before, family.locus, Carrier::StandingScale, 0),
                remainder(after, family.locus, Carrier::StandingScale, 0),
                factor.gradient,
                factor.energy,
                family.requested_step,
                family.applied_step,
                family.requested_delta,
                accepted[ring],
                before.standing(ring),
                after.standing(ring)
            );
        }
        for ring in 0..live.field.rings().len() {
            let deltas: Vec<_> = requested.iter().map(Vec::as_slice).collect();
            let requested_contrast = live.field.contrast(ring, &deltas).unwrap();
            let accepted_slices: Vec<_> = accepted.iter().map(Vec::as_slice).collect();
            let accepted_contrast = live.field.contrast(ring, &accepted_slices).unwrap();
            let approach: Vec<_> = requested_contrast
                .iter()
                .zip(&before_contrast[ring])
                .map(|(d, c)| if c.is_negative() { d.clone() } else { -d })
                .collect();
            println!(
                "history_contrast arrival={arrival} ring={ring} before={:?} after={:?} requested_drift={requested_contrast:?} accepted_drift={accepted_contrast:?} signed_approach={approach:?}",
                before_contrast[ring], after_contrast[ring]
            );
            // Same contemporary passive/slice material in both reads; only the
            // actual before/after sheet contrasts differ. This is an exact
            // read-only material decomposition, not a second publication.
            let (_, _, held_element) = element_material(
                &before_contrast[ring],
                after.passive_factor(ring),
                after.contrast_port(ring),
                after.slices(ring),
            )
            .unwrap();
            let (_, _, actual_element) = element_material(
                &after_contrast[ring],
                after.passive_factor(ring),
                after.contrast_port(ring),
                after.slices(ring),
            )
            .unwrap();
            let changed = held_element != actual_element;
            if changed {
                sheet_element_changed += 1;
            }
            println!(
                "history_sheet_element arrival={arrival} ring={ring} sheet_only_element_changed={changed}"
            );
        }
        if let Some(gate) = &out.response.standing {
            if !gate.crossings.is_empty() {
                offered += 1;
            }
            if gate.decision == LocalStandingDecision::Turned {
                turned += 1;
            }
            if gate.refusal.is_some() {
                natural_refusals += 1;
            }
            println!("history_gate arrival={arrival} gate={gate:?}");
        }
        match &out.audit {
            LocalResponseAudit::Completed { actual_reading, .. } => println!(
                "history_code arrival={arrival} before={before_code:?} published={:?} phase={}",
                actual_reading.code,
                actual_reading.ratio.excess()
            ),
            other => panic!("same-target observation incomplete after publication: {other:?}"),
        }
        assert!(matches!(
            reference.respond_locally(
                &mut live,
                staged_id,
                &law,
                LocalResponseAuditRequest::NotRequested
            ),
            Err(HnnError::UnknownHandle { .. })
        ));
        if capture {
            emit_boundary(&live, arrival);
        }
        println!(
            "history_progress arrival={arrival} commit={} elapsed_ns={} offered={offered} turned={turned} natural_refusals={natural_refusals} all_released_family_updates={all_released} retained_family_reads={retained} raw_moved_family_updates={raw_moved} sheet_element_changes={sheet_element_changed}",
            live.constitution.commit(),
            begin.elapsed().as_nanos()
        );
    }
    println!(
        "history_result start_arrivals={start} completed_arrivals={} one_continuing_state=true target_fixed=true rate_grain_tolerance_unchanged=true offered={offered} turned={turned} natural_refusals={natural_refusals} all_released_family_updates={all_released} retained_family_reads={retained} raw_moved_family_updates={raw_moved} sheet_element_changes={sheet_element_changed} no_turn_is_an_outcome=true",
        start + steps
    );
}
