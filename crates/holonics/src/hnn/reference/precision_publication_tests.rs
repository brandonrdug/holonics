//! Fixed carried-state controls for publication accounting, not a learning/output-quality gate.
use super::*;
use crate::hnn::constitution::{ContinuingState, Lattice};
use crate::hnn::tests::{learning, support};
use crate::ratio::integer;

fn difference(a: &ExactInterval, b: &ExactInterval) -> ExactInterval {
    ExactInterval {
        lower: &a.lower - &b.upper,
        upper: &a.upper - &b.lower,
    }
}

fn features(resident: &Resident) -> Vec<Vec<Rat>> {
    let arrived = resident.arrived.as_ref().unwrap();
    let mut charts = resident.charts.clone();
    let (word, _) = arrived
        .ratio
        .read_successor_against_on(
            &resident.field,
            &resident.constitution,
            &mut charts,
            &arrived.targets,
            &arrived.opening,
        )
        .unwrap();
    word.receiving_anchors(arrived.ratio.phases()).unwrap()
}

fn compare(reference: &Reference, resident: &mut Resident, moment: MomentId) -> ExactInterval {
    let phases = resident.admitted[0].clone();
    let (pending, _) = reference.refine(resident, &moment, &phases).unwrap();
    let target = support::encoded(&resident.field, &[0]);
    let (staged, result) = reference.compare(resident, pending, &target).unwrap();
    let ReceiptDetail::Compare { code_length, .. } = &result.receipt.detail else {
        panic!("comparison receipt")
    };
    let code = code_length.clone();
    reference.discard(resident, Handle::Staged(staged)).unwrap();
    code
}

/// Seed a legal sub-lattice remainder in a zero row, opposing the reached feature so its
/// promotion crosses the receiver's zero grain boundary. The orientation uses no target.
/// The fixture witnesses accounting of retained mass, not production of that mass by learning.
fn fixture() -> (Reference, Resident, MomentId, ReceivingPrecision) {
    fixture_with_budget(1 << 40)
}

fn fixture_with_budget(budget: u64) -> (Reference, Resident, MomentId, ReceivingPrecision) {
    let field = support::small_field(&[2], vec![], 0);
    let reference = Reference::new(64, budget);
    let width = field.ring(0).width();
    let founding = learning::generic_within(&field, 81, budget)
        .with_ports(
            0,
            None,
            None,
            Some(ExactRatMatrix::zero(2 * field.alphabet(), width).unwrap()),
        )
        .unwrap();
    let mut pilot = reference
        .mount_with(&field, &Current::at_rest(&field), founding.clone())
        .unwrap();
    let (moment, _) = reference
        .ingest(&mut pilot, None, &support::encoded(&field, &[0]))
        .unwrap();
    compare(&reference, &mut pilot, moment);
    compare(&reference, &mut pilot, moment);
    let reached = features(&pilot);
    let column = reached[0]
        .iter()
        .position(|x| !x.is_zero())
        .expect("nonzero receiving feature");
    let unit = Lattice::new(founding.lattice(Locus::ReceivingMap(0)).unwrap().exponent()).unit();
    let retained = if reached[0][column] > Rat::zero() {
        -&unit / integer(4)
    } else {
        &unit / integer(4)
    };
    let mut text = founding.continuing_state(0).unwrap().to_text();
    let start = text
        .find(&format!("receiving {} {}\n", 2 * field.alphabet(), width))
        .unwrap();
    let at = start + text[start..].find("map-carry 0\n").unwrap();
    text.replace_range(
        at..at + "map-carry 0\n".len(),
        &format!("map-carry 1\n{column} {retained}\n"),
    );
    let at = start + text[start..].find("gram-carry 0\n").unwrap();
    text.replace_range(
        at..at + "gram-carry 0\n".len(),
        &format!("gram-carry 1\n0 {}\n", &unit / integer(8)),
    );
    let text = ContinuingState::stamped(&text, &founding).unwrap();
    let state = ContinuingState::from_text(&text).unwrap();
    let theta = founding.continued(&state).unwrap();
    let mut resident = reference
        .mount_with(&field, &Current::at_rest(&field), theta)
        .unwrap();
    let (moment, _) = reference
        .ingest(&mut resident, None, &support::encoded(&field, &[0]))
        .unwrap();
    compare(&reference, &mut resident, moment);
    compare(&reference, &mut resident, moment);
    assert!(!matches!(
        resident.arrived.as_ref().unwrap().opening,
        WordOpening::Rest
    ));
    let event = resident
        .constitution
        .receiving_precision_event(0, &features(&resident), &field.receivers()[0].tolerance)
        .unwrap()
        .unwrap();
    assert!(resident.carried.is_some());
    assert!(!resident.aeon.awaiting);
    (reference, resident, moment, event)
}

fn fresh(resident: &Resident) -> ExactInterval {
    resident
        .arrived
        .as_ref()
        .unwrap()
        .code_length(
            &resident.field,
            &resident.constitution,
            &mut resident.charts.clone(),
        )
        .unwrap()
        .0
}

fn conserved(before: &Constitution, after: &Constitution) {
    let a = before.receiving_law(0).unwrap();
    let b = after.receiving_law(0).unwrap();
    for ((x, rx), (y, ry)) in a
        .map()
        .entries()
        .iter()
        .zip(a.map_remainder().entries())
        .zip(b.map().entries().iter().zip(b.map_remainder().entries()))
    {
        assert_eq!(x + rx, y + ry, "W + r_W");
    }
    for ((x, rx), (y, ry)) in a
        .gram()
        .entries()
        .iter()
        .zip(a.gram_remainder().entries())
        .zip(b.gram().entries().iter().zip(b.gram_remainder().entries()))
    {
        assert_eq!(x + rx, y + ry, "Gram + r_Gram");
    }
}

fn telescope(balance: &crate::aeon::EnclosedBalance) {
    assert_eq!(
        balance.total().lower,
        balance.change().lower - &balance.widening
    );
    assert_eq!(
        balance.total().upper,
        balance.change().upper + &balance.widening
    );
}

#[test]
fn receiving_precision_accounts_changed_face_with_open_moment_and_carry_then_closes() {
    let (reference, mut resident, moment, event) = fixture();
    let before = resident.clone();
    resident.publish_receiving_precision(&event).unwrap();
    let balance = resident.ledger.balance();
    let now = fresh(&resident); // BEFORE collapse: a later collapse may itself reread.
    assert_ne!(
        Some(&now),
        before.ledger.balance().closing.as_ref(),
        "promotion must change the scored face"
    );
    assert_eq!(balance.closing.as_ref(), Some(&now));
    assert_eq!(
        balance.published,
        difference(&now, before.ledger.balance().closing.as_ref().unwrap())
    );
    assert_eq!(balance.publications, 1);
    assert_eq!(balance.depositions, before.ledger.balance().depositions);
    assert_eq!(balance.exchange, before.ledger.balance().exchange);
    assert_eq!(balance.arrived, before.ledger.balance().arrived);
    assert_eq!(
        (balance.arrivals, balance.cells),
        (
            before.ledger.balance().arrivals,
            before.ledger.balance().cells
        )
    );
    assert_eq!(resident.current, before.current);
    assert_eq!(resident.moments, before.moments);
    assert_eq!(resident.address, before.address);
    assert_eq!(resident.carried, before.carried);
    assert_eq!(resident.admitted, before.admitted);
    assert_eq!(
        format!("{:?}", resident.arrived),
        format!("{:?}", before.arrived)
    );
    conserved(&before.constitution, &resident.constitution);
    telescope(balance);
    let saved = resident.continuing_state(0).unwrap();
    let saved = ContinuingState::from_text(&saved.to_text()).unwrap();
    let field = resident.field.clone();
    let mut cold = reference
        .mount_continued(
            &field,
            &Current::at_rest(&field),
            Constitution::initial(&field, 1 << 40).unwrap(),
            &saved,
        )
        .unwrap();
    let next = support::encoded(&field, &[0]);
    let warm_ingest = reference
        .ingest(&mut resident, Some(&moment), &next)
        .unwrap();
    assert!(warm_ingest.1.forward.present().unwrap().carry_out);
    assert_eq!(
        reference.ingest(&mut cold, Some(&moment), &next).unwrap(),
        warm_ingest
    );
    let phases = resident.admitted.clone();
    let closed = reference.close_aeon(&mut resident, &phases).unwrap();
    assert_eq!(reference.close_aeon(&mut cold, &phases).unwrap(), closed);
    let closed = &closed.forward.present().unwrap().first_law;
    assert_eq!(
        closed.published,
        difference(&now, before.ledger.balance().closing.as_ref().unwrap())
    );
    telescope(closed);
    assert_eq!(resident.ledger.balance().publications, 0);
    assert_eq!(resident.ledger.balance().closing, closed.closing);
    assert_eq!(
        resident.continuing_state(0).unwrap(),
        cold.continuing_state(0).unwrap()
    );
    assert_eq!(
        compare(&reference, &mut resident, moment),
        compare(&reference, &mut cold, moment)
    );
}

#[test]
fn receiving_precision_next_compare_exchanges_from_the_published_endpoint() {
    let (reference, mut resident, moment, event) = fixture();
    resident.publish_receiving_precision(&event).unwrap();
    let before = resident.ledger.balance().clone();
    let code = compare(&reference, &mut resident, moment);
    let after = resident.ledger.balance();
    assert_eq!(
        after.exchange,
        interval_sum(
            &before.exchange,
            &difference(&code, before.closing.as_ref().unwrap())
        )
        .unwrap()
    );
    assert_eq!(after.published, before.published);
    assert_eq!(after.publications, before.publications);
    telescope(after);
    let next = support::encoded(&resident.field, &[0]);
    reference
        .ingest(&mut resident, Some(&moment), &next)
        .unwrap();
    let phases = resident.admitted.clone();
    let closed = reference.close_aeon(&mut resident, &phases).unwrap();
    telescope(&closed.forward.present().unwrap().first_law);
}

#[test]
fn receiving_precision_refusals_leave_the_whole_resident_unchanged() {
    let (reference, resident, moment, event) = fixture();
    let unchanged = |resident: &mut Resident, event: &ReceivingPrecision| {
        let before = format!("{resident:?}");
        assert!(resident.publish_receiving_precision(event).is_err());
        assert_eq!(format!("{resident:?}"), before);
    };
    let mut missing = resident.clone();
    missing.arrived = None;
    assert!(matches!(
        missing.publish_receiving_precision(&event),
        Err(HnnError::PrecisionOccurrence {
            occurrence: true,
            arrived: false
        })
    ));
    unchanged(&mut missing, &event);
    let mut missing = resident.clone();
    missing.ledger = EnclosedLedger::new();
    unchanged(&mut missing, &event);
    let mut invalid_reread = resident.clone();
    invalid_reread.arrived.as_mut().unwrap().targets[0] = resident.field.alphabet();
    unchanged(&mut invalid_reread, &event);
    let mut pending = resident.clone();
    let phases = pending.admitted[0].clone();
    let (id, _) = reference.refine(&mut pending, &moment, &phases).unwrap();
    unchanged(&mut pending, &event);
    let target = support::encoded(&pending.field, &[0]);
    reference.compare(&mut pending, id, &target).unwrap();
    unchanged(&mut pending, &event);
    let mut stale = resident;
    stale.publish_receiving_precision(&event).unwrap();
    unchanged(&mut stale, &event);
}

#[test]
fn receiving_precision_without_an_occurrence_takes_no_accounting_step() {
    let (reference, resident, _, event) = fixture();
    let mut fresh = reference
        .mount_with(
            &resident.field,
            &Current::at_rest(&resident.field),
            resident.constitution.clone(),
        )
        .unwrap();
    let (moment, _) = reference
        .ingest(&mut fresh, None, &support::encoded(&resident.field, &[0]))
        .unwrap();
    let before = fresh.ledger.clone();
    let open = fresh.moment(&moment).unwrap().clone();
    fresh.publish_receiving_precision(&event).unwrap();
    assert_eq!(fresh.ledger, before);
    assert_eq!(fresh.moment(&moment), Some(&open));
    assert!(fresh.arrived.is_none());
}

#[test]
fn receiving_precision_budget_refusal_is_atomic() {
    let (_, resident, _, event) = fixture();
    let next = resident
        .constitution
        .rebased(
            Locus::ReceivingMap(0),
            event.levels(),
            &resident.retention(),
        )
        .unwrap();
    let budget = next.bits_within(&resident.retention()) - 1;
    assert!(
        budget >= resident.constitution.exact_bits(),
        "the carried fixture must fit while its refined chart does not"
    );
    let (_, mut limited, _, event) = fixture_with_budget(budget);
    let before = format!("{limited:?}");
    assert!(matches!(
        limited.publish_receiving_precision(&event),
        Err(HnnError::ConstitutionBudget { .. })
    ));
    assert_eq!(format!("{limited:?}"), before);
}

#[test]
fn receiving_precision_at_carry_out_accounts_before_immediate_close() {
    let (reference, mut resident, moment, event) = fixture();
    let next = support::encoded(&resident.field, &[0]);
    reference
        .ingest(&mut resident, Some(&moment), &next)
        .unwrap();
    assert!(resident.aeon.awaiting);
    resident.publish_receiving_precision(&event).unwrap();
    assert_eq!(resident.ledger.balance().closing, Some(fresh(&resident)));
    let published = resident.ledger.balance().published.clone();
    let phases = resident.admitted.clone();
    let closed = reference.close_aeon(&mut resident, &phases).unwrap();
    let balance = &closed.forward.present().unwrap().first_law;
    assert_eq!(balance.published, published);
    telescope(balance);
}

/// A source-port carried-state control. Its moment and arrived operand are real reads; legal
/// pair-output and positive Gram remainders are seeded independently of any target/covector.
fn source_fixture() -> (Reference, Resident, MomentId, SourcePrecision) {
    source_fixture_with_budget(1 << 40)
}

fn source_fixture_with_budget(budget: u64) -> (Reference, Resident, MomentId, SourcePrecision) {
    use crate::hnn::moment::PairPort;

    let field = support::small_field(&[3], vec![], 0);
    let reference = Reference::new(64, budget);
    let width = field.ring(0).width();
    let pair = PairPort::new(
        vec![vec![Rat::zero(); width]; width],
        vec![vec![Rat::one(); field.alphabet()]; width],
        vec![vec![Rat::one(); field.alphabet()]; width],
    )
    .unwrap();
    let founding = learning::generic_within(&field, 81, budget)
        .with_pair(0, 1, pair)
        .unwrap();
    let unit = founding.lattice(Locus::SourcePort(0)).unwrap().unit();
    let text = founding.continuing_state(0).unwrap().to_text();
    assert!(text.contains("carries 0\n"));
    let text = text.replacen(
        "carries 0\n",
        &format!("carries 1\nsource 0 pair 1 0 1\n0 {}\n", &unit / integer(4)),
        1,
    );
    // A lawful carried Gram entry makes the finer source chart's actual bit cost observable.
    // This positive diagonal remainder preserves definiteness and is unrelated to the target.
    let text = text.replacen(
        "gram-carry 0\n",
        &format!("gram-carry 1\n0 {}\n", &unit / integer(8)),
        1,
    );
    // clock 4 owns a gamma grid fine enough for both declared remainders.
    let text = text.replacen("clocks 0\n", "clocks 1\nsource 0 4\n", 1);
    let text = ContinuingState::stamped(&text, &founding).unwrap();
    let state = ContinuingState::from_text(&text).unwrap();
    let theta = founding.continued(&state).unwrap();
    let mut resident = reference
        .mount_with(&field, &Current::at_rest(&field), theta)
        .unwrap();
    let (moment, ingested) = reference
        .ingest(&mut resident, None, &support::encoded(&field, &[0, 0]))
        .unwrap();
    assert_eq!(ingested.forward.present().unwrap().cells, 2);
    compare(&reference, &mut resident, moment);
    compare(&reference, &mut resident, moment);
    let event = resident
        .constitution
        .source_precision_event(&field, 0, resident.moment(&moment).unwrap())
        .unwrap()
        .expect("the retained pair output is erased at its published grain");
    (reference, resident, moment, event)
}

#[test]
fn source_rebase_refusals_are_typed() {
    let (reference, resident, moment, event) = source_fixture();

    let mut pending = resident.clone();
    let phases = pending.admitted[0].clone();
    let (id, _) = reference.refine(&mut pending, &moment, &phases).unwrap();
    let before = format!("{pending:?}");
    assert!(matches!(
        pending.publish_source_precision(&event),
        Err(HnnError::Unadmitted {
            reason: "source precision publication requires consumed pending and staged handles"
        })
    ));
    assert_eq!(format!("{pending:?}"), before);

    let target = support::encoded(&pending.field, &[0]);
    reference.compare(&mut pending, id, &target).unwrap();
    let before = format!("{pending:?}");
    assert!(matches!(
        pending.publish_source_precision(&event),
        Err(HnnError::Unadmitted {
            reason: "source precision publication requires consumed pending and staged handles"
        })
    ));
    assert_eq!(format!("{pending:?}"), before);

    let mut different = resident.clone();
    let pair = different.constitution.pair_port(0, 1).unwrap();
    let mut reads = pair.current_reads().to_vec();
    reads[0][0] += Rat::one();
    let pair = crate::hnn::moment::PairPort::new(
        pair.outputs().to_vec(),
        reads,
        pair.earlier_reads().to_vec(),
    )
    .unwrap();
    different.constitution = different
        .constitution
        .clone()
        .with_pair(0, 1, pair)
        .unwrap();
    assert_eq!(different.constitution.commit(), event.commit());
    let before = format!("{different:?}");
    assert!(matches!(
        different.publish_source_precision(&event),
        Err(HnnError::Unadmitted { .. })
    ));
    assert_eq!(format!("{different:?}"), before);

    let mut missing = resident.clone();
    missing.arrived = None;
    let before = format!("{missing:?}");
    assert!(matches!(
        missing.publish_source_precision(&event),
        Err(HnnError::PrecisionOccurrence {
            occurrence: true,
            arrived: false
        })
    ));
    assert_eq!(format!("{missing:?}"), before);

    let mut missing = resident.clone();
    missing.ledger = EnclosedLedger::new();
    let before = format!("{missing:?}");
    assert!(matches!(
        missing.publish_source_precision(&event),
        Err(HnnError::PrecisionOccurrence {
            occurrence: false,
            arrived: true
        })
    ));
    assert_eq!(format!("{missing:?}"), before);

    let mut invalid = resident.clone();
    invalid.arrived.as_mut().unwrap().targets[0] = resident.field.alphabet();
    let before = format!("{invalid:?}");
    assert!(invalid.publish_source_precision(&event).is_err());
    assert_eq!(
        format!("{invalid:?}"),
        before,
        "a failed arrived reread publishes nothing"
    );

    let mut stale = resident;
    stale.publish_source_precision(&event).unwrap();
    let before = format!("{stale:?}");
    assert!(matches!(
        stale.publish_source_precision(&event),
        Err(HnnError::StaleDeposit { .. })
    ));
    assert_eq!(format!("{stale:?}"), before);
}

#[test]
fn source_precision_accounts_the_arrived_endpoint_and_transports_the_passage() {
    let (_, mut resident, moment, event) = source_fixture();
    let before = resident.clone();
    resident.publish_source_precision(&event).unwrap();
    let balance = resident.ledger.balance();
    let now = fresh(&resident);
    assert_eq!(balance.closing.as_ref(), Some(&now));
    assert_eq!(
        balance.published,
        interval_sum(
            &before.ledger.balance().published,
            &difference(&now, before.ledger.balance().closing.as_ref().unwrap()),
        )
        .unwrap()
    );
    assert_eq!(
        balance.publications,
        before.ledger.balance().publications + 1
    );
    assert_eq!(balance.depositions, before.ledger.balance().depositions);
    assert_eq!(balance.exchange, before.ledger.balance().exchange);
    assert_eq!(balance.arrived, before.ledger.balance().arrived);
    assert_eq!(
        (balance.arrivals, balance.cells),
        (
            before.ledger.balance().arrivals,
            before.ledger.balance().cells
        )
    );
    assert_eq!(resident.current, before.current);
    assert_eq!(resident.moments, before.moments);
    assert_eq!(resident.address, before.address);
    assert_eq!(resident.carried, before.carried);
    assert_eq!(resident.admitted, before.admitted);
    assert_eq!(
        format!("{:?}", resident.arrived),
        format!("{:?}", before.arrived)
    );
    assert_eq!(resident.moment(&moment), before.moment(&moment));
    telescope(balance);
}

#[test]
fn source_precision_budget_refusal_is_atomic() {
    let (_, resident, _, event) = source_fixture();
    let next = resident
        .constitution
        .rebased(
            Locus::SourcePort(event.ring()),
            event.levels(),
            &resident.retention(),
        )
        .unwrap();
    let budget = next.bits_within(&resident.retention()) - 1;
    assert!(
        budget >= resident.constitution.exact_bits(),
        "the carried source fixture must fit while its refined chart does not"
    );
    let (_, mut limited, _, event) = source_fixture_with_budget(budget);
    let before = format!("{limited:?}");
    assert!(matches!(
        limited.publish_source_precision(&event),
        Err(HnnError::ConstitutionBudget { .. })
    ));
    assert_eq!(format!("{limited:?}"), before);
}
