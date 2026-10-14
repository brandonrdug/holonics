//! Independent controls for missing same-target observations after material publication.
//! These test attribution only; no substitute numerical learner or candidate certificate.

use holonics::aeon::{CodeObservation, EnclosedLedger, ObservedLedger};
use holonics::ratio::{Rat, algebraic::ExactInterval, integer, rat};

fn point(value: Rat) -> ExactInterval {
    ExactInterval { lower: value.clone(), upper: value }
}

#[test]
fn complete_observations_preserve_the_certified_first_law() {
    let mut certified = EnclosedLedger::new();
    let mut observed = ObservedLedger::default();
    let first = point(integer(7));
    certified.arrive(first.clone(), 3);
    observed.arrive(first, 3);
    let deposited = ExactInterval { lower: rat(21, 4), upper: rat(23, 4) };
    certified.deposit(deposited.clone()).unwrap();
    observed.deposit(Some(deposited)).unwrap();
    let later = point(integer(8));
    certified.arrive(later.clone(), 4);
    observed.arrive(later, 4);
    let released = point(rat(15, 2));
    certified.release(released.clone()).unwrap();
    observed.release(released).unwrap();
    assert_eq!(observed.balance().complete(), Some(certified.balance()));
    let expected = certified.close();
    assert_eq!(observed.close().complete(), Some(&expected));
    assert_eq!(observed.balance().complete(), Some(certified.balance()));
}

#[test]
fn an_unread_material_successor_has_no_current_score_or_exchange_claim() {
    let mut ledger = ObservedLedger::default();
    let mut withheld = EnclosedLedger::new();
    ledger.arrive(point(integer(7)), 3);
    withheld.arrive(point(integer(7)), 3);
    ledger.deposit(None).unwrap();
    assert_eq!(ledger.balance().observation(), &CodeObservation::Unread {
        last_observed: Some(point(integer(7))),
    });
    assert!(ledger.balance().complete().is_none());
    assert_eq!(ledger.balance().missing_depositions(), 1);
    assert!(ledger.balance().unattributed().is_none());
    assert_eq!(ledger.balance().measured_depositions(), 0);

    // The unknown material change and this target change are inseparable from these
    // observations. Their actual endpoint bridge must not be called pure exchange.
    ledger.arrive(point(integer(11)), 4);
    withheld.arrive(point(integer(11)), 4);
    assert_eq!(ledger.balance().unattributed(), Some(&point(integer(4))));
    assert_eq!(ledger.balance().unattributed_steps(), 1);
    assert_eq!(ledger.balance().measured_exchanges(), 0);
    assert_eq!(withheld.balance().exchanges, 1);
    assert_eq!(withheld.balance().exchange, point(integer(4)));
    assert_eq!(ledger.balance().observation(), &CodeObservation::Read(point(integer(11))));
    assert!(ledger.balance().complete().is_none());

    // Further actual observations again distinguish deposition and exchange.
    ledger.deposit(Some(point(integer(10)))).unwrap();
    ledger.arrive(point(integer(13)), 2);
    assert_eq!(ledger.balance().deposition(), &point(integer(-1)));
    assert_eq!(ledger.balance().exchange(), &point(integer(3)));
    assert_eq!(ledger.balance().measured_depositions(), 1);
    assert_eq!(ledger.balance().measured_exchanges(), 1);
    assert_eq!(ledger.balance().unattributed(), Some(&point(integer(4))));
    let literal = ledger.balance().against_literal(&point(integer(2)));
    assert_eq!(literal.cells, 9);
    assert_eq!(literal.code, point(integer(31)));
}

#[test]
fn an_unread_aeon_closing_carries_its_gap_until_a_genuine_read() {
    let mut ledger = ObservedLedger::default();
    ledger.arrive(point(integer(7)), 3);
    ledger.deposit(None).unwrap();
    ledger.deposit(None).unwrap();
    let closed = ledger.close();
    assert_eq!(closed.missing_depositions(), 2);
    assert!(closed.complete().is_none());
    assert!(ledger.balance().inherited_gap());
    assert!(matches!(ledger.balance().observation(), CodeObservation::Unread { .. }));
    assert!(ledger.balance().complete().is_none());

    ledger.arrive(point(integer(11)), 4);
    assert_eq!(ledger.balance().unattributed(), Some(&point(integer(4))));
    assert_eq!(ledger.balance().measured_exchanges(), 0);
    assert!(ledger.close().complete().is_none());
    // The next aeon now opens at the actual observed closing. The preceding gap
    // remains explicit in the returned closed balance.
    assert!(ledger.balance().complete().is_some());
    assert_eq!(ledger.balance().observation(), &CodeObservation::Read(point(integer(11))));
}

#[test]
fn missing_producing_occurrence_refuses_without_an_observational_write() {
    let mut ledger = ObservedLedger::default();
    let before = ledger.clone();
    assert!(ledger.deposit(None).is_err());
    assert_eq!(ledger, before);
    assert!(ledger.deposit(Some(point(integer(7)))).is_err());
    assert_eq!(ledger, before);
}
