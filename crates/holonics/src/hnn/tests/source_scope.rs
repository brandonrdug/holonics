//! Source-relative admission: a graph cone is not an executed transfer, opening storage is
//! not recorded pressure, and another source's rank cannot discharge a source requirement.

use num_traits::Zero;

use super::learning::{chain, chain_declaration, generic};
use super::support::{Medium, contact};
use crate::hnn::HnnError;
use crate::hnn::constitution::{CAMPAIGN_ONE_BUDGET, Constitution};
use crate::hnn::field::{ConstitutionRead, ContactGeometry, Current, Field, PassageComposition};
use crate::hnn::propagation::Operands;
use crate::hnn::receiving::{RankScope, ReceivingPhases, SourceInjection};
use crate::hnn::ring::ResonatorMaterial;
use crate::hnn::word::Word;
use crate::ratio::linear::ExactRatMatrix;
use crate::ratio::{Rat, integer, rat};

/// Source 0 is a declared null interface; source 1 reaches the receiver. Its aggregate rank
/// therefore remains admissible while source 0's entire opening-storage fibre is null.
#[test]
fn a_live_source_does_not_supply_a_null_sources_rank() {
    let mut declaration = chain_declaration(1 << 16);
    declaration.sources = vec![0, 1];
    declaration.contacts[0].channel.clear();
    declaration.receivers[0].aperture = 1;
    let field = Field::declare(declaration.by_lattice_rule()).unwrap();
    assert_eq!(field.contacts()[0].geometry(), ContactGeometry::NullInterface);
    assert_eq!(field.distance(0, 1), None);
    assert_eq!(field.distance(0, 2), None);
    assert_eq!(field.distance(1, 2), Some(1));
    // The null interface remains a declared complex cell, not a physical hop.
    assert_eq!(field.contacts().len(), 2);
    assert_eq!(field.complex().cells(1), 2);
    assert_eq!(field.connection().edges(), 1);
    assert_eq!(field.contact_connection_edge(0), None);
    assert_eq!(field.contact_connection_edge(1), Some(0));
    assert!(field.contact_transport(0).is_none());
    assert_eq!(field.contact_transport(1), field.connection().transport(0));

    // A null preceding a live contact must not shift the lock chart onto another edge.
    // The isolated ring retains its own -I contrast/reflected apparatus; no off-diagonal
    // transmission is invented at its null interface.
    let theta = generic(&field, 81);
    let cached = theta.standing_contrasts();
    for (ring, actual) in cached.iter().enumerate() {
        assert_eq!(actual, &field.standing_contrast(&theta, ring).unwrap());
    }
    assert_eq!(cached[0], theta.standing(0).iter().map(|value| -value).collect::<Vec<_>>());

    let medium = Medium::initial(&field, 4);
    let current = Current::at_rest(&field);
    let phases = ReceivingPhases::declare(&field, &medium, &current, &field.receivers()[0]).unwrap();
    assert!(phases.rank() > 0);
    let null = phases.source_transfer(&field, &medium, &current, 0, SourceInjection::OpeningStorage).unwrap();
    let live = phases.source_transfer(&field, &medium, &current, 1, SourceInjection::OpeningStorage).unwrap();
    assert!(null.is_null());
    assert_eq!(null.kernel().len(), field.ring(0).width());
    assert!(live.rank() > 0);
    assert!(null.admit_minimum_rank(0).is_ok());
    assert!(null.admit_minimum_rank(1).is_err());
    assert!(live.admit_minimum_rank(1).is_ok());
    for direction in null.kernel() {
        assert!(null.map().apply(direction).unwrap().iter().all(Zero::is_zero));
    }
}

/// Null incidence cannot create the only physical route to a nonsource ring.
#[test]
fn an_empty_channel_cannot_admit_an_unreached_apparatus() {
    let mut declaration = chain_declaration(1 << 16);
    declaration.contacts[0].channel.clear();
    assert!(matches!(
        Field::declare(declaration.by_lattice_rule()),
        Err(HnnError::Unreached { ring: 1 })
    ));
}

/// A topological cycle containing a null interface is not a physical connection circuit.
/// The declared cells remain; their absent transport cannot be shortened into a holonomy claim.
#[test]
fn a_null_interface_circuit_has_no_physical_connection_holonomy() {
    let mut declaration = chain_declaration(1 << 16);
    declaration.sources = vec![0, 1];
    declaration.contacts[0].channel.clear();
    declaration.contacts.push(contact(2, 0, 1, 0));
    declaration.loops = vec![vec![0, 1, 2]];
    let field = Field::declare(declaration.by_lattice_rule()).unwrap();
    assert_eq!(field.complex().cells(2), 1);
    assert_eq!(field.connection().edges(), 2);
    assert!(matches!(field.connection_circuit(0), Err(HnnError::Unadmitted { .. })));
    assert!(field.loop_walks().is_empty());
}

/// The declared map and its transpose consume the same storage injection and anchor covector.
/// This does not substitute a storage map for the recording circulator's pressure entrance.
#[test]
fn a_source_storage_transfer_matches_its_word_and_dual() {
    let field = chain();
    let medium = Medium::initial(&field, 4);
    let current = Current::at_rest(&field);
    let phases = ReceivingPhases::declare(&field, &medium, &current, &field.receivers()[0]).unwrap();
    let transfer = phases.source_transfer(&field, &medium, &current, 0, SourceInjection::OpeningStorage).unwrap();
    assert_eq!(transfer.injection(), SourceInjection::OpeningStorage);
    assert_eq!(transfer.rank_scope(), RankScope::Linear);
    assert_eq!(transfer.current(), &current);
    assert_eq!(transfer.epochs(), phases.epochs());
    assert_eq!(transfer.source(), 0);
    assert_eq!(transfer.receiver(), phases.ring());
    let source = (0..field.ring(0).width()).map(|i| rat(i as i64 - 2, 3)).collect::<Vec<_>>();
    let mut storage = field.rings().iter().map(|r| vec![Rat::zero(); r.width()]).collect::<Vec<_>>();
    storage[0] = source.clone();
    let operands = Operands::exact_at_cut(&field, &medium, &current).unwrap();
    let mut word = Word::on_operands(&field, operands, storage).unwrap();
    let anchors = word.forward(&phases).unwrap().concat();
    assert_eq!(transfer.map().apply(&source).unwrap(), anchors);
    let covector = (0..anchors.len()).map(|i| rat(i as i64 + 1, 5)).collect::<Vec<_>>();
    let returned = transfer.pull_back(&covector).unwrap();
    let at_receiver: Rat = anchors.iter().zip(&covector).map(|(x, y)| x * y).sum();
    let at_source: Rat = source.iter().zip(&returned).map(|(x, y)| x * y).sum();
    assert_eq!(at_receiver, at_source);
    assert!(matches!(
        phases.source_transfer(&field, &medium, &current, 0, SourceInjection::RecordedPressure),
        Err(HnnError::Unadmitted { .. })
    ));
}

/// A nonlinear source-relative read keeps its differential-at-rest scope, even when the
/// finite anchor map changes with amplitude. It is not a global pressure response certificate.
#[test]
fn nonlinear_source_transfer_keeps_the_rest_scope() {
    let field = chain();
    let current = Current::at_rest(&field);
    let theta = Constitution::initial(&field, CAMPAIGN_ONE_BUDGET).unwrap();
    let width = field.ring(0).width();
    let resonator = ResonatorMaterial::new(
        ExactRatMatrix::identity(width).unwrap().scaled(&integer(16)),
        ExactRatMatrix::zero(width, width).unwrap(),
        ExactRatMatrix::zero(width, width).unwrap(),
        None,
    ).unwrap().with_symmetric_saturation(rat(1, 65536)).unwrap();
    let theta = theta.with_ring_resonator(&field, 0, resonator).unwrap();
    let phases = ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
    let transfer = phases.source_transfer(&field, &theta, &current, 0, SourceInjection::OpeningStorage).unwrap();
    assert_eq!(transfer.rank_scope(), RankScope::TangentAtRest);
    assert_eq!(transfer.map(), &phases.tangent_at_rest(&field, &theta, &current).unwrap());
}

/// A ring Word publishes its actual law specialization; neither constant attenuation nor a
/// source port's potential pairing can silently satisfy another producing-composition claim.
#[test]
fn ring_word_specialization_cannot_claim_an_absent_join() {
    let field = chain();
    let medium = Medium::initial(&field, 4);
    let specialization = field.ring_word_specialization(&medium, None).unwrap();
    assert_eq!(specialization.contacts(), &[
        ContactGeometry::QuadranceAttenuation,
        ContactGeometry::ConstantAttenuation,
    ]);
    assert!(specialization.recording().is_none());
    assert!(specialization.resonator_rings().is_empty());
    assert_eq!(specialization.free_apparatus_rings(), &[0, 1, 2]);
    assert!(specialization.paired_source_ports().is_empty());
    assert!(specialization.admit_contact_geometry(0, ContactGeometry::QuadranceAttenuation).is_ok());
    assert!(specialization.admit_contact_geometry(1, ContactGeometry::QuadranceAttenuation).is_err());
    assert!(specialization.admit_contact_geometry(1, ContactGeometry::ConstantAttenuation).is_ok());
    assert!(specialization.admit_composition(PassageComposition::RingWord).is_ok());
    assert!(specialization.admit_composition(PassageComposition::PairedCarrier).is_err());
    assert!(specialization.admit_composition(PassageComposition::CrossMedium).is_err());
}
