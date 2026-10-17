use super::*;
#[test]
fn r4b_13_new_loci_follow_the_initial_rules_and_old_loci_are_unchanged() {
    let field = Field::declare(crate::hnn::field::founding_tests::listener(1, 1 << 16)).unwrap();
    let previous = Constitution::initial(&field, 1 << 40)
        .unwrap()
        .with_ports(0, Some(vec![rat(3, 8); field.ring(0).width()]), None, None)
        .unwrap();
    let expanded = field
        .found(crate::hnn::FoundedRing { period: 2, key: 1 })
        .unwrap();
    let declared = Constitution::initial(&expanded, 1 << 40).unwrap();
    let found = previous.clone().found_ring(&expanded, 3, 1 << 40).unwrap();
    assert_eq!(&found.rings[..3], previous.rings);
    assert_eq!(&found.contacts[..2], previous.contacts);
    assert_eq!(found.rings[3], declared.rings[3]);
    assert_eq!(found.contacts[2], declared.contacts[2]);
    assert!(found.source_law(3).unwrap().symmetry.is_none());
    assert_eq!(
        found.rings[3].transport,
        found.founding_transport(&expanded, 3).unwrap()
    );
    assert!(found.rings[3].resonator.is_some());
    for (locus, lattice) in &previous.lattices {
        assert_eq!(found.lattices.get(locus), Some(lattice));
    }
    assert_eq!(found.carries, previous.carries);
    assert_eq!(found.clocks, previous.clocks);
    assert_eq!(found.released, previous.released);
    assert_eq!(found.storage_product, previous.storage_product);
    assert!(matches!(
        previous.found_ring(&expanded, 3, 1),
        Err(HnnError::ConstitutionBudget { .. })
    ));
}
