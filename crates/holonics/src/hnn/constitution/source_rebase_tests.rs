//! Exact carried-value and refusal controls for the source locus's representation refinement.
use super::*;
use crate::hnn::paired::{PairedCarrier, PairingDeclaration};
use crate::hnn::tests::support;
use crate::ratio::{integer, rat};

fn fixture() -> (Field, Constitution) {
    let field = support::small_field(&[2], vec![], 0);
    let width = field.ring(0).width();
    let pairing = PairingDeclaration::Family {
        table: vec![(0, 1), (1, 0)],
    };
    let free = ExactRatMatrix::zero(width, field.alphabet()).unwrap();
    let port = PairedCarrier::complete_port(&field, 0, &pairing, &free).unwrap();
    let carrier = PairedCarrier::admit(&field, 0, &pairing, &port).unwrap();
    let mut theta = Constitution::initial(&field, 1 << 40)
        .unwrap()
        .with_symmetric_source(0, port, carrier.symmetry())
        .unwrap()
        .with_navigator_port(0, ExactRatMatrix::zero(width, 2).unwrap())
        .unwrap();
    let locus = Locus::SourcePort(0);
    theta.clocks.insert(locus, 4);
    let unit = theta.lattice(locus).unwrap().unit();
    let free = ExactRatMatrix::shaped(
        width,
        field.alphabet(),
        vec![vec![&unit / integer(8); field.alphabet()]; width],
    )
    .unwrap();
    let rem = PairedCarrier::complete_port(&field, 0, &pairing, &free).unwrap();
    let source = theta.rings[0].source.as_mut().unwrap();
    source.map_carry = Carry(
        rem.entries()
            .iter()
            .enumerate()
            .filter(|(_, x)| !x.is_zero())
            .map(|(i, x)| (i, x.clone()))
            .collect(),
    );
    source.gram_carry = Carry(
        (0..source.gram.len() * source.gram.len())
            .map(|i| (i, &unit / integer(8)))
            .collect(),
    );
    source
        .admits_symmetry(source.symmetry.as_ref().unwrap())
        .unwrap();
    let nav = theta.rings[0].navigator.as_mut().unwrap();
    nav.map_carry = Carry(
        (0..nav.map.entries().len())
            .map(|i| (i, &unit / integer(8)))
            .collect(),
    );
    nav.gram_carry = Carry(
        (0..nav.gram.len() * nav.gram.len())
            .map(|i| (i, &unit / integer(8)))
            .collect(),
    );
    for (offset, pair) in &theta.rings[0].pairs {
        for (family, values) in [pair.outputs(), pair.current_reads(), pair.earlier_reads()]
            .into_iter()
            .enumerate()
        {
            theta.carries.insert(
                (
                    locus,
                    Carrier::Pair {
                        offset: *offset,
                        family,
                    },
                ),
                Carry(
                    (0..values.iter().flatten().count())
                        .map(|i| (i, &unit * rat(if i % 2 == 0 { 1 } else { -1 }, 8)))
                        .collect(),
                ),
            );
        }
    }
    theta.carries.insert(
        (locus, Carrier::PairScale),
        Carry(BTreeMap::from([(0, &unit / integer(8))])),
    );
    (field, theta)
}

fn values(theta: &Constitution) -> BTreeMap<Carrier, Vec<Rat>> {
    let locus = Locus::SourcePort(0);
    let mut values = BTreeMap::new();
    for law in [
        theta.rings[0].source.as_ref().unwrap(),
        theta.rings[0].navigator.as_ref().unwrap(),
    ] {
        values.insert(
            law.map_carrier,
            law.map
                .entries()
                .iter()
                .enumerate()
                .map(|(i, x)| x + law.map_carry.at(i))
                .collect(),
        );
        values.insert(
            law.gram_carrier,
            law.gram
                .iter()
                .flatten()
                .enumerate()
                .map(|(i, x)| x + law.gram_carry.at(i))
                .collect(),
        );
    }
    for (offset, pair) in &theta.rings[0].pairs {
        for (family, rows) in [pair.outputs(), pair.current_reads(), pair.earlier_reads()]
            .into_iter()
            .enumerate()
        {
            let carrier = Carrier::Pair {
                offset: *offset,
                family,
            };
            let carry = theta
                .carries
                .get(&(locus, carrier))
                .cloned()
                .unwrap_or_default();
            values.insert(
                carrier,
                rows.iter()
                    .flatten()
                    .enumerate()
                    .map(|(i, x)| x + carry.at(i))
                    .collect(),
            );
        }
    }
    let carry = theta
        .carries
        .get(&(locus, Carrier::PairScale))
        .cloned()
        .unwrap_or_default();
    values.insert(
        Carrier::PairScale,
        vec![&theta.rings[0].pair_scale + carry.at(0)],
    );
    values
}

#[test]
fn the_source_rebase_conserves_every_carrier_at_the_locus() {
    let (_field, theta) = fixture();
    let locus = Locus::SourcePort(0);
    let levels = 3;
    let next = theta.rebased(locus, levels, &BTreeSet::new()).unwrap();
    assert_eq!(
        values(&next),
        values(&theta),
        "each map, Gram, navigator, pair family and scale entry plus carry"
    );
    assert_eq!(
        next.lattice(locus).unwrap().exponent(),
        theta.lattice(locus).unwrap().exponent() + levels
    );
    assert_eq!(next.commit(), theta.commit() + 1);
    assert_eq!(next.clocks, theta.clocks);
    assert_eq!(next.rings[0].transport, theta.rings[0].transport);
    assert_eq!(
        next.rings[0].navigator_initial,
        theta.rings[0].navigator_initial
    );
    assert_eq!(next.released, theta.released);
    assert_eq!(next.storage_product, theta.storage_product);
    assert!(next.on_lattice());
    let source = next.source_law(0).unwrap();
    source.admits_symmetry(source.symmetry().unwrap()).unwrap();
    for law in [next.source_law(0).unwrap(), next.navigator_law(0).unwrap()] {
        assert_eq!(
            inertia(&crate::hnn::contact::symmetric(&law.gram()).unwrap()).positive,
            law.gram.len()
        );
    }
    assert_ne!(next.pair_port(0, 1), theta.pair_port(0, 1));
}

#[test]
fn source_rebase_identity_released_and_budget_refusals_are_typed() {
    let (_field, theta) = fixture();
    let locus = Locus::SourcePort(0);
    assert_eq!(theta.rebased(locus, 0, &BTreeSet::new()).unwrap(), theta);
    let mut released = theta.clone();
    released.released.insert(locus);
    let before = released.clone();
    assert!(
        matches!(released.rebased(locus, 1, &BTreeSet::new()), Err(HnnError::ReleasedLocus { locus: found }) if found == locus)
    );
    assert_eq!(released, before);
    let mut exhausted = theta.clone();
    exhausted.budget = 0;
    let before = exhausted.clone();
    assert!(matches!(
        exhausted.rebased(locus, 1, &BTreeSet::new()),
        Err(HnnError::ConstitutionBudget { .. })
    ));
    assert_eq!(exhausted, before);
}
