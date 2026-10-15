use super::*;
use crate::ratio::{integer, rat};

fn native(mesh: Lattice, prior: u32) -> NormalLaw {
    let mut law = NormalLaw::with_receiving_prior(ExactRatMatrix::zero(2, 1).unwrap(), prior);
    let rule = ChartRule::new(mesh, 16);
    assert!(coarsening::start_native_map(&mut law, &BudgetedCarry::new(mesh, 2), &rule).unwrap());
    law
}
fn value(law: &NormalLaw, i: usize) -> Rat {
    &law.map.entries()[i] + law.map_carry.at(i)
}
fn step(law: &mut NormalLaw, at: &mut BudgetedCarry, updates: &[Rat]) {
    let mut entries = law.map.entries().to_vec();
    coarsening::deposit_map_releasing(
        &mut law.map_carry,
        at,
        law.map_codec,
        law.receiving_release.is_some(),
        &mut entries,
        updates,
    )
    .unwrap();
    law.map = flat_matrix(2, 1, entries).unwrap();
}

#[test]
fn exact_mode_keeps_odd_carry_and_bounded_declaration_migrates_idle_entries() {
    let mesh = Lattice::new(4);
    let mut exact = native(mesh, 0);
    exact.map_carry.0.insert(0, rat(1, 997));
    exact
        .map_carry
        .0
        .insert(1, mesh.unit() / integer(2) - rat(1, 65537));
    let original = exact.clone();
    let mut at = BudgetedCarry::new(mesh, 2);
    step(&mut exact, &mut at, &[Rat::zero(), Rat::zero()]);
    assert_eq!(exact, original);
    assert!(!at.moved());
    let mut bounded = original.clone();
    bounded.begin_receiving_release(mesh, 1, mesh).unwrap();
    assert_eq!(bounded.map, original.map);
    assert_eq!(bounded.gram, original.gram);
    let state = bounded.receiving_release().unwrap();
    assert!(state.migration_bound().is_positive());
    assert!(state.release_budget().is_zero());
    for i in 0..2 {
        let e = value(&original, i) - value(&bounded, i);
        assert!(e.abs() <= *state.map_bound());
        assert!(
            dyadic_coordinate(&bounded.map_carry.at(i), mesh.exponent() + gamma_length(2))
                .is_some()
        );
    }
    assert!(bounded.begin_receiving_release(mesh, 1, mesh).is_err());
}

#[test]
fn actual_release_series_is_enclosed_and_the_finite_gamma_budget_is_strict() {
    let mesh = Lattice::new(4);
    let mut law = native(mesh, 0);
    law.begin_receiving_release(mesh, 1, mesh).unwrap();
    let mut reference = Rat::zero();
    for clock in 2..98u64 {
        let update = rat(if clock % 3 == 0 { -1 } else { 1 }, 997 + clock as i64);
        let mut at = BudgetedCarry::new(mesh, clock);
        step(&mut law, &mut at, &[update.clone(), Rat::zero()]);
        reference += update;
        law.finalize_receiving_release(Some(&at), clock).unwrap();
        let state = law.receiving_release().unwrap();
        assert!((&reference - value(&law, 0)).abs() <= *state.map_bound());
        assert!(*state.release_budget() < mesh.unit() / integer(2));
        for r in law.map_carry.0.values() {
            assert!(r.denom().bits() <= u64::from(mesh.exponent() + gamma_length(clock)) + 1);
        }
    }
    // An infinite Kraft sum is one; every actual finite prefix is below it.
    let sum = (1..98)
        .map(|m| Lattice::new(gamma_length(m)).unit())
        .sum::<Rat>();
    assert!(sum < Rat::one());
}

#[test]
fn same_clock_substeps_emit_only_the_final_residual() {
    let mesh = Lattice::new(4);
    let mut law = native(mesh, 0);
    law.begin_receiving_release(mesh, 1, mesh).unwrap();
    let mut at = BudgetedCarry::new(mesh, 2);
    step(&mut law, &mut at, &[rat(1, 97), Rat::zero()]);
    step(&mut law, &mut at, &[rat(-2, 101), Rat::zero()]);
    let e = at.staged.get(&(Carrier::Map, 0)).unwrap().0.clone();
    assert_eq!(value(&law, 0) + &e, rat(1, 97) - rat(2, 101));
    law.finalize_receiving_release(Some(&at), 2).unwrap();
    assert!(e.abs() <= *law.receiving_release().unwrap().map_bound());
    assert_eq!(
        *law.receiving_release().unwrap().release_budget(),
        mesh.unit() * rat(1, 16)
    );
}

#[test]
fn actual_prior_transports_the_staged_residual_before_reinjection() {
    for (a0, a1, s, x) in [
        (Rat::zero(), Rat::one(), Rat::one(), integer(2)),
        (integer(-10), Rat::zero(), Rat::one(), rat(1, 2)),
    ] {
        let mesh = Lattice::new(4);
        let mut law = native(mesh, 2);
        law.map = flat_matrix(2, 1, vec![Rat::one(), Rat::zero()]).unwrap();
        law.begin_receiving_release(mesh, 1, mesh).unwrap();
        let mut at = BudgetedCarry::new(mesh, 2);
        step(&mut law, &mut at, &[rat(1, 97), Rat::zero()]);
        let e1 = at.staged.get(&(Carrier::Map, 0)).unwrap().0.clone();
        assert!(!e1.is_zero());
        law.located = Some(LocatedPrior::from_parts(
            2,
            a0,
            a1,
            s,
            std::array::from_fn(|_| Rat::zero()),
        ));
        let (mut moved, read) = law
            .moved_prior(&ChartRule::new(mesh, 16), &mut at)
            .unwrap()
            .unwrap();
        assert_ne!(read.from, read.to);
        assert!(read.held.is_none());
        let e2 = at.staged.get(&(Carrier::Map, 0)).unwrap().0.clone();
        assert_eq!(value(&moved, 0) + &e2, &x * (Rat::one() + rat(1, 97)));
        // Omitting staged transport yields the nonzero defect (x-1)e1.
        assert!(!((&x - Rat::one()) * &e1).is_zero());
        moved.finalize_receiving_release(Some(&at), 2).unwrap();
        assert!(e2.abs() <= *moved.receiving_release().unwrap().map_bound());
    }
}

#[test]
fn exact_adaptive_rebase_uses_the_producing_release_mesh_and_dust_does_not_refine() {
    let mesh = Lattice::new(0);
    let mut law = native(mesh, 0);
    let dust = Lattice::new(20).unit();
    law.map_carry.0.insert(0, dust);
    law.begin_receiving_release(mesh, 1, mesh).unwrap();
    let mut at = BudgetedCarry::new(mesh, 2);
    assert!(coarsening::adaptive_map(&law, &at).unwrap().is_none());
    let fine = mesh.finer(at.precision()).unwrap();
    step(&mut law, &mut at, &[fine.unit() * rat(4, 3), Rat::zero()]);
    let e = at.staged.get(&(Carrier::Map, 0)).unwrap().0.clone();
    assert!(!e.is_zero());
    let rebased = coarsening::adaptive_map(&law, &at).unwrap().unwrap();
    assert_eq!(value(&rebased.law, 0), value(&law, 0));
    assert!(rebased.to.exponent() > mesh.exponent());
    let mut next = rebased.law;
    next.finalize_receiving_release(Some(&rebased.stroke), 2)
        .unwrap();
    assert!(e.abs() <= *next.receiving_release().unwrap().map_bound());
    assert_eq!(next.receiving_release().unwrap().founding_mesh(), mesh);
}

#[test]
fn bounded_law_roundtrips_and_refuses_foreign_shape_mesh_and_nondyadic_carry() {
    let mesh = Lattice::new(4);
    let mut law = native(mesh, 0);
    law.map_carry.0.insert(0, rat(1, 997));
    law.begin_receiving_release(mesh, 1, mesh).unwrap();
    let mut text = String::new();
    write_law(&mut text, &law);
    let restored = read_law(&mut text.lines(), law.map.clone()).unwrap();
    assert_eq!(restored, law);
    for fault in 0..4 {
        let mut bad = law.clone();
        match fault {
            0 => bad.receiving_release.as_mut().unwrap().rows += 2,
            1 => bad.receiving_release.as_mut().unwrap().mesh = mesh.finer(1).unwrap(),
            2 => {
                bad.map_carry.0.insert(0, rat(1, 997));
            }
            _ => bad.receiving_release.as_mut().unwrap().release_budget = mesh.unit() / integer(2),
        }
        let mut text = String::new();
        write_law(&mut text, &bad);
        assert!(read_law(&mut text.lines(), bad.map.clone()).is_err());
    }
}

#[test]
fn bounded_confidence_is_explicitly_held_without_erasing_the_material_family() {
    let mesh = Lattice::new(4);
    let mut law = native(mesh, 0);
    law.begin_receiving_release(mesh, 1, mesh).unwrap();
    let before = law.clone();
    assert!(
        law.confidence_forgotten(&BTreeSet::from([0]), &ChartRule::new(mesh, 16))
            .unwrap()
            .is_none()
    );
    assert_eq!(law, before);
}

#[test]
fn one_native_split_keeps_the_old_canonical_release_including_the_positive_clamp() {
    let mesh = Lattice::new(4);
    let precision = gamma_length(37);
    let fine = mesh.finer(precision).unwrap();
    for width in [257usize, 4096usize] {
        let odd = (BigInt::one() << width) + BigInt::from(37);
        let small = Rat::new(BigInt::one(), odd);
        let half = mesh.unit() / integer(2);
        let values = vec![
            -&half,
            -&half + &small,
            -&small,
            Rat::zero(),
            small.clone(),
            &half - &small,
            &half - fine.unit() / integer(4),
            fine.unit(),
        ];
        let original = Carry(
            values
                .iter()
                .enumerate()
                .filter(|(_, r)| !r.is_zero())
                .map(|(i, r)| (i, r.clone()))
                .collect(),
        );
        let mut carried = original.clone();
        let actual = carried.released_below(&mesh, precision);
        let edge = BigInt::one() << (precision - 1) as usize;
        let mut expected = Vec::new();
        for (i, before) in &original.0 {
            // The OLD consuming law: independently form its clamped point and
            // generic exact r-kept. This oracle is kept at bounded test widths.
            let (mut point, _) = fine.div_rem(before);
            if point >= edge {
                point = &edge - 1;
            }
            let kept = Rat::new(point, fine.scale());
            assert_eq!(carried.at(*i), kept);
            let e = before - &kept;
            if !e.is_zero() {
                expected.push((*i, e));
            }
        }
        assert_eq!(actual.len(), expected.len());
        for ((i, actual), (j, expected)) in actual.iter().zip(&expected) {
            assert_eq!(i, j);
            assert_eq!(actual.numer(), expected.numer());
            assert_eq!(actual.denom(), expected.denom());
        }
        let old_max = expected.iter().map(|(_, e)| e.abs()).max().unwrap();
        let old_n = old_max.numer() * fine.scale();
        let old_d = old_max.denom();
        let old_bound = Rat::new((old_n + old_d - BigInt::one()) / old_d, fine.scale());
        assert_eq!(outward_max(actual.iter().map(|(_, e)| e), fine), old_bound);
    }
}

#[test]
fn migration_receipt_uses_the_same_single_split_parts_and_outward_bound() {
    let mesh = Lattice::new(4);
    let mut law = native(mesh, 0);
    law.map_carry.0.insert(0, rat(1, 997));
    law.map_carry
        .0
        .insert(1, mesh.unit() / integer(2) - rat(1, 65537));
    law.gram_carry.0.insert(0, rat(-1, 1009));
    let before = law.clone();
    let parts = law.begin_receiving_release(mesh, 37, mesh).unwrap();
    let mut expected = Vec::new();
    for (carrier, old, next) in [
        (Carrier::Map, &before.map_carry, &law.map_carry),
        (Carrier::Gram, &before.gram_carry, &law.gram_carry),
    ] {
        for (i, old) in &old.0 {
            let e = old - next.at(*i);
            if !e.is_zero() {
                expected.push((carrier, *i, e));
            }
        }
    }
    assert_eq!(parts, expected);
    assert_eq!(law.map, before.map);
    assert_eq!(law.gram, before.gram);
    let fine = mesh.finer(gamma_length(38)).unwrap();
    assert_eq!(
        *law.receiving_release().unwrap().map_bound(),
        outward_max(
            expected
                .iter()
                .filter_map(|(c, _, e)| (*c == Carrier::Map).then_some(e)),
            fine
        )
    );
    assert_eq!(
        *law.receiving_release().unwrap().gram_bound(),
        outward_max(
            expected
                .iter()
                .filter_map(|(c, _, e)| (*c == Carrier::Gram).then_some(e)),
            fine
        )
    );
}

#[test]
fn pre_release_opening_identity_restores_only_the_same_exact_legacy_material() {
    use crate::hnn::constitution::response::LocalResponseLaw;
    use crate::hnn::port::ExecutionPort;
    use crate::hnn::reference::{LocalResponseAuditRequest, Reference};
    use crate::hnn::tests::{learning::chain, support::encoded};
    use crate::hnn::{Current, ReceivingPhases};

    let field = chain();
    let opening = Constitution::initial(&field, 1 << 40).unwrap();
    let reference = Reference::new(16, 1 << 40);
    let mut resident = reference
        .mount_with(&field, &Current::at_rest(&field), opening.clone())
        .unwrap();
    let moment = reference
        .ingest(&mut resident, None, &encoded(&field, &[0, 1]))
        .unwrap()
        .0;
    let phases =
        ReceivingPhases::declare(&field, &opening, resident.current(), &field.receivers()[0])
            .unwrap();
    let pending = reference.refine(&mut resident, &moment, &phases).unwrap().0;
    let staged = reference
        .compare(&mut resident, pending, &encoded(&field, &[1, 0]))
        .unwrap()
        .0;
    reference
        .respond_locally(
            &mut resident,
            staged,
            &LocalResponseLaw::new(Rat::one(), Rat::one()).unwrap(),
            LocalResponseAuditRequest::NotRequested,
        )
        .unwrap();
    let learned = resident.constitution().clone();
    assert_ne!(learned, opening);
    assert!(learned.commit() > opening.commit());

    // Exact write_law omits receiving-release, exactly the pre-addition save
    // shape. Its old stamp is the actual old layout of this canonical opening;
    // the entire native owner writes and checks the complete fixture text.
    let old_identity = opening.pre_receiving_release_material_identity().unwrap();
    assert_ne!(old_identity, opening.material_identity());
    let mut legacy = learned.continuing_state(field.sources()[0]).unwrap();
    legacy.material = old_identity;
    let text = legacy.to_text();
    assert!(
        !text
            .lines()
            .any(|line| line.starts_with("receiving-release "))
    );
    let parsed = ContinuingState::from_text(&text).unwrap();
    assert_eq!(opening.clone().continued(&parsed).unwrap(), learned);

    // A genuine declared physical change cannot be hidden by the adapter.
    let mut foreign = opening.clone();
    foreign.hop *= integer(2);
    assert_ne!(
        foreign.pre_receiving_release_material_identity(),
        Some(old_identity)
    );
    assert!(matches!(foreign.continued(&parsed),
        Err(HnnError::ContinuingState {what}) if what.contains("another opening")));

    // The original whole-body checksum still rejects changed legacy bytes.
    let damaged = text.replacen(
        &format!("material {old_identity}"),
        &format!("material {}", old_identity ^ 1),
        1,
    );
    assert_ne!(damaged, text);
    assert!(ContinuingState::from_text(&damaged).is_err());

    // A present bounded declaration is not a legacy absent field, even at B=0.
    let bounded = learned
        .with_receiving_map_release(
            phases.ring(),
            &BTreeSet::from([Locus::ReceivingMap(phases.ring())]),
        )
        .unwrap();
    let mut not_legacy = bounded.continuing_state(field.sources()[0]).unwrap();
    not_legacy.material = old_identity;
    let not_legacy = ContinuingState::from_text(&not_legacy.to_text()).unwrap();
    assert!(matches!(opening.clone().continued(&not_legacy),
        Err(HnnError::ContinuingState {what}) if what.contains("another opening")));
    let current = ContinuingState::from_text(
        &bounded
            .continuing_state(field.sources()[0])
            .unwrap()
            .to_text(),
    )
    .unwrap();
    assert_eq!(opening.continued(&current).unwrap(), bounded);
}


#[test]
fn authentic_width_migration_keeps_exact_signed_parts_and_skips_fine_gram_carries() {
    // Structural metadata from authentic8431 only; no saved values are copied.
    // n is odd and d = (n*2^gap+1)*2^v, so gcd(n,d)=1 is constructive.
    // This fixture must not spend the old wide GCD while constructing its input.
    let started = std::time::Instant::now();
    let mesh = Lattice::new(1246);
    let gram_mesh = Lattice::new(7);
    let clock = 8431;
    let precision = gamma_length(clock + 1);
    assert_eq!(precision, 27);
    let fine = mesh.finer(precision).unwrap();
    let mut law = NormalLaw::with_receiving_prior(ExactRatMatrix::zero(4, 4).unwrap(), 0);
    assert!(coarsening::start_native_map(&mut law, &BudgetedCarry::new(mesh, clock), &ChartRule::new(mesh, 16)).unwrap());
    for i in 0..16usize {
        let width = 1408032 + (1552424 - 1408032) * i / 15;
        let nbits = width - if i == 0 { 1248 } else { 1247 };
        let v = 1240 + i % 7;
        let gap = width - nbits - v;
        let n = (BigInt::one() << (nbits - 1)) + BigInt::one();
        let d = ((&n << gap) + BigInt::one()) << v;
        assert_eq!(n.bits(), nbits as u64);
        assert_eq!(d.bits(), width as u64);
        let signed = if i % 2 == 0 { n } else { -n };
        law.map_carry.0.insert(i, Rat::new_raw(signed, d));
        let exponent = 28 + (i / 4 + i % 4) % 7;
        let numerator = (BigInt::one() << (exponent - 9)) + BigInt::one();
        law.gram_carry.0.insert(i, Rat::new_raw(numerator, BigInt::one() << exponent));
    }
    let original_map = law.map.clone();
    let original_gram = law.gram.clone();
    let before = law.map_carry.clone();
    let before_gram = law.gram_carry.clone();
    let setup_ns = started.elapsed().as_nanos();
    let migration_start = std::time::Instant::now();
    let parts = law.begin_receiving_release(mesh, clock, gram_mesh).unwrap();
    let migration_ns = migration_start.elapsed().as_nanos();
    assert_eq!(law.map, original_map);
    assert_eq!(law.gram, original_gram);
    assert_eq!(law.gram_carry.0, before_gram.0);
    assert_eq!(parts.len(), 16);
    assert!(parts.iter().all(|(carrier, _, _)| *carrier == Carrier::Map));
    let mut positive = 0;
    let mut negative = 0;
    for (_, i, e) in &parts {
        let kept = law.map_carry.at(*i);
        let old = before.at(*i);
        let reconstructed = crate::ratio::add_canonical(&kept, e);
        assert!(reconstructed.numer() == old.numer() && reconstructed.denom() == old.denom(), "the exact signed split reconstructs its original canonical operand");
        assert!(dyadic_coordinate(&kept, fine.exponent()).is_some());
        assert!((e.numer().abs() << fine.exponent() as usize) <= *e.denom());
        positive += usize::from(e.is_positive());
        negative += usize::from(e.is_negative());
    }
    assert!(positive > 0 && negative > 0);
    let state = law.receiving_release().unwrap();
    assert_eq!(state.map_bound().numer(), &BigInt::one());
    assert_eq!(state.map_bound().denom(), &fine.scale());
    assert!(state.gram_bound().is_zero());
    assert!(state.release_budget().is_zero());
    println!("migration_profile fixture=authentic_width_synthetic map_entries=16 gram_entries=16 map_denominator_bits_min=1408032 map_denominator_bits_max=1552424 map_mesh=1246 gram_mesh=7 fine_map=1273 fine_gram=34 map_parts={} gram_parts=0 positive_parts={positive} negative_parts={negative} setup_ns={setup_ns} migration_ns={migration_ns} whole_ns={}", parts.len(), started.elapsed().as_nanos());
}
