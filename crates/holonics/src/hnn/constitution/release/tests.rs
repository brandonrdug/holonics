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
