use super::*;

#[test]
fn wide_exact_map_addition_keeps_the_original_quotient_remainder_and_stroke() {
    let mesh = Lattice::new(4);
    for sign in [-1, 1] {
      for update_denominator in [37, 5] {
        let mut normal = law(mesh);
        let denominator = (BigInt::one() << 4096usize) + 43;
        let previous = Rat::new(BigInt::from(sign), denominator);
        normal.map_carry.0.insert(0, previous.clone());
        let update = rat(sign, update_denominator);
        let expected = mesh.div_rem(&(&update + &previous));
        let mut entries = normal.map.entries().to_vec();
        let mut updates = vec![Rat::zero(); entries.len()]; updates[0] = update.clone();
        let mut stroke = BudgetedCarry::new(mesh, 17);
        deposit_map(&mut normal.map_carry, &mut stroke, normal.map_codec,
            &mut entries, &updates).unwrap();
        assert_eq!(entries[0], Rat::new(expected.0.clone(), mesh.scale()));
        assert_eq!(normal.map_carry.at(0).numer(), expected.1.numer());
        assert_eq!(normal.map_carry.at(0).denom(), expected.1.denom());
        assert_eq!(stroke.staged[&(Carrier::Map, 0)], (Rat::zero(), expected.0));
        assert_eq!(&entries[0] + normal.map_carry.at(0), &update + previous);
        assert!(stroke.released().is_empty());
        assert_eq!(stroke.clock(), 17);
      }
    }
}

#[test]
fn native_map_start_keeps_current_point_then_retains_and_lands_actual_tiny_stroke() {
    for sign in [-1, 1] {
        let mesh = Lattice::new(4);
        let rule = ChartRule::new(mesh, 16);
        let mut normal = NormalLaw::with_receiving_prior(ExactRatMatrix::zero(4, 2).unwrap(), 0);
        let mut stroke = BudgetedCarry::new(mesh, 17);
        let before = normal.clone();
        assert!(start_native_map(&mut normal, &stroke, &rule).unwrap());
        let mut same = normal.clone(); same.map_codec = None;
        assert_eq!(same, before);
        let actual = Rat::from_integer(sign.into()) * Lattice::new(100).unit();
        let mut updates = vec![Rat::zero(); 8]; updates[0] = actual.clone();
        let mut entries = normal.map.entries().to_vec();
        deposit_map(&mut normal.map_carry, &mut stroke, normal.map_codec,
            &mut entries, &updates).unwrap();
        normal.map = flat_matrix(4, 2, entries).unwrap();
        assert!(normal.map.entries().iter().all(Rat::is_zero));
        assert_eq!(normal.map_carry.at(0), actual);
        assert!(stroke.released().is_empty());
        let fine = adaptive_map(&normal, &stroke).unwrap().unwrap();
        assert_ne!(fine.law.map, normal.map);
        assert_eq!(&fine.law.map.entries()[0] + fine.law.map_carry.at(0), actual);
        assert_eq!(fine.stroke.clock(), 17);
        assert_eq!(fine.law.gram, normal.gram);
        assert_eq!(fine.law.chart, normal.chart);
        assert_eq!(fine.law.phase, normal.phase);
        assert_eq!(fine.law.located, normal.located);
        let mut text = String::new(); write_law(&mut text, &fine.law);
        assert_eq!(read_law(&mut text.lines(), fine.law.map.clone()).unwrap(), fine.law);
    }
}

#[test]
fn native_map_start_refuses_foreign_mesh_staged_map_and_bad_cell_before_writes() {
    let mesh = Lattice::new(4);
    let rule = ChartRule::new(mesh, 16);
    let mut law = NormalLaw::with_receiving_prior(ExactRatMatrix::zero(4, 2).unwrap(), 0);
    for bad in 0..3 {
        let mut stroke = BudgetedCarry::new(mesh, 3);
        let mut current = law.clone();
        if bad == 0 { stroke = BudgetedCarry::new(Lattice::new(5), 3); }
        if bad == 1 { stroke.staged.insert((Carrier::Map, 0), (Rat::zero(), BigInt::zero())); }
        if bad == 2 { current.map_carry.0.insert(0, mesh.unit() / integer(2)); }
        let before = (current.clone(), stroke.clone());
        assert!(start_native_map(&mut current, &stroke, &rule).is_err());
        assert_eq!((current, stroke), before);
    }
    law.carrier = crate::hnn::receiving::ReceivingCarrier::SourceObserver;
    let before = law.clone();
    assert!(!start_native_map(&mut law, &BudgetedCarry::new(mesh, 3), &rule).unwrap());
    assert_eq!(law, before);
}

fn law(mesh: Lattice) -> NormalLaw {
    let mut law = NormalLaw::with_receiving_prior(ExactRatMatrix::zero(4, 2).unwrap(), 0);
    law.map_codec = Some(MapCodec {
        mesh,
        grain: 16,
        rows: 4,
        columns: 2,
    });
    law
}

#[test]
fn adaptive_map_keeps_signed_cells_full_carry_and_live_native_stroke() {
    for remainder in [rat(-1, 2), rat(-1, 4), rat(1, 4), rat(1, 37)] {
        let mut old = law(Lattice::new(0));
        old.map_carry.0.insert(0, remainder);
        old.map_carry.0.insert(3, rat(-1, 113)); // a distinct idle coordinate is preserved
        let mut stroke = BudgetedCarry::new(Lattice::new(9), 17);
        stroke
            .staged
            .insert((Carrier::Map, 0), (Rat::zero(), BigInt::from(-3)));
        stroke
            .staged
            .insert((Carrier::Gram, 1), (rat(1, 1024), BigInt::from(5)));
        stroke.moved = true;
        let before = (old.clone(), stroke.clone());
        let next = adaptive_map(&old, &stroke).unwrap().unwrap();
        assert_eq!((old.clone(), stroke.clone()), before);
        assert!(next.to.unit() / integer(2) < next.largest);
        if next.levels > 0 {
            assert!(next.to.unit() >= next.largest);
        }
        assert_eq!(next.stroke.clock(), 17);
        assert_eq!(next.stroke.lattice(), Lattice::new(9));
        assert_eq!(
            next.stroke.staged[&(Carrier::Gram, 1)],
            stroke.staged[&(Carrier::Gram, 1)]
        );
        assert_eq!(next.stroke.released(), stroke.released());
        assert_eq!(
            (
                &next.law.gram,
                &next.law.gram_carry,
                &next.law.chart,
                &next.law.located,
                &next.law.phase
            ),
            (
                &old.gram,
                &old.gram_carry,
                &old.chart,
                &old.located,
                &old.phase
            )
        );
        assert_eq!(next.law.map_codec.unwrap().grain, 16);
        let half = next.to.unit() / integer(2);
        for i in 0..old.map.entries().len() {
            assert_eq!(
                &next.law.map.entries()[i] + next.law.map_carry.at(i),
                &old.map.entries()[i] + old.map_carry.at(i)
            );
            assert!(next.law.map_carry.at(i) >= -&half && next.law.map_carry.at(i) < half);
            let previous = stroke
                .staged
                .get(&(Carrier::Map, i))
                .map_or_else(BigInt::zero, |(_, q)| q.clone());
            let current = next
                .stroke
                .staged
                .get(&(Carrier::Map, i))
                .map_or_else(BigInt::zero, |(_, q)| q.clone());
            assert_eq!(
                Rat::new(current, next.to.scale()),
                Rat::new(previous, next.from.scale()) + &next.law.map.entries()[i]
                    - &old.map.entries()[i]
            );
        }
        assert_ne!(
            next.law.map.apply(&[Rat::one(), Rat::zero()]).unwrap(),
            old.map.apply(&[Rat::one(), Rat::zero()]).unwrap()
        );
    }
}

#[test]
fn adaptive_map_does_not_wake_zero_carry_or_accept_foreign_extent_or_release_mode() {
    let zero = law(Lattice::new(0));
    let stroke = BudgetedCarry::new(Lattice::new(4), 3);
    assert!(adaptive_map(&zero, &stroke).unwrap().is_none());
    let mut invalid = zero.clone();
    invalid.map_carry.0.insert(99, rat(1, 7));
    assert!(adaptive_map(&invalid, &stroke).is_err());
    invalid = zero.clone();
    invalid.map_carry.0.insert(0, rat(1, 2)); // excluded upper tie
    assert!(adaptive_map(&invalid, &stroke).is_err());
    invalid = zero;
    invalid.map_carry.0.insert(0, rat(1, 7));
    let mut wrong = stroke.clone();
    wrong
        .staged
        .insert((Carrier::Map, 0), (rat(1, 100), BigInt::zero()));
    let before = (invalid.clone(), wrong.clone());
    assert!(adaptive_map(&invalid, &wrong).is_err());
    assert_eq!((invalid, wrong), before);
}

#[test]
fn adaptive_map_reexpresses_the_actual_moved_prior_once_without_changing_its_statistics() {
    let mesh = Lattice::new(0);
    let rule = ChartRule::new(mesh, 16);
    let mut old = law(mesh);
    old.chart = NormalLaw::with_receiving_prior(ExactRatMatrix::zero(4, 2).unwrap(), 1).chart;
    old.gram = vec![vec![integer(2), Rat::zero()], vec![Rat::zero(), integer(2)]];
    old.located = Some(LocatedPrior::from_parts(
        1,
        Rat::zero(),
        Rat::one(),
        Rat::one(),
        std::array::from_fn(|_| Rat::zero()),
    ));
    old.map_carry.0.insert(0, rat(1, 64));
    let mut stroke = BudgetedCarry::new(mesh, 11);
    let (native, prior) = old.moved_prior(&rule, &mut stroke).unwrap().unwrap();
    assert_eq!((prior.from, prior.to, prior.held), (1, 0, None));
    assert_eq!(native.map_carry.at(0), rat(1, 32));
    let next = adaptive_map(&native, &stroke).unwrap().unwrap();
    assert_eq!(
        (
            &next.law.gram,
            &next.law.chart,
            &next.law.located,
            &next.law.phase
        ),
        (&native.gram, &native.chart, &native.located, &native.phase)
    );
    for i in 0..old.map.entries().len() {
        assert_eq!(
            &next.law.map.entries()[i] + next.law.map_carry.at(i),
            integer(2) * (&old.map.entries()[i] + old.map_carry.at(i))
        );
    }
    assert_eq!(next.stroke.clock(), 11);
}

#[test]
fn metric_derived_cell_is_finite_and_includes_the_complete_old_total() {
    let mut native = law(Lattice::new(0));
    for (i, sign) in [(0, 1), (2, -1), (4, 1), (6, -1)] {
        native.map_carry.0.insert(i, integer(sign) * rat(2, 5));
    }
    let original = native.map.clone();
    let metric = vec![
        vec![rat(17, 16), Rat::zero()],
        vec![Rat::zero(), Rat::one()],
    ];
    let stroke = BudgetedCarry::new(Lattice::new(7), 4);
    let first = adaptive_map(&native, &stroke).unwrap().unwrap();
    let (first_q, _, _) =
        crate::hnn::constitution::response::local_map_metric(&original, &first.law.map, &metric)
            .unwrap();
    assert_eq!(first_q, rat(17, 16));
    let (levels, total_q, _, _) = excursion_levels(&native, &original, &metric, &Rat::one())
        .unwrap()
        .unwrap();
    assert_eq!(total_q, rat(17, 25));
    assert!(levels > first.levels);
    let next = adaptive_map_at(&native, &stroke, levels).unwrap().unwrap();
    let (q, _, _) =
        crate::hnn::constitution::response::local_map_metric(&original, &next.law.map, &metric)
            .unwrap();
    assert!(q <= Rat::one());
    for i in 0..original.entries().len() {
        assert_eq!(
            &next.law.map.entries()[i] + next.law.map_carry.at(i),
            native.map_carry.at(i)
        );
    }
    assert!(
        excursion_levels(&native, &original, &metric, &rat(1, 2))
            .unwrap()
            .is_none()
    );
}
