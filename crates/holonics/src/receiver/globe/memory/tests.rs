use super::*;
use crate::ratio::{integer, rat};
use num_traits::Zero;

fn matrix(rows: &[&[i64]]) -> ExactRatMatrix {
    ExactRatMatrix::shaped(
        rows.len(),
        rows.first().map_or(0, |row| row.len()),
        rows.iter()
            .map(|row| row.iter().map(|&v| integer(v)).collect())
            .collect(),
    )
    .unwrap()
}

fn operators() -> (
    ExactRatMatrix,
    ExactRatMatrix,
    ExactRatMatrix,
    ExactRatMatrix,
) {
    let t = ExactRatMatrix::shaped(
        3,
        3,
        vec![
            vec![rat(1, 2), Rat::zero(), Rat::zero()],
            vec![Rat::zero(), Rat::zero(), integer(-1)],
            vec![Rat::zero(), integer(1), Rat::zero()],
        ],
    )
    .unwrap();
    (
        t,
        matrix(&[&[1], &[0], &[0]]),
        matrix(&[&[2, 0, 0]]),
        ExactRatMatrix::from_diagonal(vec![rat(1, 3)]).unwrap(),
    )
}

fn memory() -> ReflectedBoundaryMemory {
    let (t, b, c, d) = operators();
    ReflectedBoundaryMemory::new(
        t,
        b,
        c,
        d,
        LinearRestriction::new(matrix(&[&[1, 0, 0]])).unwrap(),
    )
    .unwrap()
    .0
}

fn fine_step(t: &ExactRatMatrix, b: &ExactRatMatrix, x: &[Rat], u: &[Rat]) -> Vec<Rat> {
    t.apply(x)
        .unwrap()
        .iter()
        .zip(b.apply(u).unwrap())
        .map(|(x, f)| x + f)
        .collect()
}

fn dot(a: &[Rat], b: &[Rat]) -> Rat {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).map(|(a, b)| a * b).sum()
}

#[test]
fn initialized_latent_motion_and_driven_port_faces_reopen_at_each_actual_clock() {
    let law = memory();
    let mut fine = vec![integer(3), integer(2), integer(-1)];
    let (mut point, cost) = law.fold(&fine, 73).unwrap();
    assert!(!cost.multiplications.is_zero());
    assert!(point.latent_at_origin().iter().any(|r| !r.is_zero()));
    let original_latent = point.latent_at_origin().to_vec();
    let covector = vec![integer(1), integer(2), integer(3)];
    for (at, input) in [1, -2, 0, 3, 0].into_iter().enumerate() {
        let u = vec![integer(input)];
        let expected: Vec<Rat> = law
            .read()
            .apply(&fine)
            .unwrap()
            .iter()
            .zip(law.direct().apply(&u).unwrap())
            .map(|(a, b)| a + b)
            .collect();
        let (paired, cost) = law.paired(&point, &covector).unwrap();
        assert_eq!(paired.total, dot(&covector, &fine));
        assert_eq!(&paired.coarse + &paired.latent, paired.total);
        assert!(!cost.entries_written.is_zero());
        let (next, face, cost) = law.advance(&point, &u).unwrap();
        assert_eq!(face.face, expected);
        assert_eq!(
            face.coarse
                .iter()
                .zip(&face.direct)
                .map(|(a, b)| a + b)
                .collect::<Vec<_>>(),
            face.face
        );
        fine = fine_step(law.transition(), law.input(), &fine, &u);
        assert_eq!(next.current_tick(), 74 + at as u64);
        assert_eq!(next.origin_tick(), 73);
        assert_eq!(next.latent_at_origin(), original_latent);
        let (opened, reopen_cost) = law.reopen(&next).unwrap();
        assert_eq!(opened, fine);
        if at % 4 == 3 {
            assert_eq!(&opened[1..], &original_latent);
        } else {
            assert_ne!(&opened[1..], &original_latent);
        }
        assert!(!cost.multiplications.is_zero());
        assert!(!reopen_cost.multiplications.is_zero());
        assert!(law.carrier_bits(&next).unwrap() > 0);
        point = next;
    }
}

#[test]
fn chord_midpoint_conversion_keeps_free_response_and_zero_lag_feedthrough() {
    let a = ExactRatMatrix::shaped(
        3,
        3,
        vec![
            vec![rat(-2, 3), Rat::zero(), Rat::zero()],
            vec![Rat::zero(), Rat::zero(), integer(-2)],
            vec![Rat::zero(), integer(2), Rat::zero()],
        ],
    )
    .unwrap();
    let b = ExactRatMatrix::shaped(
        3,
        1,
        vec![vec![rat(4, 3)], vec![Rat::zero()], vec![Rat::zero()]],
    )
    .unwrap();
    let c = matrix(&[&[1, 0, 0]]);
    let d = ExactRatMatrix::from_diagonal(vec![rat(1, 7)]).unwrap();
    let chord = CausalChord::new(a, b, c.clone()).unwrap();
    let (law, cost) = chord
        .reflected_memory(
            &integer(1),
            d.clone(),
            LinearRestriction::new(matrix(&[&[1, 0, 0]])).unwrap(),
        )
        .unwrap();
    assert_eq!(law.transition(), &operators().0);
    assert_eq!(law.input(), &matrix(&[&[1], &[0], &[0]]));
    assert_eq!(law.read().get(0, 0).unwrap(), &rat(3, 4));
    assert_eq!(law.direct().get(0, 0).unwrap(), &rat(9, 14));
    assert!(!cost.divisions.is_zero());
    assert_eq!(
        chord.series(&integer(1), 1).unwrap()[0].get(0, 0).unwrap(),
        &rat(1, 2)
    );
    let mut fine = vec![integer(3), integer(2), integer(-1)];
    let (mut point, _) = law.fold(&fine, 19).unwrap();
    for input in [2, 0, -1] {
        let u = vec![integer(input)];
        let next_fine = fine_step(law.transition(), law.input(), &fine, &u);
        let midpoint: Vec<Rat> = fine
            .iter()
            .zip(&next_fine)
            .map(|(a, b)| (a + b) * rat(1, 2))
            .collect();
        let expected: Vec<Rat> = c
            .apply(&midpoint)
            .unwrap()
            .iter()
            .zip(d.apply(&u).unwrap())
            .map(|(a, b)| a + b)
            .collect();
        let (next, read, _) = law.advance(&point, &u).unwrap();
        assert_eq!(read.face, expected);
        assert_eq!(law.reopen(&next).unwrap().0, next_fine);
        fine = next_fine;
        point = next;
    }
}

#[test]
fn a_quiet_clocked_memory_cold_reopens_before_a_new_reader_hears_it() {
    let law = memory();
    let initial = vec![integer(3), integer(2), integer(-1)];
    let (point, _) = law.fold(&initial, 100).unwrap();
    let (quiet, cost) = law.advance_quiet(&point, 5).unwrap();
    let mut actual = initial.clone();
    for _ in 0..5 {
        actual = law.transition().apply(&actual).unwrap();
    }
    let (t, b, c, d) = operators();
    let fresh = ReflectedBoundaryMemory::new(
        t,
        b,
        c,
        d,
        LinearRestriction::new(matrix(&[&[1, 0, 0]])).unwrap(),
    )
    .unwrap()
    .0;
    let (cold, _) = fresh
        .restore(
            quiet.coarse().to_vec(),
            quiet.latent_at_origin().to_vec(),
            quiet.origin_tick(),
            quiet.current_tick(),
        )
        .unwrap();
    assert_eq!(fresh.reopen(&cold).unwrap().0, actual);
    assert_eq!(law.reopen(&quiet).unwrap().0, actual);
    assert!(!cost.multiplications.is_zero());
    let new_reader = vec![Rat::zero(), integer(1), integer(2)];
    let (pair, _) = fresh.paired(&cold, &new_reader).unwrap();
    assert!(!pair.latent.is_zero());
    assert_eq!(pair.total, dot(&new_reader, &actual));
    assert_ne!(pair.total, dot(&new_reader, &initial));
    let (t, b, _, d) = operators();
    assert!(
        ReflectedBoundaryMemory::new(
            t,
            b,
            matrix(&[&[0, 1, 2]]),
            d,
            LinearRestriction::new(matrix(&[&[1, 0, 0]])).unwrap()
        )
        .is_err()
    );
}

#[test]
fn redundant_coarse_faces_are_checked_on_their_actual_image() {
    let (t, b, c, d) = operators();
    let law = ReflectedBoundaryMemory::new(
        t,
        b,
        c,
        d,
        LinearRestriction::new(matrix(&[&[1, 0, 0], &[2, 0, 0]])).unwrap(),
    )
    .unwrap()
    .0;
    let fine = vec![integer(3), integer(2), integer(-1)];
    let (point, _) = law.fold(&fine, 5).unwrap();
    assert_eq!(point.coarse(), &[integer(3), integer(6)]);
    assert_eq!(law.reopen(&point).unwrap().0, fine);
    assert!(
        law.restore(
            vec![integer(3), integer(7)],
            point.latent_at_origin().to_vec(),
            5,
            5
        )
        .is_err()
    );
    assert!(
        law.restore(point.coarse().to_vec(), vec![Rat::zero()], 5, 5)
            .is_err()
    );
    assert!(
        law.restore(
            point.coarse().to_vec(),
            point.latent_at_origin().to_vec(),
            5,
            4
        )
        .is_err()
    );
    assert!(law.fold(&fine[..2], 5).is_err());
    assert!(law.advance(&point, &[Rat::zero(), Rat::zero()]).is_err());
    let original = point.clone();
    let (t, b, _, d) = operators();
    let foreign =
        ReflectedBoundaryMemory::new(t, b, matrix(&[&[3, 0, 0]]), d, law.restriction().clone())
            .unwrap()
            .0;
    assert!(foreign.advance(&point, &[Rat::zero()]).is_err());
    assert_eq!(point, original);
}

#[test]
fn static_or_partial_squares_never_authorize_the_dynamic_fold() {
    let e = || LinearRestriction::new(matrix(&[&[1, 0]])).unwrap();
    let zero_input = || ExactRatMatrix::zero(2, 1).unwrap();
    let zero_direct = || ExactRatMatrix::zero(1, 1).unwrap();
    assert!(
        ReflectedBoundaryMemory::new(
            matrix(&[&[1, 1], &[0, 1]]),
            zero_input(),
            matrix(&[&[1, 0]]),
            zero_direct(),
            e()
        )
        .is_err()
    );
    assert!(
        ReflectedBoundaryMemory::new(
            matrix(&[&[1, 0], &[1, 1]]),
            zero_input(),
            matrix(&[&[1, 0]]),
            zero_direct(),
            e()
        )
        .is_err()
    );
    assert!(
        ReflectedBoundaryMemory::new(
            matrix(&[&[1, 0], &[0, 1]]),
            matrix(&[&[0], &[1]]),
            matrix(&[&[1, 0]]),
            zero_direct(),
            e()
        )
        .is_err()
    );
    assert!(
        ReflectedBoundaryMemory::new(
            matrix(&[&[1, 0], &[0, 1]]),
            zero_input(),
            matrix(&[&[0, 1]]),
            zero_direct(),
            e()
        )
        .is_err()
    );
    assert!(
        ReflectedBoundaryMemory::new(
            matrix(&[&[1, 0], &[0, 1]]),
            zero_input(),
            matrix(&[&[1]]),
            zero_direct(),
            e()
        )
        .is_err()
    );
}

#[test]
fn native_clock_carrier_and_cayley_pole_refuse_before_any_point_write() {
    let law = memory();
    let (point, _) = law
        .fold(&[integer(3), integer(2), integer(-1)], u64::MAX)
        .unwrap();
    let original = point.clone();
    assert!(law.advance(&point, &[integer(1)]).is_err());
    assert!(law.advance_quiet(&point, 1).is_err());
    assert_eq!(point, original);
    let chord = CausalChord::new(matrix(&[&[2]]), matrix(&[&[1]]), matrix(&[&[1]])).unwrap();
    let restriction = || LinearRestriction::new(matrix(&[&[1]])).unwrap();
    assert!(matches!(
        chord.reflected_memory(&integer(1), matrix(&[&[0]]), restriction()),
        Err(GlobeError::CayleyPole { .. })
    ));
    assert!(
        chord
            .reflected_memory(&Rat::zero(), matrix(&[&[0]]), restriction())
            .is_err()
    );
}
