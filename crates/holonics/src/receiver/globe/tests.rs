//! The globe receiver's acceptance (the globe record §4): (a) a two-mode arrival on a three-mode
//! globe, (b) one perceived class with its difference in the kernel, (c) a pinhole neck read as rank
//! one, (d) a gain is not a response; and the bridge between the chord's partial fractions and the
//! modal projectors that the port consumer stands on.

use super::*;
use crate::ratio::{integer, rat};

fn matrix(rows: &[&[i64]]) -> ExactRatMatrix {
    ExactRatMatrix::new(rows.iter().map(|row| row.iter().map(|x| integer(*x)).collect()).collect()).expect("well formed")
}

fn poly(coefficients: &[i64]) -> RationalPolynomial {
    RationalPolynomial::new(coefficients.iter().map(|c| integer(*c)).collect())
}

fn ints(values: &[i64]) -> Vec<Rat> {
    values.iter().map(|x| integer(*x)).collect()
}

/// `T M T⁻¹` for the rational unimodular chart `T` below: the chord is a property of the current,
/// not of the coordinates (`Foundation/CausalChord.rebase_transfer`), so every reading below is
/// taken in a chart where no mode sits on its own coordinates.
fn chart(extent: usize) -> (ExactRatMatrix, ExactRatMatrix) {
    let t = ExactRatMatrix::new(
        (0..extent)
            .map(|i| {
                (0..extent)
                    .map(|j| match j.cmp(&i) {
                        std::cmp::Ordering::Equal => integer(1),
                        std::cmp::Ordering::Greater if j == i + 1 => integer(2),
                        std::cmp::Ordering::Greater if j == i + 3 => integer(-1),
                        _ => integer(0),
                    })
                    .collect()
            })
            .collect(),
    )
    .expect("square");
    let inverse = t.inverse().expect("unimodular");
    (t, inverse)
}

/// Three lines: `s² + 1` (`[[0, −1], [1, 0]]`), `s² + 2s + 5` (`[[−1, −2], [2, −1]]`) and `s² + 9`
/// (`[[0, −3], [3, 0]]`), driven through two channels: channel 0 reaches lines 1 and 3, channel 1
/// lines 2 and 3 (with the opposite orientation), and read on both coordinates of every block.
fn three_line_globe() -> (ExactRatMatrix, ExactRatMatrix, ExactRatMatrix) {
    let interior = matrix(&[
        &[0, -1, 0, 0, 0, 0],
        &[1, 0, 0, 0, 0, 0],
        &[0, 0, -1, -2, 0, 0],
        &[0, 0, 2, -1, 0, 0],
        &[0, 0, 0, 0, 0, -3],
        &[0, 0, 0, 0, 3, 0],
    ]);
    let boundary = matrix(&[&[1, 0], &[0, 0], &[0, 1], &[0, 0], &[1, -1], &[0, 0]]);
    let read = matrix(&[&[1, 0, 1, 0, 1, 0], &[0, 1, 0, 1, 0, 1]]);
    let (t, inverse) = chart(6);
    (
        t.multiply(&interior).unwrap().multiply(&inverse).unwrap(),
        t.multiply(&boundary).unwrap(),
        read.multiply(&inverse).unwrap(),
    )
}

/// **(a) A two-mode arrival on a three-mode globe reports exactly its two excited modes**, with their
/// exact partial-fraction numerators, and nothing on the unexcited mode. The arrival `(1, 1)` meets
/// line 3 through `+1` and `−1` and cancels there: `s/(s² + 1)`-type content on line 1 with numerator
/// `(s, 1)`, on line 2 `(s + 1, 2)`, and `s² + 9` silent.
#[test]
fn a_two_mode_arrival_on_a_three_mode_globe_reports_its_two_modes_and_nothing_else() {
    let (interior, boundary, read) = three_line_globe();
    let chord = CausalChord::new(interior, boundary, read).expect("chord");
    assert_eq!(chord.denominator(), &poly(&[1, 0, 1]).times(&poly(&[5, 2, 1])).times(&poly(&[9, 0, 1])));
    let factors: Vec<_> = chord.modes().iter().map(|mode| (mode.factor().clone(), mode.multiplicity(), mode.order())).collect();
    assert_eq!(factors, vec![(poly(&[1, 0, 1]), 1, 1), (poly(&[5, 2, 1]), 1, 1), (poly(&[9, 0, 1]), 1, 1)]);
    // Placement: two conserving lines on the axis, one decaying.
    let placement: Vec<_> = chord.modes().iter().map(|mode| (mode.half_plane().left, mode.half_plane().axis, mode.half_plane().right)).collect();
    assert_eq!(placement, vec![(0, 2, 0), (2, 0, 0), (0, 2, 0)]);

    let reading = chord.excite(&ints(&[1, 1])).expect("excited");
    assert_eq!(
        reading.readings,
        vec![
            ModalReading { mode: 0, order: 1, numerator: vec![poly(&[0, 1]), poly(&[1])] },
            ModalReading { mode: 1, order: 1, numerator: vec![poly(&[1, 1]), poly(&[2])] },
        ]
    );
    assert_eq!(reading.silent, vec![2]);
    // One channel alone reaches its own line and line 3.
    assert_eq!(chord.excite(&ints(&[1, 0])).expect("excited").excited(), vec![0, 2]);
    assert_eq!(chord.excite(&ints(&[0, 1])).expect("excited").excited(), vec![1, 2]);
    // The simple line's residue in ℚ[x]/(x² + 1): (s, 1)/(s² + 1) has residues (1/2, −x/2) at x = i.
    let residue = chord.modes()[0].residue().expect("simple");
    let column: Vec<_> = residue.apply(&ints(&[1, 1])).expect("applied");
    assert_eq!(column, vec![RationalPolynomial::constant(rat(1, 2)), RationalPolynomial::new(vec![integer(0), rat(-1, 2)])]);
}

/// The atlas's irrational residue: `1/(s² − 2)` has the residue `x/4` (`√2/4` at `√2`).
#[test]
fn an_irrational_line_carries_its_residue_in_its_own_field() {
    let chord = CausalChord::new(matrix(&[&[0, 2], &[1, 0]]), matrix(&[&[1], &[0]]), matrix(&[&[0, 1]])).expect("chord");
    assert_eq!(chord.modes().len(), 1);
    let mode = &chord.modes()[0];
    assert_eq!(mode.factor(), &poly(&[-2, 0, 1]));
    assert_eq!(mode.numerator().entry(0, 0), Some(&poly(&[1])));
    assert_eq!(mode.residue().and_then(|r| r.entry(0, 0)), Some(&RationalPolynomial::new(vec![integer(0), rat(1, 4)])));
    assert_eq!((mode.half_plane().left, mode.half_plane().right), (1, 1));
}

/// **Cancellation is reported, never lost** (atlas `resolvent.pole-cancellation`): `A = diag(1, 2)`,
/// `B = C = e₁`: the line `s − 2` stays in the chord with order zero; widening the read to `C = I`
/// with `B = (1, 1)ᵀ` recovers it.
#[test]
fn a_cancelled_line_stays_with_order_zero() {
    let interior = matrix(&[&[1, 0], &[0, 2]]);
    let narrow = CausalChord::new(interior.clone(), matrix(&[&[1], &[0]]), matrix(&[&[1, 0]])).expect("chord");
    let orders: Vec<_> = narrow.modes().iter().map(|m| (m.factor().clone(), m.order())).collect();
    assert_eq!(orders, vec![(poly(&[-2, 1]), 0), (poly(&[-1, 1]), 1)]);
    assert_eq!(narrow.excite(&ints(&[1])).unwrap().silent, vec![0]);
    let wide = CausalChord::new(interior, matrix(&[&[1], &[1]]), matrix(&[&[1, 0], &[0, 1]])).expect("chord");
    assert!(wide.modes().iter().all(|m| m.order() == 1));
}

/// **The modes in the state are the chord's partial fractions**: `C P_k (sI − A)⁻¹ B = N_k/p_k^(m_k)`
/// at sampled rational points, the resolvent inverted directly, and `Σ_k` of the blocks is `H`.
#[test]
fn the_modal_projectors_read_the_chord_partial_fractions() {
    let (interior, boundary, read) = three_line_globe();
    let chord = CausalChord::new(interior.clone(), boundary.clone(), read.clone()).expect("chord");
    for point in [rat(1, 2), integer(3), rat(-7, 3)] {
        let resolvent = ExactRatMatrix::identity(6).unwrap().scaled(&point).subtract(&interior).unwrap().inverse().unwrap();
        let mut sum = ExactRatMatrix::zero(2, 2).unwrap();
        for mode in chord.modes() {
            let through_state = read.multiply(mode.projector()).unwrap().multiply(&resolvent).unwrap().multiply(&boundary).unwrap();
            let denominator = (0..mode.order()).fold(Rat::one(), |p, _| p * mode.factor().evaluate(&point));
            let fraction = mode.numerator().at(&point).unwrap().scaled(&(Rat::one() / denominator));
            assert_eq!(through_state, fraction);
            sum = sum.add(&fraction).unwrap();
        }
        assert_eq!(Some(sum), chord.at(&point).unwrap());
        assert_eq!(chord.at(&point).unwrap(), Some(read.multiply(&resolvent).unwrap().multiply(&boundary).unwrap()));
    }
    // At a line the resolvent does not exist.
    assert_eq!(chord.at(&integer(0)).unwrap().map(|_| ()), Some(()));
    let real_line = CausalChord::new(matrix(&[&[1, 0], &[0, 2]]), matrix(&[&[1], &[1]]), matrix(&[&[1, 1]])).unwrap();
    assert_eq!(real_line.at(&integer(2)).unwrap(), None);
}

/// **(b) Two different arrivals of equal colour are one perceived class**, their difference in the
/// reported kernel. Three arrival channels project onto the globe's two-channel boundary by the
/// restriction `π = [[1, 0, 1], [0, 1, 1]]`, which keeps its residual `u − σπu`; `(1, 2, 0)` and
/// `(2, 3, −1)` differ by `(−1, −1, 1) ∈ ker π`.
#[test]
fn two_arrivals_of_equal_colour_are_one_class_with_their_difference_in_the_kernel() {
    let (interior, boundary, read) = three_line_globe();
    let projection = LinearRestriction::new(matrix(&[&[1, 0, 1], &[0, 1, 1]])).expect("restriction");
    let globe = GlobeReceiver::new(interior, boundary, read, projection).expect("globe");
    let first = ints(&[1, 2, 0]);
    let second = ints(&[2, 3, -1]);
    let (a, b) = (globe.read(&first).unwrap(), globe.read(&second).unwrap());
    assert_eq!(a.excitation, b.excitation);
    assert_eq!(a.crossed, b.crossed);
    assert_ne!(a.residual, b.residual);
    let kernel = globe.kernel().unwrap();
    assert_eq!(kernel.len(), 1);
    match globe.compare(&first, &second).unwrap() {
        PerceivedClass::One { difference, coordinates } => {
            assert_eq!(difference, ints(&[-1, -1, 1]));
            let rebuilt: Vec<Rat> = (0..3).map(|i| kernel.iter().zip(&coordinates).map(|(v, c)| &v[i] * c).sum()).collect();
            assert_eq!(rebuilt, difference);
        }
        other => panic!("one class expected, read {other:?}"),
    }
    // A difference that crosses is separated on exactly the modes it excites: (0, 0, 1) crosses as
    // (1, 1), which cancels on line 3.
    assert_eq!(globe.compare(&ints(&[1, 2, 1]), &first).unwrap(), PerceivedClass::Separated { modes: vec![0, 1] });
    // The reading is never one scalar: two arrivals that agree on line 1 are separated on lines 2
    // and 3, each named.
    assert_eq!(globe.compare(&ints(&[1, 0, 0]), &ints(&[1, 1, 0])).unwrap(), PerceivedClass::Separated { modes: vec![1, 2] });
}

/// **(c) Behind a pinhole the transfer has rank exactly one.** An upstream medium driven through two
/// channels, a downstream globe read on two, joined by the neck `A₂₁ = (1, 2)ᵀ(1, −1)` with feedback
/// `A₁₂ = I`: `rank H(s) = 1` at sampled rational `s`, and the receiver reports one independent
/// reading through a full-width projection. The full-rank neck `A₂₁ = I` reads two.
#[test]
fn a_pinhole_neck_is_read_as_rank_one() {
    let chain = |neck: [[i64; 2]; 2]| {
        matrix(&[
            &[0, -1, 1, 0],
            &[1, -1, 0, 1],
            &[neck[0][0], neck[0][1], 0, -2],
            &[neck[1][0], neck[1][1], 2, 0],
        ])
    };
    let source = matrix(&[&[1, 0], &[0, 1], &[0, 0], &[0, 0]]);
    let read = matrix(&[&[0, 0, 1, 0], &[0, 0, 0, 1]]);
    let identity = LinearRestriction::new(ExactRatMatrix::identity(2).unwrap()).unwrap();
    let pinhole = GlobeReceiver::new(chain([[1, -1], [2, -2]]), source.clone(), read.clone(), identity.clone()).expect("globe");
    for point in [rat(1, 2), integer(3), rat(-7, 3), integer(11)] {
        let transfer = pinhole.chord().at(&point).unwrap().expect("off the lines");
        assert_eq!(transfer.rank().unwrap(), 1);
    }
    let neck = pinhole.neck().unwrap();
    assert_eq!((neck.width, neck.read.rank), (2, 1));
    // Every arrival's reading at a sampled point lies on one line.
    let point = integer(3);
    let at = |u: &[Rat]| pinhole.chord().numerator().apply(u).unwrap().iter().map(|p| p.evaluate(&point)).collect::<Vec<_>>();
    let readings = ExactRatMatrix::new(vec![at(&ints(&[1, 0])), at(&ints(&[0, 1])), at(&ints(&[2, -5]))]).unwrap();
    assert_eq!(readings.rank().unwrap(), 1);

    let open = GlobeReceiver::new(chain([[1, 0], [0, 1]]), source, read, identity).expect("globe");
    assert_eq!(open.neck().unwrap().read.rank, 2);
    // A projection of width one is a neck too: rank H ≤ rank π.
    let narrow = LinearRestriction::new(matrix(&[&[1, 1]])).unwrap();
    let (interior, boundary, read) = three_line_globe();
    let through = GlobeReceiver::new(interior, boundary.multiply(&matrix(&[&[1], &[1]])).unwrap(), read, narrow).expect("globe");
    let neck = through.neck().unwrap();
    assert_eq!((neck.width, neck.read.rank), (1, 1));
}

/// **(d) A gain is not a response** (Epime's review): the skew laws `[[0, −1], [1, 0]]` and
/// `[[0, −2], [2, 0]]` with `B = e₀`, `C = e₀ᵀ` read `s/(s² + 1)` and `s/(s² + 4)`; their ratio is
/// `2/5` at `s = 1` and `5/8` at `s = 2`, so no constant multiplier maps one to the other, and their
/// lines differ.
#[test]
fn a_gain_is_not_a_response() {
    let read = |omega: i64| CausalChord::new(matrix(&[&[0, -omega], &[omega, 0]]), matrix(&[&[1], &[0]]), matrix(&[&[1, 0]])).expect("chord");
    let (first, second) = (read(1), read(2));
    assert_eq!(first.numerator().entry(0, 0), Some(&poly(&[0, 1])));
    assert_eq!(first.denominator(), &poly(&[1, 0, 1]));
    assert_eq!(second.numerator().entry(0, 0), Some(&poly(&[0, 1])));
    assert_eq!(second.denominator(), &poly(&[4, 0, 1]));
    let value = |chord: &CausalChord, s: i64| chord.at(&integer(s)).unwrap().unwrap().get(0, 0).unwrap().clone();
    let ratio_one = value(&second, 1) / value(&first, 1);
    let ratio_two = value(&second, 2) / value(&first, 2);
    assert_eq!((value(&first, 1), value(&second, 1)), (rat(1, 2), rat(1, 5)));
    assert_eq!((value(&first, 2), value(&second, 2)), (rat(2, 5), rat(1, 4)));
    assert_eq!(ratio_one, rat(2, 5));
    assert_eq!(ratio_two, rat(5, 8));
    assert_ne!(ratio_one, ratio_two);
    assert_ne!(first.modes()[0].factor(), second.modes()[0].factor());
}

/// **C8 at this owner: a face-preserving re-charting moves no reading** (the endgame record §3g).
/// The three-line globe read in its block chart and in the unimodular chart `(TAT⁻¹, TB, CT⁻¹)` has
/// the same lines, orders, numerators, residues and arrival readings; only the projectors move, by
/// conjugation `P′ = T P T⁻¹`, as a state-space face must.
#[test]
fn a_face_preserving_rechart_moves_no_reading() {
    let interior = matrix(&[
        &[0, -1, 0, 0, 0, 0],
        &[1, 0, 0, 0, 0, 0],
        &[0, 0, -1, -2, 0, 0],
        &[0, 0, 2, -1, 0, 0],
        &[0, 0, 0, 0, 0, -3],
        &[0, 0, 0, 0, 3, 0],
    ]);
    let boundary = matrix(&[&[1, 0], &[0, 0], &[0, 1], &[0, 0], &[1, -1], &[0, 0]]);
    let read = matrix(&[&[1, 0, 1, 0, 1, 0], &[0, 1, 0, 1, 0, 1]]);
    let block = CausalChord::new(interior, boundary, read).expect("chord");
    let (a, b, c) = three_line_globe();
    let charted = CausalChord::new(a, b, c).expect("chord");
    let (t, inverse) = chart(6);
    assert_eq!(block.denominator(), charted.denominator());
    assert_eq!(block.numerator(), charted.numerator());
    for (left, right) in block.modes().iter().zip(charted.modes()) {
        assert_eq!((left.factor(), left.multiplicity(), left.order()), (right.factor(), right.multiplicity(), right.order()));
        assert_eq!((left.numerator(), left.residue()), (right.numerator(), right.residue()));
        assert_eq!(&t.multiply(left.projector()).unwrap().multiply(&inverse).unwrap(), right.projector());
    }
    for arrival in [ints(&[1, 1]), ints(&[2, -3])] {
        assert_eq!(block.excite(&arrival).unwrap(), charted.excite(&arrival).unwrap());
    }
    assert_eq!(block.kernel().unwrap(), charted.kernel().unwrap());
    assert_eq!(block.read_rank().unwrap(), charted.read_rank().unwrap());
}
