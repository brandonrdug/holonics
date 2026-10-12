//! **(e) The globe's consumer at an executing medium** (the globe record §3): a matched wave's port
//! (`hnn::wave::WavePort`) executes its own ring tick, and its news (the emission less its own free
//! continuation) read on the ring's modes (`WavePort::perceive`) equals the causal chord's partial
//! fractions (`receiver::globe`) carried by the Cayley map, mode by mode and tick by tick, exactly. A
//! wave whose spectrum vanishes on one line leaves nothing on that line at the section.

use crate::hnn::HnnError;
use crate::hnn::constitution::Lattice;
use crate::hnn::ring::{ResonatorMaterial, ResonatorOperands};
use crate::hnn::wave::{MatchedWave, WavePort};
use crate::ratio::linear::ExactRatMatrix;
use crate::ratio::polynomial::RationalPolynomial;
use crate::ratio::{Rat, integer, rat};
use num_traits::Zero;

/// A four-coordinate ring, `C = I`, `D = 0`, `K = V diag(1, 4, 9, 16) V` with `V` the symmetric
/// orthogonal `½[[1, 1, 1, 1], [1, 1, −1, −1], [1, −1, 1, −1], [1, −1, −1, 1]]`, at `Y = h = 1`.
/// Its lines are `s² + s + κ`, `κ = 1, 4, 9, 16` (discriminants `−3`, `−15`, `−35 = −5·7`,
/// `−63 = −3²·7`: each irreducible over `ℚ`), and the driven coordinate 0 meets every one.
fn four_line_port() -> WavePort {
    let half = rat(1, 2);
    let v = ExactRatMatrix::new(
        [[1, 1, 1, 1], [1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]]
            .iter()
            .map(|row| row.iter().map(|x| integer(*x) * &half).collect())
            .collect(),
    )
    .unwrap();
    let diagonal = ExactRatMatrix::from_diagonal(vec![integer(1), integer(4), integer(9), integer(16)]).unwrap();
    let stiffness = v.multiply(&diagonal).unwrap().multiply(&v).unwrap();
    let material = ResonatorMaterial::new(
        ExactRatMatrix::identity(4).unwrap(),
        stiffness,
        ExactRatMatrix::zero(4, 4).unwrap(),
        None,
    )
    .unwrap();
    let operands = ResonatorOperands::at_cut(0, &material, &integer(1), &integer(1), None).unwrap();
    WavePort::at_rest(operands, 0).unwrap()
}

fn wave(samples: Vec<Rat>) -> MatchedWave {
    MatchedWave::new(integer(1), integer(1), samples).unwrap()
}

/// `Σ_(j ≤ t) M_j a_(t−j)`, the series convolved with the arrival, as one column.
fn convolved(series: &[ExactRatMatrix], samples: &[Rat], tick: usize) -> Vec<Rat> {
    let rows = series[0].rows();
    (0..rows)
        .map(|i| (0..=tick).map(|j| series[j].get(i, 0).unwrap() * &samples[tick - j]).sum())
        .collect()
}

/// A continuing state for the port to carry before the arrival: the reading must be the news.
fn seated(port: &mut WavePort) {
    let u = vec![integer(1), integer(0), integer(-1), integer(2)];
    let w = vec![integer(0), rat(1, 2), integer(0), integer(0)];
    port.seat([u, w]).unwrap();
}

/// **The consumer equation**: every tick's news (the executed emission less the port's own free
/// continuation) is the sum of its modal shares, each mode's share is the convolution of the arrival
/// with that mode's Cayley series, and the news is the whole chord's. It holds from rest and from a
/// carried state, where the executed emission itself is not the chord's.
#[test]
fn the_port_news_read_on_its_modes_equals_the_chord_partial_fractions() {
    let globe = four_line_port().globe().unwrap();
    let factors: Vec<_> = globe.modes().iter().map(|mode| (mode.factor().clone(), mode.order())).collect();
    let line = |kappa: i64| RationalPolynomial::new(vec![integer(kappa), integer(1), integer(1)]);
    assert_eq!(factors, vec![(line(1), 1), (line(4), 1), (line(9), 1), (line(16), 1)]);
    assert_eq!(globe.excite(&[integer(1)]).unwrap().excited(), vec![0, 1, 2, 3]);

    let samples = vec![integer(3), rat(-1, 2), integer(0), integer(2), integer(1), integer(0), integer(0)];
    let terms = samples.len();
    let whole = globe.series(&integer(1), terms).unwrap();
    let modal: Vec<_> = (0..4).map(|k| globe.mode_series(k, &integer(1), terms).unwrap()).collect();
    for carried in [false, true] {
        let mut port = four_line_port();
        if carried {
            seated(&mut port);
        }
        let perception = port.perceive(&globe, &wave(samples.clone())).unwrap();
        assert_eq!(perception.ticks.len(), samples.len());
        assert_eq!(port.ticks(), samples.len());
        for (t, tick) in perception.ticks.iter().enumerate() {
            assert!(tick.closes() && perception.free[t].closes());
            let news = &perception.news[t];
            let summed: Vec<Rat> = (0..4).map(|i| (0..4).map(|k| perception.modal_news[k][t][i].clone()).sum()).collect();
            assert_eq!(&summed, news);
            assert_eq!(&convolved(&whole, &samples, t), news);
            for (k, series) in modal.iter().enumerate() {
                assert_eq!(convolved(series, &samples, t), perception.modal_news[k][t]);
            }
        }
        // From rest the free continuation is silent and the news is the emission; from a carried
        // state the emission also carries the free ringing.
        let differs = perception.ticks.iter().zip(&perception.news).any(|(tick, news)| &tick.emission() != news);
        assert_eq!(differs, carried);
        assert_eq!(perception.excited, vec![0, 1, 2, 3]);
    }
}

/// **(a) at the executing medium: a wave that misses one line leaves nothing on it.** The line
/// `s² + s + 9` is carried by the Cayley map at `h = 1` to `15z² + 10z + 11`; the arrival
/// `(15, 10, 11)` has that factor in its spectrum, so the line is excited only while the wave
/// arrives: its share of the news is zero from the fourth tick on, and the arrival leaves it nothing
/// at the section, while the other three lines keep what the arrival gave them. The port carries a
/// state throughout, which every line keeps ringing.
#[test]
fn a_wave_whose_spectrum_vanishes_on_a_line_leaves_that_line_silent() {
    let mut port = four_line_port();
    let globe = port.globe().unwrap();
    seated(&mut port);
    let samples = vec![integer(15), integer(10), integer(11), integer(0), integer(0), integer(0)];
    let perception = port.perceive(&globe, &wave(samples)).unwrap();
    assert_eq!(perception.excited, vec![0, 1, 3]);
    assert!(perception.section[2].iter().flatten().all(Zero::is_zero));
    assert!(perception.modal_news[2][..3].iter().flatten().any(|x| !x.is_zero()));
    assert!(perception.modal_news[2][3..].iter().flatten().all(Zero::is_zero));
    for k in [0, 1, 3] {
        assert!(perception.modal_news[k][3..].iter().flatten().any(|x| !x.is_zero()));
    }
    // The carried state still rings on line 2: the silence is the arrival's, not the line's.
    let state: Vec<Rat> = port.state().iter().flat_map(|part| part.iter().cloned()).collect();
    assert!(globe.modes()[2].projector().apply(&state).unwrap().iter().any(|x| !x.is_zero()));
}

/// The reading is refused for a chord that is not the port's own, and on a lattice.
#[test]
fn the_port_reads_only_its_own_globe_on_the_exact_law() {
    let mut port = four_line_port();
    let other = {
        let material = ResonatorMaterial::new(
            ExactRatMatrix::identity(2).unwrap(),
            ExactRatMatrix::identity(2).unwrap().scaled(&integer(2)),
            ExactRatMatrix::zero(2, 2).unwrap(),
            None,
        )
        .unwrap();
        let operands = ResonatorOperands::at_cut(0, &material, &integer(1), &integer(1), None).unwrap();
        WavePort::at_rest(operands, 0).unwrap().globe().unwrap()
    };
    assert!(matches!(port.perceive(&other, &wave(vec![integer(1)])), Err(HnnError::Wave { .. })));
    assert_eq!(port.ticks(), 0);
    let globe = port.globe().unwrap();
    let operands = port.operands().clone();
    let mut carried = WavePort::on_lattice(operands, 0, Lattice::new(16)).unwrap();
    assert!(matches!(carried.perceive(&globe, &wave(vec![integer(1)])), Err(HnnError::Wave { .. })));
}
