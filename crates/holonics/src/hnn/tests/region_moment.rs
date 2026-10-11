//! The region moment (`hnn::ring::RegionReceiver`; the LibriSpeech programme record §5, N1′): a ring's
//! innovation over a receiving region, relative to its free evolution, and the relative transport of two.

use num_bigint::BigInt;

use crate::geometry::motion::MoveKind;
use crate::hnn::constitution::Lattice;
use crate::hnn::ring::{RegionReceiver, ResonatorMaterial, ResonatorOperands, ScalarLatticeKernel, relative_transport, similarity};
use crate::ratio::linear::ExactRatMatrix;
use crate::ratio::{Rat, integer, rat};

fn declared_ring(t: &Rat) -> ResonatorOperands {
    let a = t / integer(32);
    let stiffness = integer(4) * (&a * &a + t * t);
    let identity = ExactRatMatrix::identity(2).unwrap();
    let material = ResonatorMaterial::new(identity.clone(), identity.scaled(&stiffness), ExactRatMatrix::zero(2, 2).unwrap(), None).unwrap();
    ResonatorOperands::at_cut(0, &material, &(integer(1) / (integer(4) * &a)), &integer(1), None).unwrap()
}

fn ladder(b: u32) -> Rat {
    rat(1, 50) * Rat::new(BigInt::from(6).pow(b), BigInt::from(5).pow(b))
}

fn drive(ticks: usize, seed: i64) -> Vec<i128> {
    let mut x: i64 = seed;
    (0..ticks)
        .map(|n| {
            x = (x * 1103515245 + 12345).rem_euclid(1 << 31);
            let envelope = 1 + (n as i64 % 300);
            i128::from(((x >> 15) % 32768 - 16384) * envelope / 300) << 17
        })
        .collect()
}

/// **(i) The corrected moment is the drive moment, on full and partial regions, from a nonzero opening.**
/// `read` refuses unless `x_end − A^R x_start − e_R = K_R a = p(A) B`; three regions (160, 160, 37 ticks) after
/// a 500-tick prefix are all admitted, and the residual is nonzero somewhere, so it is not vacuous.
#[test]
fn the_corrected_region_moment_is_the_drive_moment() {
    let lattice = Lattice::new(32);
    for b in [3u32, 14, 22] {
        let kernel = ScalarLatticeKernel::of(&declared_ring(&ladder(b)), lattice).unwrap();
        let mut receiver = RegionReceiver::of(&kernel, 0).unwrap();
        let mut state = kernel.at_rest();
        for a in drive(500, 7) {
            kernel.tick(&mut state, &[a, 0]).unwrap();
        }
        let samples = drive(357, 11);
        let mut nonzero_residual = false;
        for (start, end) in [(0usize, 160usize), (160, 320), (320, 357)] {
            let reading = receiver.read(&mut state, &samples[start..end]).unwrap();
            assert_eq!(reading.extent, end - start);
            nonzero_residual |= reading.residual.iter().any(|e| *e != Rat::from(BigInt::from(0)));
        }
        assert!(nonzero_residual, "ring {b}: the lattice residual is carried, not vacuous");
        assert_eq!(state.tick(), 857);
    }
}

/// **(ii) Under no drive the corrected moment is zero**, from the same nonzero opening: the innovation
/// cancels the ring's own transient exactly, residual included.
#[test]
fn the_free_region_moment_is_zero_after_correction() {
    let lattice = Lattice::new(32);
    let kernel = ScalarLatticeKernel::of(&declared_ring(&ladder(12)), lattice).unwrap();
    let mut receiver = RegionReceiver::of(&kernel, 0).unwrap();
    let mut state = kernel.at_rest();
    for a in drive(400, 5) {
        kernel.tick(&mut state, &[a, 0]).unwrap();
    }
    let reading = receiver.read(&mut state, &vec![0i128; 160]).unwrap();
    assert!(reading.moment.iter().all(|m| *m == Rat::from(BigInt::from(0))));
    assert!(reading.raw.iter().any(|m| *m != Rat::from(BigInt::from(0))), "the raw difference is the lattice residual");
}

/// **(iii) The similarity equations and the zero cases.** For admitted pairs `T p = n`, `det T = N/Q` and
/// `TᵀGT = (N/Q) G`; a zero moment is rest, start or stop with no class.
#[test]
fn the_relative_transport_is_the_rational_similarity() {
    let (k, c) = (rat(65, 16), integer(1));
    let pairs = [([3, -2], [5, 7]), ([1, 0], [0, 1]), ([2, 2], [-4, -4]), ([7, 1], [7, 1]), ([1, 2], [2, 4])];
    for (p, n) in pairs {
        let (p, n) = ([integer(p[0]), integer(p[1])], [integer(n[0]), integer(n[1])]);
        let t = relative_transport([&p[0], &p[1]], [&n[0], &n[1]], &k, &c).unwrap();
        let s = similarity(&t, &k, &c).unwrap();
        let tp = [&s[0][0] * &p[0] + &s[0][1] * &p[1], &s[1][0] * &p[0] + &s[1][1] * &p[1]];
        assert_eq!(tp, n, "T p = n");
        let det = &s[0][0] * &s[1][1] - &s[0][1] * &s[1][0];
        assert_eq!(det, &t.n / &t.q, "det T = N/Q");
        let g = [&k, &c];
        for i in 0..2 {
            for j in 0..2 {
                let entry = g[0] * &s[0][i] * &s[0][j] + g[1] * &s[1][i] * &s[1][j];
                let expect = if i == j { &t.n / &t.q * g[i] } else { Rat::from(BigInt::from(0)) };
                assert_eq!(entry, expect, "TᵀGT = (N/Q) G at ({i}, {j})");
            }
        }
    }
    let zero = integer(0);
    let one = integer(1);
    assert_eq!(relative_transport([&zero, &zero], [&zero, &zero], &k, &c).unwrap().kind, MoveKind::Rest);
    assert_eq!(relative_transport([&zero, &zero], [&one, &zero], &k, &c).unwrap().kind, MoveKind::Start);
    assert_eq!(relative_transport([&one, &zero], [&zero, &zero], &k, &c).unwrap().kind, MoveKind::Stop);
    assert_eq!(relative_transport([&one, &zero], [&zero, &zero], &k, &c).unwrap().quadrant, None);
    assert_eq!(relative_transport([&one, &one], [&one, &one], &k, &c).unwrap().kind, MoveKind::FreeFall);
    let two = integer(2);
    assert_eq!(relative_transport([&one, &zero], [&two, &zero], &k, &c).unwrap().kind, MoveKind::Boost);
}

/// **(v) The face is invariant to a common gain on corrected moments**: the drive scaled by −1 gives
/// exactly negated corrected moments (the kernel's lattice trajectory differs; its raw differences are
/// reported), and identical relative transports.
#[test]
fn the_relative_face_is_gain_invariant_on_corrected_moments() {
    let lattice = Lattice::new(32);
    let kernel = ScalarLatticeKernel::of(&declared_ring(&ladder(16)), lattice).unwrap();
    let samples = drive(480, 13);
    let negated: Vec<i128> = samples.iter().map(|a| -a).collect();
    let mut faces = Vec::new();
    let mut moments = Vec::new();
    for drive in [&samples, &negated] {
        let mut receiver = RegionReceiver::of(&kernel, 0).unwrap();
        let mut state = kernel.at_rest();
        let readings: Vec<_> = (0..3).map(|r| receiver.read(&mut state, &drive[160 * r..160 * (r + 1)]).unwrap()).collect();
        moments.push(readings.iter().map(|r| r.moment.clone()).collect::<Vec<_>>());
        faces.push((0..2).map(|r| receiver.relative(&readings[r], &readings[r + 1]).unwrap()).collect::<Vec<_>>());
    }
    for (m, minus) in moments[0].iter().zip(&moments[1]) {
        assert_eq!(m.iter().map(|x| -x).collect::<Vec<_>>(), *minus, "the corrected moment is linear in the drive");
    }
    for (f, g) in faces[0].iter().zip(&faces[1]) {
        assert_eq!((f.kind, f.quadrant, f.nearer_axis, f.boost), (g.kind, g.quadrant, g.nearer_axis, g.boost));
    }
}

/// **The guards**: a degenerate metric is refused (`k = 0`), and `relative` refuses a reading of another ring,
/// a reading of the wrong width cannot be built, and nonconsecutive regions are refused.
#[test]
fn the_relative_face_refuses_degenerate_metrics_and_foreign_or_nonconsecutive_readings() {
    let one = integer(1);
    let zero = integer(0);
    assert!(relative_transport([&one, &zero], [&zero, &zero], &zero, &one).is_err(), "k = 0 is refused, not read as rest");
    let lattice = Lattice::new(32);
    let kernel = ScalarLatticeKernel::of(&declared_ring(&ladder(10)), lattice).unwrap();
    let other = ScalarLatticeKernel::of(&declared_ring(&ladder(11)), lattice).unwrap();
    let mut receiver = RegionReceiver::of(&kernel, 0).unwrap();
    let mut foreign = RegionReceiver::of(&other, 0).unwrap();
    let samples = drive(480, 3);
    let mut state = kernel.at_rest();
    let mut other_state = other.at_rest();
    let first = receiver.read(&mut state, &samples[..160]).unwrap();
    let second = receiver.read(&mut state, &samples[160..320]).unwrap();
    let third = receiver.read(&mut state, &samples[320..]).unwrap();
    let alien = foreign.read(&mut other_state, &samples[..160]).unwrap();
    assert!(receiver.relative(&first, &second).is_ok());
    assert!(receiver.relative(&first, &third).is_err(), "nonconsecutive regions are refused");
    assert!(receiver.relative(&alien, &second).is_err(), "another ring's reading is refused");
}
