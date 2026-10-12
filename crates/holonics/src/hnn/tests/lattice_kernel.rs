//! The scalar ring's lattice tick in fixed-denominator integers (`hnn::ring::ScalarLatticeKernel`;
//! the LibriSpeech programme record §3, M1): bit identity with the rational lattice port, tick by tick.

use num_bigint::BigInt;

use crate::hnn::constitution::Lattice;
use crate::hnn::ring::{ResonatorMaterial, ResonatorOperands, ScalarLatticeKernel};
use crate::hnn::wave::{MatchedWave, WavePort};
use crate::ratio::linear::ExactRatMatrix;
use crate::ratio::{Rat, integer, rat};

/// The bank record's declared ring `t`: `C = I`, `D = 0`, `K = 4(a² + t²)`, `Y = 1/(4a)`, `h = 1`,
/// `a = t/32`.
fn declared_ring(t: &Rat) -> ResonatorOperands {
    let a = t / integer(32);
    let stiffness = integer(4) * (&a * &a + t * t);
    let identity = ExactRatMatrix::identity(2).unwrap();
    let material = ResonatorMaterial::new(identity.clone(), identity.scaled(&stiffness), ExactRatMatrix::zero(2, 2).unwrap(), None).unwrap();
    ResonatorOperands::at_cut(0, &material, &(integer(1) / (integer(4) * &a)), &integer(1), None).unwrap()
}

/// `t_b = (1/50)(6/5)^b`.
fn ladder(b: u32) -> Rat {
    rat(1, 50) * Rat::new(BigInt::from(6).pow(b), BigInt::from(5).pow(b))
}

/// A deterministic 16-bit drive: an integer recurrence folded into `[−2^15, 2^15)`, sweeping amplitude
/// and sign so that every carry branch is met.
fn drive(ticks: usize) -> Vec<i64> {
    let mut x: i64 = 12345;
    (0..ticks)
        .map(|n| {
            x = (x * 1103515245 + 12345).rem_euclid(1 << 31);
            let envelope = 1 + (n as i64 % 400);
            ((x >> 15) % 32768 - 16384) * envelope / 400
        })
        .collect()
}

/// **The kernel is the rational lattice port, bit for bit.** For three of the bank's rings (the lowest,
/// a middle and the highest), 3000 ticks of a 16-bit drive on `2^(−32)`: at every tick, the kernel's
/// carried state and remainders equal the port's, and its carried rate equals the step's rate.
#[test]
fn the_integer_kernel_is_the_rational_lattice_port_bit_for_bit() {
    let lattice = Lattice::new(32);
    let pcm = Rat::new(BigInt::from(1), BigInt::from(1) << 15usize);
    let samples = drive(3000);
    for b in [0u32, 11, 23] {
        let operands = declared_ring(&ladder(b));
        let kernel = ScalarLatticeKernel::of(&operands, lattice).unwrap();
        let mut state = kernel.at_rest();
        let mut port = WavePort::on_lattice(operands.clone(), 0, lattice).unwrap();
        let wave = MatchedWave::new(
            operands.admittance().clone(),
            operands.hop().clone(),
            samples.iter().map(|&s| Rat::from_integer(BigInt::from(s)) * &pcm).collect(),
        )
        .unwrap();
        for (n, received) in port.receive(&wave).unwrap().enumerate() {
            let tick = received.unwrap();
            let a = kernel.on_lattice(&tick.incident).expect("a 16-bit sample lies on 2^(−32)");
            let rates = kernel.tick(&mut state, &[a, 0]).unwrap();
            let (carried, remainders) = kernel.rational(&state).unwrap();
            assert_eq!(carried, tick.step.state, "ring {b}: the state at tick {n}");
            assert_eq!(&remainders, tick.step.remainders(), "ring {b}: the remainders at tick {n}");
            let unit = lattice.unit();
            let rate: Vec<Rat> = rates.iter().map(|&q| Rat::from_integer(BigInt::from(q)) * &unit).collect();
            assert_eq!(rate, tick.step.rate, "ring {b}: the carried rate at tick {n}");
        }
        assert_eq!(state.tick, samples.len());
    }
}

/// **The kernel admits only its class.** A ring with a non-scalar stiffness is refused, typed.
#[test]
fn the_integer_kernel_refuses_a_non_scalar_ring() {
    let identity = ExactRatMatrix::identity(2).unwrap();
    let stiffness = ExactRatMatrix::from_diagonal(vec![integer(1), integer(2)]).unwrap();
    let material = ResonatorMaterial::new(identity, stiffness, ExactRatMatrix::zero(2, 2).unwrap(), None).unwrap();
    let operands = ResonatorOperands::at_cut(0, &material, &integer(1), &integer(1), None).unwrap();
    assert!(ScalarLatticeKernel::of(&operands, Lattice::new(32)).is_err());
}

/// **The whole step is the reference's**: the kernel's [`ScalarLatticeKernel::step`] equals
/// `ResonatorOperands::step` on the lattice field for field (drive, input, right side, output, every
/// balance term and bound, state, rate and all three remainder families), over the same drive as above, on
/// three of the bank's rings, both coordinates kept.
#[test]
fn the_kernel_step_is_the_reference_step_field_for_field() {
    let lattice = Lattice::new(32);
    let samples = drive(1500);
    for b in [0u32, 11, 23] {
        let operands = declared_ring(&ladder(b));
        let kernel = ScalarLatticeKernel::of(&operands, lattice).unwrap();
        let mut state = kernel.at_rest();
        let (mut carried, mut remainders) = kernel.rational(&state).unwrap();
        for (n, &s) in samples.iter().enumerate() {
            let a = i128::from(s) << 17;
            let unit = lattice.unit();
            let incident = vec![Rat::from_integer(BigInt::from(a)) * &unit, Rat::from(BigInt::from(0))];
            let reference = operands.step(n, &incident, [&carried[0], &carried[1]], &remainders, Some(&lattice)).unwrap();
            let step = kernel.step(&mut state, &[a, 0]).unwrap();
            assert_eq!(step, reference, "ring {b}: the whole step at tick {n}");
            assert!(step.closes(), "ring {b}: the balance closes at tick {n}");
            carried = reference.state.clone();
            remainders = reference.remainders().clone();
        }
    }
}

/// **Ties round upward on both signs, and an admitted remainder continues.** A tie needs the image exactly
/// on a half-lattice point, `2X + P ≡ 0 (mod 2P)`, which is reachable only when `P` is even. On a scalar ring
/// with `C = I`, `K = 2I`, `D = 0`, `Y = 1`, `h = 1` (`m = 4`, `P` even), the state is mounted from a
/// rational state whose remainder puts the image on a half-lattice point. For drives of both signs, the
/// kernel's step equals the reference's at the tie. On the bank's rings of odd `P` no tie is reachable,
/// which is counted.
#[test]
fn the_kernel_rounds_both_tie_signs_upward_like_the_reference() {
    let lattice = Lattice::new(32);
    let identity = ExactRatMatrix::identity(2).unwrap();
    let material = ResonatorMaterial::new(identity.clone(), identity.scaled(&integer(2)), ExactRatMatrix::zero(2, 2).unwrap(), None).unwrap();
    let operands = ResonatorOperands::at_cut(0, &material, &integer(1), &integer(1), None).unwrap();
    let kernel = ScalarLatticeKernel::of(&operands, lattice).unwrap();
    let p = kernel.denominator().clone();
    assert_eq!(&p % 2u32, BigInt::from(0), "P is even on this ring, so a half-lattice image is reachable");
    let half = &p / 2u32;
    let scale = Rat::from_integer(&p << 32usize);
    for a in [3i128 << 17, -(3i128 << 17)] {
        // X = βA + ρ ≡ P/2 (mod P), with ρ in [−P/2, P/2).
        let beta = kernel.drive_coefficient().clone();
        let mut rho = ((&half - &beta * a) % &p + &p) % &p;
        if (&rho << 1usize) >= p {
            rho -= &p;
        }
        let zero = vec![Rat::from(BigInt::from(0)); 2];
        let remainders = crate::hnn::ring::ResonatorRemainders {
            rate: vec![Rat::from_integer(rho.clone()) / &scale, Rat::from(BigInt::from(0))],
            state: [zero.clone(), zero.clone()],
        };
        let mut state = kernel.integers([&zero, &zero], &remainders, 0).expect("an admitted remainder mounts");
        let unit = lattice.unit();
        let incident = vec![Rat::from_integer(BigInt::from(a)) * &unit, Rat::from(BigInt::from(0))];
        let reference = operands.step(0, &incident, [&zero, &zero], &remainders, Some(&lattice)).unwrap();
        let step = kernel.step(&mut state, &[a, 0]).unwrap();
        assert_eq!(step, reference, "the tie at drive {a}");
    }
    let odd = (0u32..24)
        .filter(|&b| ScalarLatticeKernel::of(&declared_ring(&ladder(b)), lattice).unwrap().denominator() % 2u32 != BigInt::from(0))
        .count();
    println!("§kernel the bank's rings of odd P (no tie reachable): {odd} of 24");
}

/// **A mounted state continues the uninterrupted one**: 700 ticks, the state read out as rational and
/// mounted again, then 700 more ticks, equal to 1400 uninterrupted ticks (a chunk boundary).
#[test]
fn a_mounted_kernel_state_continues_across_a_chunk() {
    let lattice = Lattice::new(32);
    let kernel = ScalarLatticeKernel::of(&declared_ring(&ladder(17)), lattice).unwrap();
    let samples = drive(1400);
    let mut whole = kernel.at_rest();
    let mut chunked = kernel.at_rest();
    for &s in &samples[..700] {
        kernel.tick(&mut whole, &[i128::from(s) << 17, 0]).unwrap();
        kernel.tick(&mut chunked, &[i128::from(s) << 17, 0]).unwrap();
    }
    let (carried, remainders) = kernel.rational(&chunked).unwrap();
    let mut mounted = kernel.integers([&carried[0], &carried[1]], &remainders, chunked.tick()).unwrap();
    assert_eq!(mounted, chunked);
    for &s in &samples[700..] {
        kernel.tick(&mut whole, &[i128::from(s) << 17, 0]).unwrap();
        kernel.tick(&mut mounted, &[i128::from(s) << 17, 0]).unwrap();
    }
    assert_eq!(mounted, whole);
}

/// **Refusals leave the state unchanged**: a forged remainder outside `[−P/2, P/2)`, a state of another
/// kernel, a clock at its carrier's end, and a drive of the wrong width are each refused, typed, with the
/// whole state as it was. `integers` refuses an out-of-range remainder.
#[test]
fn kernel_refusals_leave_the_state_unchanged() {
    let lattice = Lattice::new(32);
    let kernel = ScalarLatticeKernel::of(&declared_ring(&ladder(9)), lattice).unwrap();
    let other = ScalarLatticeKernel::of(&declared_ring(&ladder(10)), lattice).unwrap();
    let mut state = kernel.at_rest();
    for &s in &drive(50) {
        kernel.tick(&mut state, &[i128::from(s) << 17, 0]).unwrap();
    }
    let p = kernel.denominator().clone();
    let mut forged = state.clone();
    forged.remainder[0] = &p / 2u32 + 1u32;
    let before = forged.clone();
    assert!(kernel.tick(&mut forged, &[0, 0]).is_err());
    assert_eq!(forged, before);
    let before = state.clone();
    assert!(other.tick(&mut state, &[0, 0]).is_err());
    assert_eq!(state, before);
    // Two laws with one remainder denominator: K = 0, Y = 1/2 and K = 2I, Y = 1 both give m = 4 and P = 4.
    let identity = ExactRatMatrix::identity(2).unwrap();
    let soft = ResonatorMaterial::new(identity.clone(), ExactRatMatrix::zero(2, 2).unwrap(), ExactRatMatrix::zero(2, 2).unwrap(), None).unwrap();
    let stiff = ResonatorMaterial::new(identity.clone(), identity.scaled(&integer(2)), ExactRatMatrix::zero(2, 2).unwrap(), None).unwrap();
    let soft = ScalarLatticeKernel::of(&ResonatorOperands::at_cut(0, &soft, &rat(1, 2), &integer(1), None).unwrap(), lattice).unwrap();
    let stiff = ScalarLatticeKernel::of(&ResonatorOperands::at_cut(0, &stiff, &integer(1), &integer(1), None).unwrap(), lattice).unwrap();
    assert_eq!(soft.denominator(), stiff.denominator());
    let mut opened = soft.at_rest();
    let before = opened.clone();
    assert!(stiff.tick(&mut opened, &[1 << 17, 0]).is_err());
    assert_eq!(opened, before);
    assert!(soft.clone().tick(&mut opened, &[1 << 17, 0]).is_ok(), "a clone of the same kernel keeps its law");
    let mut ended = state.clone();
    ended.tick = usize::MAX;
    let before = ended.clone();
    assert!(kernel.tick(&mut ended, &[0, 0]).is_err());
    assert_eq!(ended, before);
    let before = state.clone();
    assert!(kernel.tick(&mut state, &[0]).is_err());
    assert_eq!(state, before);
    let (carried, mut remainders) = kernel.rational(&state).unwrap();
    remainders.rate[0] = Rat::new(BigInt::from(1), BigInt::from(1) << 33usize) + Rat::new(BigInt::from(1), BigInt::from(1) << 32usize);
    assert!(kernel.integers([&carried[0], &carried[1]], &remainders, state.tick()).is_none());
}

/// **A state is read only by a kernel of its own law.** A state carried on `2^(−32)` read by an otherwise equal
/// kernel on `2^(−16)`, or by a kernel of another material, is refused by `rational`, not rescaled.
#[test]
fn a_kernel_state_is_read_only_under_its_own_law() {
    let operands = declared_ring(&ladder(7));
    let fine = ScalarLatticeKernel::of(&operands, Lattice::new(32)).unwrap();
    let coarse = ScalarLatticeKernel::of(&operands, Lattice::new(16)).unwrap();
    let other = ScalarLatticeKernel::of(&declared_ring(&ladder(8)), Lattice::new(32)).unwrap();
    let mut state = fine.at_rest();
    for &s in &drive(40) {
        fine.tick(&mut state, &[i128::from(s) << 17, 0]).unwrap();
    }
    assert!(fine.rational(&state).is_ok());
    assert!(coarse.rational(&state).is_err(), "another lattice refuses the state");
    assert!(other.rational(&state).is_err(), "another material refuses the state");
}
