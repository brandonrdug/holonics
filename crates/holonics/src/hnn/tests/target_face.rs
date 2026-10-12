//! The physical target face (`hnn::wave::TargetReceiving`; the LibriSpeech record §12; Codex's law review
//! e7e2a61d, 78fe3f01, 4c04a704): the reviewer's counterexample, where every own-sample score reaches zero while
//! the population's exceeds zero's, against the cumulative law; the statistics-only absorption; the raising
//! candidate refused whole; and the lattice admission.

use num_traits::{One, Zero};

use crate::hnn::HnnError;
use crate::hnn::constitution::Lattice;
use crate::hnn::ring::{ResonatorMaterial, ResonatorOperands};
use crate::hnn::wave::{ModalReader, PhysicalReceiving, TargetReceiving, WavePort};
use crate::ratio::linear::ExactRatMatrix;
use crate::ratio::{Rat, integer, rat};

/// The identity-metric reader: `C = K = I` on one complex node, `T₀ = U₀ = E₀ = 1`.
fn identity_reader() -> ModalReader {
    let identity = ExactRatMatrix::identity(2).unwrap();
    let material =
        ResonatorMaterial::new(identity.clone(), identity, ExactRatMatrix::zero(2, 2).unwrap(), None)
            .unwrap();
    let operands = ResonatorOperands::at_cut(0, &material, &integer(2), &integer(1), None).unwrap();
    ModalReader::identity(&WavePort::at_rest(operands, 0).unwrap(), integer(1), integer(1), integer(1))
        .unwrap()
}

fn reading(first: Rat) -> Vec<Rat> {
    vec![first, Rat::zero(), Rat::zero(), Rat::zero()]
}

/// `Σ ½ |W f − y|²` over the samples under the identity metric, for a one-column map.
fn population(map: &[Vec<Rat>], samples: &[(Rat, Rat)]) -> Rat {
    samples
        .iter()
        .map(|(f, y)| {
            let r = &map[0][0] * f - y;
            &r * &r / integer(2)
        })
        .sum()
}

/// **The reviewer's counterexample** (Codex, e7e2a61d): one feature `f = 1`, `G = 1`, targets `1, 1, −1`, `W₀ = 0`.
/// The own-sample law ([`PhysicalReceiving`], full certified steps) brings every own-sample score to zero and ends
/// at `W = −1`, whose population `Φ = 4` exceeds zero's `3/2`. The cumulative law at the declared prior `H₀ = I`
/// publishes only steps that do not raise `J`, and its final map's population `Φ` is below zero's.
#[test]
fn the_cumulative_law_does_not_chase_the_last_sample() {
    let reader = identity_reader();
    let samples = [(Rat::one(), Rat::one()), (Rat::one(), Rat::one()), (Rat::one(), -Rat::one())];
    let mut own = PhysicalReceiving::at_rest(4, 1);
    for (f, y) in &samples {
        let step = own.step(&reader, &[f.clone()], &reading(y.clone())).unwrap();
        assert!(step.phi_after.is_zero());
    }
    assert_eq!(own.map()[0][0], -Rat::one());
    let zero = population(&[vec![Rat::zero()]], &samples);
    assert_eq!(zero, rat(3, 2));
    assert_eq!(population(own.map(), &samples), integer(4));

    let mut face = TargetReceiving::founded(&reader, (0, 1), 1, 0, 1 << 10, 1, Lattice::new(0), Lattice::new(0)).unwrap();
    for (f, y) in &samples {
        let step = face.receive(&reader, &[f.clone()], &reading(y.clone())).unwrap();
        assert!(step.moved);
        assert!(step.after <= step.before);
        assert_eq!(&step.after - &step.ideal, step.defect);
    }
    assert!(population(face.map(), &samples) < zero);
    let (total, data) = face.objectives(&reader).unwrap();
    assert!(total <= Rat::zero());
    assert!(data <= total);
    assert_eq!(face.prior_and_absorbed(), (0, 3));
}

/// **Nothing to descend, the statistics still absorb** (item (a)): at the prior, an arrival whose reading is the
/// map's own prediction (`y = W f = 0`) with a nonzero carrier moves no map and no clock, and the Gram takes `f fᵀ`.
#[test]
fn an_arrival_with_nothing_to_descend_is_absorbed_with_the_map_held() {
    let reader = identity_reader();
    let mut face = TargetReceiving::founded(&reader, (0, 1), 2, 0, 1 << 10, 2, Lattice::new(4), Lattice::new(4)).unwrap();
    let f = [rat(1, 2), rat(-1, 4)];
    let step = face.receive(&reader, &f, &reading(Rat::zero())).unwrap();
    assert!(!step.moved && step.step.is_none());
    assert_eq!(step.clock, 0);
    assert_eq!(step.absorbed, 1);
    assert!(face.map().iter().flatten().all(Zero::is_zero));
    let (gram, cross) = face.statistics();
    assert_eq!(gram[0][0], Rat::one() + rat(1, 4));
    assert_eq!(gram[0][1], rat(-1, 8));
    assert!(cross.iter().flatten().all(Zero::is_zero));
}

/// **A raising candidate is refused whole** (item 3 of the law): on the coarse lattice `2^(−1)` with `f = 1` and
/// `y = 1/4`, the exact step reaches `W_i = 1/8`, the carry applies `q = 1` and `W′ = 1/2`, whose `J = 1/8` exceeds
/// `J(0) = 0`. The arrival is refused: neither the map nor the statistics change.
#[test]
fn a_candidate_raising_the_cumulative_comparison_is_refused_whole() {
    let reader = identity_reader();
    let mut face = TargetReceiving::founded(&reader, (0, 1), 1, 0, 1, 1, Lattice::new(0), Lattice::new(2)).unwrap();
    assert_eq!(face.carrier().lattice(), Lattice::new(1));
    let before = face.clone();
    let refused = face.receive(&reader, &[Rat::one()], &reading(rat(1, 4)));
    assert!(matches!(refused, Err(HnnError::CarriedStepRaises { .. })), "{refused:?}");
    assert_eq!(face, before);
}

/// **Arrivals off the declared lattices are refused** (item (a)): a carrier off the Word's lattice or a reading off
/// the port's.
#[test]
fn an_arrival_off_its_declared_lattices_is_refused() {
    let reader = identity_reader();
    let mut face = TargetReceiving::founded(&reader, (0, 1), 1, 0, 1 << 10, 1, Lattice::new(2), Lattice::new(2)).unwrap();
    assert!(matches!(face.receive(&reader, &[rat(1, 8)], &reading(Rat::zero())), Err(HnnError::Unadmitted { .. })));
    assert!(matches!(face.receive(&reader, &[rat(1, 4)], &reading(rat(1, 3))), Err(HnnError::Unadmitted { .. })));
    assert_eq!(face.prior_and_absorbed(), (0, 0));
}

/// **The declaration is bound** (Codex's source review, 5640496b): another reader (another metric) is refused at
/// a receipt, a prediction and the objectives, and a carrier of another width at the prediction.
#[test]
fn a_target_face_refuses_another_reader_and_a_wrong_width() {
    let reader = identity_reader();
    let face = TargetReceiving::founded(&reader, (0, 1), 1, 0, 1 << 10, 1, Lattice::new(0), Lattice::new(0)).unwrap();
    let doubled = {
        let identity = ExactRatMatrix::identity(2).unwrap();
        let material = ResonatorMaterial::new(identity.clone(), identity.scaled(&integer(2)), ExactRatMatrix::zero(2, 2).unwrap(), None).unwrap();
        let operands = ResonatorOperands::at_cut(0, &material, &integer(2), &integer(1), None).unwrap();
        ModalReader::identity(&WavePort::at_rest(operands, 0).unwrap(), integer(1), integer(1), integer(1)).unwrap()
    };
    let mut moved = face.clone();
    assert!(matches!(moved.receive(&doubled, &[Rat::one()], &reading(Rat::one())), Err(HnnError::Unadmitted { .. })));
    assert_eq!(moved, face);
    assert!(face.predict(&doubled, &[Rat::one()]).is_err());
    assert!(face.objectives(&doubled).is_err());
    assert!(matches!(face.predict(&reader, &[Rat::one(), Rat::one()]), Err(HnnError::Shape { .. })));
    assert_eq!(face.predict(&reader, &[Rat::one()]).unwrap().len(), 4);
}

/// **The declared operand bound is enforced** (Codex's source review, 971fafca): a carrier with `‖f‖₁ > X` is
/// refused whole, the statistics untouched.
#[test]
fn a_carrier_beyond_the_declared_operand_bound_is_refused_whole() {
    let reader = identity_reader();
    let mut face = TargetReceiving::founded(&reader, (0, 1), 2, 0, 1 << 10, 1, Lattice::new(2), Lattice::new(2)).unwrap();
    let before = face.clone();
    assert!(matches!(face.receive(&reader, &[rat(3, 4), rat(1, 2)], &reading(Rat::one())), Err(HnnError::Unadmitted { .. })));
    assert_eq!(face, before);
    let step = face.receive(&reader, &[rat(1, 2), rat(1, 4)], &reading(Rat::one())).unwrap();
    assert!(step.moved && step.precision.is_some());
}
