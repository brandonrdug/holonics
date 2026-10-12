//! The learned physical relation on a bounded carrier (`hnn::wave::PhysicalReceiving::carried`; the
//! LibriSpeech record §9; Codex's law review f6b39430, items 1 to 5 and 7): the zero update, the `q = 0`
//! carry, the reviewer's raising candidate refused atomically, per-entry accounting with the boundary's
//! retention, and the declaration's exact check.

use num_traits::{One, Signed, Zero};

use crate::hnn::HnnError;
use crate::hnn::constitution::Lattice;
use crate::hnn::ring::{ResonatorMaterial, ResonatorOperands};
use crate::hnn::wave::{ModalReader, PhysicalReceiving, WavePort};
use crate::ratio::linear::ExactRatMatrix;
use crate::ratio::{Rat, integer, rat};

/// A reader whose metric is the identity: `C = K = I` on one complex node, `T₀ = U₀ = E₀ = 1`.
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

/// **Nothing descends, nothing moves** (item 2): a zero residual leaves the map, the remainders and the
/// clock unchanged.
#[test]
fn a_zero_update_moves_nothing_and_keeps_the_clock() {
    let reader = identity_reader();
    let mut relation = PhysicalReceiving::carried(4, 1, 1 << 15, 1).unwrap();
    let step = relation.step(&reader, &[Rat::one()], &reading(Rat::zero())).unwrap();
    assert!(step.step.is_none() && step.carried.is_none());
    assert_eq!(relation.carrier().unwrap().clock(), 0);
    assert!(relation.map().iter().flatten().all(Zero::is_zero));
}

/// **The `q = 0` carry** (item 2): an update below half a unit at a fine precision leaves the map on its
/// point, carries the update as the remainder, and advances the clock; `Φ` is unchanged, which the weak
/// acceptance admits.
#[test]
fn a_q_zero_carry_keeps_the_map_and_advances_the_clock() {
    let reader = identity_reader();
    let lattice = Lattice::new(4);
    let u = lattice.unit();
    let mut relation = PhysicalReceiving::seeded(vec![vec![Rat::zero()]; 4], lattice, &[], 4);
    let step = relation.step(&reader, &[Rat::one()], &reading(&u * rat(3, 8))).unwrap();
    let carried = step.carried.unwrap();
    assert_eq!(step.phi_after, step.before.phi);
    assert_eq!(carried.clock, 5);
    assert_eq!(carried.stepped, 0);
    assert!(relation.map().iter().flatten().all(Zero::is_zero));
    assert_eq!(relation.carrier().unwrap().remainder(0), &u * rat(3, 8));
}

/// **The reviewer's raising candidate is refused atomically** (Codex, 69f20e5d; item 3): `G = f = 1`,
/// `W = 0`, `r = 15u/32` at `m = 4` and `y = u/16`. The exact step is `η = 1`, `Δ = u/16`,
/// `Φ_before = u²/512`, `Φ_ideal = 0`; at `m = 5` the carry applies `q = 1`, so the carried map is `u`
/// and `Φ_carried = 225u²/512`. The step is refused with those readings, and nothing is published.
#[test]
fn a_carried_candidate_that_raises_its_sample_is_refused_and_publishes_nothing() {
    let reader = identity_reader();
    let lattice = Lattice::new(4);
    let u = lattice.unit();
    let mut relation =
        PhysicalReceiving::seeded(vec![vec![Rat::zero()]; 4], lattice, &[(0, &u * rat(15, 32))], 4);
    let before = relation.clone();
    let refused = relation.step(&reader, &[Rat::one()], &reading(&u * rat(1, 16)));
    assert_eq!(
        refused,
        Err(HnnError::CarriedStepRaises {
            before: &u * &u * rat(1, 512),
            ideal: Rat::zero(),
            carried: &u * &u * rat(225, 512),
        })
    );
    assert_eq!(relation, before);
}

/// **Per-entry accounting and the boundary's retention** (items 1, 2, 4 and 5): the declared lattice is
/// the rule's and `2 L_R X ≤ 2^L` holds exactly; over several published steps every entry stays on the
/// lattice, every remainder in `[−u/2, u/2)`, and the clock counts the published nonzero updates; a
/// later comparison changes neither map, remainders nor clock; the enclosure's radius is
/// `(u/2) Σ 2^(−k_k) ‖f‖₁` and its centre `r f`.
#[test]
fn a_carried_map_accounts_every_entry_and_keeps_its_state_across_the_boundary() {
    assert!(PhysicalReceiving::carried(4, 2, 0, 2).is_err());
    let reader = identity_reader();
    let mut relation = PhysicalReceiving::carried(4, 2, 1 << 15, 2).unwrap();
    let lattice = relation.carrier().unwrap().lattice();
    assert!(integer(2) * integer(1 << 15) * integer(2) <= Rat::from_integer(num_bigint::BigInt::from(1) << lattice.exponent() as usize));
    let half = lattice.unit() / integer(2);
    let f = [rat(3, 4), rat(-1, 2)];
    let mut published = 0;
    for t in 1..=12i64 {
        let y = vec![rat(t, 7), rat(-t, 11), rat(1, 3 + t), rat(t % 3, 5)];
        match relation.step(&reader, &f, &y) {
            Ok(step) => {
                if let Some(carried) = step.carried {
                    published += 1;
                    assert_eq!(carried.clock, relation.carrier().unwrap().clock());
                    assert!(step.phi_after <= step.before.phi);
                    assert_eq!(&step.phi_after - &carried.phi_ideal, carried.defect);
                }
            }
            Err(HnnError::CarriedStepRaises { before, carried, .. }) => assert!(carried > before),
            Err(other) => panic!("{other:?}"),
        }
        let carrier = relation.carrier().unwrap();
        assert!(relation.map().iter().flatten().all(|x| lattice.contains(x)));
        assert!((0..8).all(|k| {
            let r = carrier.remainder(k);
            -&half <= r && r < half
        }));
    }
    assert!(published > 0);
    assert_eq!(relation.carrier().unwrap().clock(), published);
    // The later comparison reads; it changes nothing.
    let kept = relation.clone();
    relation.compare(&reader, &f, &reading(Rat::one())).unwrap();
    assert_eq!(relation, kept);
    assert!(matches!(relation.enclosure(&[Rat::one()]), Err(HnnError::Shape { .. })));
    let (centre, radius) = relation.enclosure(&f).unwrap().unwrap();
    let carrier = relation.carrier().unwrap();
    let norm: Rat = f.iter().map(Signed::abs).sum();
    assert_eq!(radius, lattice.unit() / integer(2) * carrier.release_budget() * norm);
    assert!(carrier.release_budget() < Rat::one());
    for (i, c) in centre.iter().enumerate() {
        assert_eq!(*c, carrier.remainder(2 * i) * &f[0] + carrier.remainder(2 * i + 1) * &f[1]);
    }
}

/// **The enclosure holds the accumulated updates** (Codex's source review, 1761b995; item 4): over several
/// published steps, a finite witness sums the exact updates that reached the map, `A_m = Σ Δ`, and at a
/// later carrier, including a zero entry, `(A_m − W_L) f` lies within `centre ± radius` on every output
/// row; a later comparison changes neither the map nor the enclosure.
#[test]
fn the_enclosure_holds_the_reached_updates_across_the_later_boundary() {
    let reader = identity_reader();
    let mut relation = PhysicalReceiving::carried(4, 3, 1 << 4, 3).unwrap();
    let f = [rat(1, 3), Rat::zero(), rat(-2, 7)];
    let mut reached = vec![vec![Rat::zero(); 3]; 4];
    for t in 1..=9i64 {
        let y = vec![rat(t, 5), rat(-1, t + 1), rat(t % 4, 9), Rat::zero()];
        match relation.step(&reader, &f, &y) {
            Ok(step) => {
                if let (Some(certified), Some(_)) = (step.step.as_ref(), step.carried.as_ref()) {
                    for (i, row) in reached.iter_mut().enumerate() {
                        for (j, entry) in row.iter_mut().enumerate() {
                            *entry -= &certified.step * &step.before.gradient[i] * &f[j];
                        }
                    }
                }
            }
            Err(HnnError::CarriedStepRaises { .. }) => {}
            Err(other) => panic!("{other:?}"),
        }
    }
    let later = [rat(-1, 2), rat(3, 4), Rat::zero()];
    let kept = relation.clone();
    relation.compare(&reader, &later, &reading(Rat::one())).unwrap();
    assert_eq!(relation, kept);
    let (centre, radius) = relation.enclosure(&later).unwrap().unwrap();
    for (i, row) in reached.iter().enumerate() {
        let deviation: Rat = row
            .iter()
            .zip(&relation.map()[i])
            .zip(&later)
            .map(|((a, w), x)| (a - w) * x)
            .sum();
        assert!(&centre[i] - &radius <= deviation && deviation <= &centre[i] + &radius, "row {i}");
    }
}
