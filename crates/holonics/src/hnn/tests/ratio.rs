//! The Holon ratio at the receiver's face and the carried power: the covector's two parts, the
//! target's phase and its winding, a common rechart, exact normalization in `ℚ(θ)`, the face's
//! constancy on its fibre, the code tolerance of the grain, and the uniform first face.

use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};

use super::learning::chain;
use crate::hnn::tests::support::encoded;
use super::support::Draw;
use crate::hnn::field::Current;
use crate::hnn::moment::SourceMoment;
use crate::hnn::port::ExecutionPort;
use crate::hnn::ratio::{
    Face, Faces, HolonRatio, TargetPhases, power_of_two_enclosure, target_phases,
};
use crate::hnn::receiving::ReceivingRead;
use crate::hnn::reference::{Reference};
use crate::ratio::algebraic::{ExactInterval, interval_difference, log2_of_enclosure};
use crate::ratio::exponentiated::{CarriedPower, PhaseField, power_of_two};
use crate::ratio::{Rat, integer, rat};
use crate::receiver::face::GrainCell;

/// A receiving read of realified logits `[Re, Im, …]` at a grain.
fn read(logits: Vec<Rat>, grain: u64) -> ReceivingRead {
    ReceivingRead {
        cells: logits
            .chunks(2)
            .map(|pair| GrainCell::of(&pair[0], grain))
            .collect(),
        phases: logits.chunks(2).map(|pair| &pair[1] / integer(2)).collect(),
        logits,
    }
}

fn logits(values: &[(Rat, Rat)]) -> Vec<Rat> {
    values
        .iter()
        .flat_map(|(re, im)| [re.clone(), im.clone()])
        .collect()
}

/// Target phases read in a cut's frame whose winding is `branch`.
fn window(branch: i64, phases: Vec<Rat>) -> TargetPhases {
    TargetPhases {
        branch: BigInt::from(branch),
        phases,
    }
}

fn below(a: &ExactInterval, bound: &Rat) -> bool {
    &a.upper < bound && &-a.lower.clone() < bound
}

/// Lean `HNN/Ratio.odometer_covector_descends`, `odometer_eq_face_at_integer_cells`: the real
/// covector is `p̃ − q` in the declared odometer chart, `p̃_c ∝ 2^(n_c)(L + k_c)`; it sums to zero, it
/// pairs positively with the smooth score's gradient at the grain representative
/// (`⟨p̂ − q, p̃ − q⟩ > 0`, read here on
/// the real chart's enclosure of `p̂`), and at `L = 1` the odometer chart and the exact face agree.
#[test]
fn the_real_covector_is_the_face_minus_the_target_at_the_cell_representative() {
    let values = [
        (rat(3, 2), rat(1, 3)),
        (rat(-1, 3), integer(0)),
        (rat(5, 16) + rat(1, 64), rat(-2, 5)),
        (integer(0), integer(1)),
    ];
    let faces = Faces::of_reads(&[read(logits(&values), 16)], 16).unwrap();
    let ratio = HolonRatio::compare(faces, &[2], &window(0, vec![rat(1, 3)])).unwrap();
    let covector = ratio.covector().unwrap();
    let weights: Vec<Rat> = values
        .iter()
        .map(|(re, _)| {
            let cell = GrainCell::of(re, 16);
            power_of_two(&cell.carry).unwrap() * Rat::from_integer(BigInt::from(16 + cell.phase))
        })
        .collect();
    let total: Rat = weights.iter().sum();
    for (class, weight) in weights.iter().enumerate() {
        let target = if class == 2 { Rat::one() } else { Rat::zero() };
        assert_eq!(covector.logits()[0][2 * class], weight / &total - target);
    }
    let sum: Rat = covector.logits()[0].iter().step_by(2).sum();
    assert!(sum.is_zero());
    // ⟨p̂ − q, p̃ − q⟩ > 0, with p̂ read from its enclosure: the lower bound of the pairing.
    let face = &ratio.faces().faces[0];
    let mut pairing = Rat::zero();
    for (class, entry) in covector.logits()[0].iter().step_by(2).enumerate() {
        let mass = face.mass(class).unwrap().enclosure().unwrap();
        let target = if class == 2 { Rat::one() } else { Rat::zero() };
        let (low, high) = (&mass.lower - &target, &mass.upper - &target);
        pairing += if entry.is_negative() {
            entry * high
        } else {
            entry * low
        };
    }
    assert!(pairing.is_positive(), "{pairing}");
    // At L = 1 the two charts agree: the exact face is rational and equals the odometer masses.
    let coarse = Face::of_read(&read(logits(&values), 1), 1).unwrap();
    for (class, mass) in coarse.odometer_masses().unwrap().iter().enumerate() {
        assert_eq!(coarse.mass(class).unwrap().as_rational(), Some(mass));
    }
}

/// Lean `HNN/Ratio.alignCost_turns`, `receivingPhase_phase_pullback`: the phase covector is
/// `−½ q_c Δ_c` on `Im f_c` (`−q_c Δ_c` on the phase in turns), zero off the target class, with `Δ`
/// the gap past the cut's winding; that winding is the log's branch and never enters the covector
/// or the excess `½ Δ²`.
#[test]
fn the_phase_covector_is_minus_the_windowed_gap_and_the_winding_its_branch() {
    let values = [(integer(0), integer(3)), (integer(1), rat(1, 2))];
    let faces = Faces::of_reads(&[read(logits(&values), 16)], 16).unwrap();
    let target_phase = rat(1, 3);
    let ratio = HolonRatio::compare(faces, &[1], &window(7, vec![target_phase.clone()])).unwrap();
    let gap = &target_phase - rat(1, 4);
    let phase = &ratio.phases()[0];
    assert_eq!(phase.gap.windings(), &BigInt::zero());
    assert_eq!(phase.gap.phase(), &rat(1, 12));
    assert_eq!(phase.winding(), BigInt::from(7));
    assert_eq!(phase.excess, &gap * &gap / integer(2));
    let covector = ratio.covector().unwrap();
    assert_eq!(covector.logits()[0][3], -&gap / integer(2));
    assert!(covector.logits()[0][1].is_zero());
    let lift = ratio.log_ratio(0).unwrap();
    assert_eq!(lift.winding, 7);
    // The same epoch read at another cut's winding: the covector and the excess do not move.
    let faces = Faces::of_reads(&[read(logits(&values), 16)], 16).unwrap();
    let far = HolonRatio::compare(faces, &[1], &window(521, vec![target_phase])).unwrap();
    assert_eq!(far.covector().unwrap(), covector);
    assert_eq!(far.phases()[0].excess, phase.excess);
    assert_eq!(far.log_ratio(0).unwrap().winding, 521);
}

/// Review C1: over a long stream the receiving ring's clock winds without bound (`τ_R/d_R` passes
/// hundreds of turns), but every epoch's target phase, read in its cut's frame, stays in
/// `[0, 1 + 2A/d_R)`, and its branch is the cut's winding; so the phase covector against a produced
/// phase of zero stays below one, the scale of the magnitude part (on the chain control, whose
/// receiving ring of period 2 steps only by carry).
#[test]
fn the_windowed_gap_stays_bounded_over_a_long_stream() {
    let field = &chain();
    let (ring, aperture, alphabet) = (2usize, 2usize, field.alphabet());
    let period = BigInt::from(field.ring(ring).period());
    let bound = integer(1) + Rat::new(BigInt::from(2 * aperture), period.clone());
    let mut draw = Draw::new(97);
    let stream: Vec<usize> = (0..6_000).map(|_| draw.below(alphabet)).collect();
    let mut current = Current::at_rest(field);
    let mut widest = Rat::zero();
    let zeros = read(vec![Rat::zero(); 2 * alphabet], 16);
    for (start, cells) in stream.chunks(aperture).enumerate() {
        if cells.len() == aperture && start % 29 == 0 {
            let window = target_phases(field, current.lift(), ring, &encoded(field, cells)).unwrap();
            assert_eq!(window.branch, current.winding(field, ring).unwrap());
            for phase in &window.phases {
                assert!(!phase.is_negative() && phase < &bound, "{phase}");
                widest = widest.max(phase.clone());
            }
            let faces = Faces::of_reads(&[zeros.clone(), zeros.clone()], 16).unwrap();
            let ratio = HolonRatio::compare(faces, cells, &window).unwrap();
            let covector = ratio.covector().unwrap();
            for (phase, target) in covector.logits().iter().zip(cells) {
                let entry = &phase[2 * target + 1];
                assert!(entry.abs() < Rat::one(), "{entry}");
            }
        }
        for &code in cells {
            current.step(field, &encoded(field, &[code]), 0).unwrap();
        }
    }
    let turns = Rat::new(current.lift()[ring].clone(), period);
    assert!(turns > integer(100), "the stream winds: {turns}");
    assert!(widest < bound);
}

/// A target's phase is `(τ_R(j) − d_R w)/d_R` from selective stepping over the targets, read in
/// the cut's frame with the cut's winding `w` the branch; ingesting those targets afterwards
/// reaches the same `λ_R`.
#[test]
fn a_targets_phase_is_its_clock_and_ingesting_the_targets_reaches_it() {
    let field = &chain();
    let period = BigInt::from(field.ring(2).period());
    let mut draw = Draw::new(5);
    let mut current = Current::at_rest(field);
    let mut moment = SourceMoment::open(field, &current);
    let history: Vec<usize> = (0..300).map(|_| draw.below(4)).collect();
    let mut fed = 0;
    while fed < history.len() {
        fed += moment
            .ingest(field, &mut current, &encoded(field, &history[fed..]))
            .unwrap()
            .cells;
    }
    let targets = [0usize, 3, 2, 0, 3, 1];
    let window = target_phases(field, current.lift(), 2, &encoded(field, &targets)).unwrap();
    assert_eq!(window.branch, current.winding(field, 2).unwrap());
    let floor = &window.branch * &period;
    let mut fed = 0;
    while fed < targets.len() {
        fed += moment
            .ingest(field, &mut current, &encoded(field, &targets[fed..]))
            .unwrap()
            .cells;
    }
    let last = window.phases.last().unwrap();
    assert_eq!(*last, Rat::new(&current.lift()[2] - &floor, period));
    assert_eq!(
        &window.branch + last.floor().to_integer(),
        current.winding(field, 2).unwrap()
    );
}

/// Lean `HNN/Ratio.receivingPhase_ratio`: a common rechart (an integer shift of every magnitude
/// logit, and one phase shift of the produced and target phases together) leaves the code length
/// and the gap; a one-sided rechart of the produced phase moves the gap
/// (`produced_rechart_moves_the_ratio`).
#[test]
fn a_common_rechart_leaves_the_ratio() {
    let mut draw = Draw::new(8);
    let values: Vec<(Rat, Rat)> = (0..5).map(|_| (draw.rational(), draw.rational())).collect();
    let shift = rat(5, 7);
    let moved: Vec<(Rat, Rat)> = values
        .iter()
        .map(|(re, im)| (re + integer(3), im + integer(2) * &shift))
        .collect();
    let target = rat(9, 4);
    let at = |values: &[(Rat, Rat)], phase: Rat| {
        HolonRatio::compare(
            Faces::of_reads(&[read(logits(values), 16)], 16).unwrap(),
            &[3],
            &window(4, vec![phase]),
        )
        .unwrap()
    };
    let before = at(&values, target.clone());
    let after = at(&moved, &target + &shift);
    assert_eq!(
        before.phases()[0].code_length,
        after.phases()[0].code_length
    );
    assert_eq!(before.phases()[0].gap, after.phases()[0].gap);
    let one_sided = at(&moved, target.clone());
    assert_eq!(
        one_sided.phases()[0].gap.turns(),
        before.phases()[0].gap.turns() - &shift
    );
}

/// Lean `Objects/Ratio/CarriedPower.carriedPower_exact`, `HNN/Ratio.face_constant_on_fibre`:
/// `2^n θ^k` carries by multiplication by 2, `θ^L = 2`, the face normalizes exactly in `ℚ(θ)`,
/// and two logits in one grain cell read one face.
#[test]
fn the_carried_power_normalizes_exactly_and_the_face_is_constant_on_its_fibre() {
    let grain = 16;
    let a = CarriedPower::new(BigInt::from(1), 12, grain).unwrap();
    let b = CarriedPower::new(BigInt::from(0), 7, grain).unwrap();
    assert_eq!(
        a.times(&b).unwrap(),
        CarriedPower::new(BigInt::from(2), 3, grain).unwrap()
    );
    let root = CarriedPower::new(BigInt::zero(), 8, grain).unwrap();
    assert_eq!(
        root.times(&root).unwrap().value().unwrap(),
        PhaseField::rational(integer(2), grain)
    );
    let mut draw = Draw::new(21);
    let values: Vec<(Rat, Rat)> = (0..6).map(|_| (draw.rational(), draw.rational())).collect();
    let face = Face::of_read(&read(logits(&values), grain), grain).unwrap();
    let mut total = PhaseField::zero(grain);
    for class in 0..values.len() {
        total = total.plus(&face.mass(class).unwrap()).unwrap();
    }
    assert_eq!(total, PhaseField::rational(Rat::one(), grain));
    // Move every logit within its cell: the cells, masses and code lengths stay.
    let nudged: Vec<(Rat, Rat)> = values
        .iter()
        .map(|(re, im)| {
            let cell = GrainCell::of(re, grain);
            (cell.representative(grain) + rat(1, 64), im.clone())
        })
        .collect();
    let other = Face::of_read(&read(logits(&nudged), grain), grain).unwrap();
    for class in 0..values.len() {
        assert_eq!(face.mass(class).unwrap(), other.mass(class).unwrap());
        assert_eq!(
            face.code_length(class).unwrap(),
            other.code_length(class).unwrap()
        );
    }
}

/// Lean `HNN/Ratio.face_code_length_within_grain`, `reading_beyond_the_grain_moves_the_code`:
/// reading every exponent down within its cell moves each code length by less than `1/L_R` bits;
/// read at a coarser grain than the tolerance, it moves by more.
#[test]
fn reading_every_exponent_down_moves_each_code_length_by_less_than_the_grain() {
    let exact = |values: &[Rat], class: usize| -> ExactInterval {
        let mut lower = Rat::zero();
        let mut upper = Rat::zero();
        for value in values {
            let power = power_of_two_enclosure(&(value - &values[class])).unwrap();
            lower += power.lower;
            upper += power.upper;
        }
        log2_of_enclosure(&ExactInterval::new(lower, upper).unwrap()).unwrap()
    };
    let mut draw = Draw::new(34);
    for _ in 0..2 {
        let values: Vec<Rat> = (0..3).map(|_| draw.rational() + rat(1, 5)).collect();
        let face = Face::of_read(
            &read(
                values
                    .iter()
                    .flat_map(|v| [v.clone(), Rat::zero()])
                    .collect(),
                16,
            ),
            16,
        )
        .unwrap();
        for class in 0..values.len() {
            let moved =
                interval_difference(&face.code_length(class).unwrap(), &exact(&values, class))
                    .unwrap();
            assert!(below(&moved, &rat(1, 16)), "class {class}: {moved:?}");
        }
    }
    let beyond = [integer(0), rat(15, 16)];
    let coarse = Face::of_read(
        &read(
            logits(&[
                (beyond[0].clone(), Rat::zero()),
                (beyond[1].clone(), Rat::zero()),
            ]),
            1,
        ),
        1,
    )
    .unwrap();
    let moved = interval_difference(&coarse.code_length(1).unwrap(), &exact(&beyond, 1)).unwrap();
    assert!(moved.lower > rat(1, 16));
}

/// `ℚ(θ)` is a field: every nonzero value has an exact inverse.
#[test]
fn the_phase_field_inverts_exactly() {
    let mut draw = Draw::new(55);
    for grain in [2u64, 5, 16] {
        let field_value = PhaseField::rational(Rat::one(), grain)
            .shifted(1)
            .scaled(&draw.rational())
            .plus(&PhaseField::rational(integer(3), grain))
            .unwrap()
            .plus(&PhaseField::rational(draw.rational(), grain).shifted(grain - 1))
            .unwrap();
        let product = field_value.times(&field_value.inverse().unwrap()).unwrap();
        assert_eq!(product, PhaseField::rational(Rat::one(), grain));
    }
}

/// The declared initial constitution reads uniform faces: `E_0 = 0` makes every logit zero, so
/// every class of every refined face costs exactly `log₂|A|` bits, a point (`log₂ 4 = 2` on the
/// chain control; campaign 1's bytes cost 8).
#[test]
fn the_initial_faces_are_uniform_at_the_log_of_the_alphabet() {
    let field = &chain();
    let reference = Reference::campaign_one();
    let mut resident = reference.mount(field, &Current::at_rest(field)).unwrap();
    let (moment, _) = reference
        .ingest(&mut resident, None, &encoded(&field, &[3, 1, 1, 2, 0]))
        .unwrap();
    let phases = resident.admitted()[0].clone();
    let (_, refined) = reference.refine(&mut resident, &moment, &phases).unwrap();
    let faces = refined.forward.present().cloned().unwrap();
    assert_eq!(faces.faces.len(), phases.aperture());
    for face in &faces.faces {
        for class in 0..field.alphabet() {
            assert_eq!(
                face.code_length(class).unwrap(),
                ExactInterval::point(integer(2))
            );
        }
    }
}

/// **The landing comparison** (the departure record §16): a lone class at the observed cell gives
/// `p_c − 1`; classes sharing the cell give `p_c − p_c / r_j`; the covector sums to zero; an observed
/// cell no class lands at is the support obstruction, with no covector.
#[test]
fn the_landing_comparison_is_finite_only_on_its_support() {
    use crate::hnn::ratio::LandingComparison;
    use crate::ratio::rat;
    let masses = [rat(1, 2), rat(1, 3), rat(1, 6)];
    // Classes 0 and 1 land at cell 2; class 2 lands at cell 0.
    let landing = [2usize, 2, 0];
    match LandingComparison::compare(&masses, &landing, 2).unwrap() {
        LandingComparison::Finite { mass, covector } => {
            assert_eq!(mass, rat(5, 6));
            assert_eq!(covector, vec![rat(1, 2) - rat(3, 5), rat(1, 3) - rat(2, 5), rat(1, 6)]);
            assert_eq!(covector.iter().cloned().sum::<crate::ratio::Rat>(), rat(0, 1));
        }
        other => panic!("a supported landing is finite: {other:?}"),
    }
    match LandingComparison::compare(&masses, &landing, 0).unwrap() {
        LandingComparison::Finite { covector, .. } => assert_eq!(covector[2], rat(1, 6) - rat(1, 1)),
        other => panic!("a lone class's landing is finite: {other:?}"),
    }
    assert_eq!(
        LandingComparison::compare(&masses, &landing, 3).unwrap(),
        LandingComparison::SupportObstruction { cell: 3 }
    );
    assert!(LandingComparison::compare(&masses, &landing[..2], 2).is_err());
    // A free mass vector is not one normalized face.
    assert!(LandingComparison::compare(&[rat(1, 1), rat(1, 1)], &[0, 1], 0).is_err());
}

/// **The lifted-turn first moment** (the departure record §16): `m = Σ p_c a_c/4` against `o = Δℓ/4`, with
/// `Φ = (m − o)²/2`, its mass derivative `(m − o) a_c/4`, and its natural-logit covector
/// `(m − o) p_c (a_c/4 − m)` summing to zero; an observed advance outside the classes' advances is finite and
/// reported as the support gap.
#[test]
fn the_lifted_moment_is_finite_at_every_observed_advance() {
    use crate::hnn::ratio::LiftedMomentComparison;
    use crate::ratio::rat;
    let masses = [rat(3, 4), rat(1, 4)];
    let advances = [1i64, -2];
    // m = 3/4 · 1/4 + 1/4 · (−1/2) = 3/16 − 2/16 = 1/16.
    let reading = LiftedMomentComparison::compare(&masses, &advances, 0).unwrap();
    assert_eq!(reading.produced, rat(1, 16));
    assert_eq!(reading.observed, rat(0, 1));
    assert_eq!(reading.phi, rat(1, 512));
    assert_eq!(reading.mass_derivative, vec![rat(1, 64), rat(-1, 32)]);
    assert_eq!(reading.covector, vec![rat(1, 16) * rat(3, 4) * rat(3, 16), rat(1, 16) * rat(1, 4) * rat(-9, 16)]);
    assert_eq!(reading.covector.iter().cloned().sum::<crate::ratio::Rat>(), rat(0, 1));
    assert!(reading.support_gap, "advance 0 is outside the classes' advances");
    let supported = LiftedMomentComparison::compare(&masses, &advances, 1).unwrap();
    assert!(!supported.support_gap);
    assert!(LiftedMomentComparison::compare(&[rat(1, 1), rat(1, 1)], &advances, 0).is_err());
}
