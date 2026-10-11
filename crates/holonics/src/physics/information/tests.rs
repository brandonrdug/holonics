//! One test per law and one per counterexample of the information instance.

use num_traits::{One, Zero};

use super::*;
use crate::aeon::{AeonError, AxisRate, ClockAxis, PositiveLaw, join_axes};
use crate::geometry::{RatMat3, RatVec3};
use crate::physics::fluid::cells::GridCell;
use crate::physics::fluid::control_volume::{AffineFlow, ControlVolume, NewtonianMaterial};
use crate::physics::spacetime::{ConstitutedState, source_map};
use crate::physics::thermal::{EntropyEnclosure, Reservoir, SecondLaw, ThermalCell};
use crate::ratio::linear::ExactRatMatrix;
use crate::ratio::surprisal::SymbolicSurprisal;
use crate::ratio::{ExactOrdering, GaussianRat, LogRatio, Presentation, Rat, integer, rat};

fn log2(ratio: &Rat) -> SymbolicSurprisal {
    SymbolicSurprisal::log2_of_ratio(ratio).unwrap()
}

fn law(masses: &[Rat]) -> PositiveLaw {
    PositiveLaw::new(masses.to_vec()).unwrap()
}

fn g(re: i64, im: i64) -> GaussianRat {
    GaussianRat::from_i64(re, im)
}

/// The finite cell of the October 11 audit: capacity `2` and energy `6`, temperature `3`.
fn finite_bath() -> ThermalCell {
    ThermalCell::new(integer(2), integer(6)).unwrap()
}

/// The port's bath: the ideal reservoir at the cell's temperature `3` (the cell with its capacity
/// declared infinite).
fn bath() -> Reservoir {
    Reservoir::of_cell(&finite_bath())
}

/// The four-state fixture of the audit (G13): reference `q` uniform on four states, population
/// `p = (1/2, 1/4, 1/8, 1/8)`, the matched covector `log(q/p)`. `H₂(q) − H₂(p) = 2 − 7/4 = 1/4`.
fn four_state_port() -> (ThermalPort, PositiveLaw, Vec<LevelCovector>) {
    let reference = law(&[rat(1, 4), rat(1, 4), rat(1, 4), rat(1, 4)]);
    let population = law(&[rat(1, 2), rat(1, 4), rat(1, 8), rat(1, 8)]);
    matched_port(reference, population)
}

/// The same four states read the other way: reference `q = (1/2, 1/4, 1/8, 1/8)` and uniform
/// population, so the ensemble loses `7/4 − 2 = −1/4` bit and delivers heat to the bath.
fn four_state_port_reversed() -> (ThermalPort, PositiveLaw, Vec<LevelCovector>) {
    let reference = law(&[rat(1, 2), rat(1, 4), rat(1, 8), rat(1, 8)]);
    let population = law(&[rat(1, 4), rat(1, 4), rat(1, 4), rat(1, 4)]);
    matched_port(reference, population)
}

fn matched_port(
    reference: PositiveLaw,
    population: PositiveLaw,
) -> (ThermalPort, PositiveLaw, Vec<LevelCovector>) {
    let port = ThermalPort::new(bath(), levels_of(&reference), reference.clone()).unwrap();
    let covector = reference
        .masses()
        .iter()
        .zip(population.masses())
        .map(|(q, p)| LevelCovector::of_intensities(q, p).unwrap())
        .collect();
    (port, population, covector)
}

fn bits(coefficient: Rat) -> SymbolicSurprisal {
    SymbolicSurprisal::term(2, coefficient).unwrap()
}

/// The levels `Eᵢ = S(qᵢ)` of a reference, canonical in the gauge `log Z = 0`.
fn levels_of(reference: &PositiveLaw) -> Vec<SymbolicSurprisal> {
    reference
        .masses()
        .iter()
        .map(|mass| SymbolicSurprisal::of_probability(mass).unwrap())
        .collect()
}

/// The port of reference `q = (1/2, 1/2)` and the population `p = (1/10, 9/10)`; the covector is the
/// owner's lift of `log(ψ_T/ψ_H)` at each level: `R = 2 + i` (`|R|² = 5 = q₀/p₀`) with one winding,
/// and `R = (2 + i)/3` (`|R|² = 5/9 = q₁/p₁`), the matched covector.
fn port_and_covector() -> (ThermalPort, PositiveLaw, Vec<LevelCovector>) {
    let reference = law(&[rat(1, 2), rat(1, 2)]);
    let port = ThermalPort::new(bath(), levels_of(&reference), reference).unwrap();
    let covector = vec![
        LevelCovector::of_lift(LogRatio::new(g(2, 1), g(1, 0), 1).unwrap()).unwrap(),
        LevelCovector::of_lift(LogRatio::new(g(2, 1), g(3, 0), 0).unwrap()).unwrap(),
    ];
    (port, law(&[rat(1, 10), rat(9, 10)]), covector)
}

/// `D₂(p‖q)` for the fixture: `(1/10) log₂(1/5) + (9/10) log₂(9/5)`.
fn fixture_relative_entropy() -> SymbolicSurprisal {
    log2(&rat(1, 5))
        .scaled(&rat(1, 10))
        .plus(&log2(&rat(9, 5)).scaled(&rat(9, 10)))
}

/// Lean `PortWork.canonicalState_canonical`, `canonicalState_eq`: the port's constitution is its
/// levels; the canonical state computed from them is the reference, and a reference that is not
/// canonical for the levels is refused.
#[test]
fn the_port_is_constituted_by_its_levels() {
    let levels = vec![
        SymbolicSurprisal::term(2, integer(1)).unwrap(),
        SymbolicSurprisal::term(2, integer(2)).unwrap(),
        SymbolicSurprisal::term(2, integer(2)).unwrap(),
    ];
    let port = ThermalPort::of_levels(bath(), levels.clone()).unwrap();
    assert_eq!(
        port.reference().masses(),
        &[rat(1, 2), rat(1, 4), rat(1, 4)]
    );
    assert_eq!(
        ThermalPort::new(bath(), levels, law(&[rat(1, 3), rat(1, 3), rat(1, 3)])),
        Err(InformationError::NotCanonical { level: 1 })
    );
}

/// Lean `PortWork.quenchWork_eq`, `matched_relaxed`, `reversible_production_zero`,
/// `matched_restoreWork`, `restore_production_zero`, `extracted_work`, `free_relaxation_production`,
/// `work_or_production`: the matched covector reaches the port; the population relaxes to itself,
/// the protocol produces nothing, the quench work is `−D`, the free-energy drop is `D`, free
/// relaxation would produce `D`, the restoration returns the reference, and the phase face is
/// retained.
#[test]
fn the_matched_covector_at_the_port_is_reversible() {
    let (port, population, covector) = port_and_covector();
    let returned = apply(&port, &population, &covector).unwrap();
    let relative = fixture_relative_entropy();
    assert_eq!(returned.relaxed, population);
    assert!(returned.production.is_zero());
    assert!(returned.relaxation_divergence.is_zero());
    assert!(returned.restore_work.is_zero());
    assert_eq!(returned.relative_entropy, relative);
    assert_eq!(returned.quench_work, relative.scaled(&-Rat::one()));
    assert_eq!(returned.free_energy_drop, relative);
    assert_eq!(returned.free_production, relative);
    assert_eq!(&returned.after, port.reference());
    assert!(returned.first_law_residual().is_zero());
    assert!(returned.balances());
    assert_eq!(returned.retained_phase[0].as_ref().unwrap().winding, 1);
    assert!(
        !returned.heat().is_zero(),
        "the populations differ in entropy"
    );
}

/// Lean `quenched_canonical`: after the matched quench the population is canonical for the shifted
/// levels, `E′ᵢ = −log₂ pᵢ`.
#[test]
fn the_matched_quench_makes_the_population_canonical() {
    let (port, population, covector) = port_and_covector();
    let returned = apply(&port, &population, &covector).unwrap();
    for (level, mass) in returned.shifted_levels.iter().zip(population.masses()) {
        assert_eq!(level, &SymbolicSurprisal::of_probability(mass).unwrap());
    }
}

/// [counterexample] Lean `protocol_production`, `extracted_work_general`, `extracted_work_le`: a
/// covector comparing another reference with this population is admitted as a level shift, but it
/// relaxes the population to `q′ = (1/3, 2/3)` and produces `D₂(p‖q′) > 0`, so the work extracted
/// falls short of the free-energy drop by exactly that production.
#[test]
fn an_unmatched_covector_produces_entropy_and_extracts_less() {
    let (port, population, _) = port_and_covector();
    let foreign = vec![
        LevelCovector::of_intensities(&rat(1, 2), &rat(1, 3)).unwrap(),
        LevelCovector::of_intensities(&rat(1, 2), &rat(2, 3)).unwrap(),
    ];
    let returned = apply(&port, &population, &foreign).unwrap();
    assert_eq!(returned.relaxed.masses(), &[rat(1, 3), rat(2, 3)]);
    assert!(returned.balances());
    assert_eq!(
        returned.production.compare(&SymbolicSurprisal::zero()),
        Ok(ExactOrdering::Greater)
    );
    let extracted = returned.work().scaled(&-Rat::one());
    assert_eq!(
        extracted.compare(&returned.free_energy_drop),
        Ok(ExactOrdering::Less)
    );
    assert!(returned.restore_production.is_zero());
    assert!(returned.first_law_residual().is_zero());
    // The closed account: the ensemble's change and the reservoir's `−Q` sum to the production
    // `D₂(p‖q′) > 0`, and the sign is decided.
    let closed = returned.closed_entropy();
    assert_eq!(
        closed.ensemble.plus(&returned.bath.entropy),
        returned.production
    );
    assert_eq!(closed.second_law(), Ok(SecondLaw::Certified));
    assert!(closed.total().unwrap().lower > Rat::zero());
}

/// Lean `restore_production_zero`; `Physics/Thermal/Exchange.reservoir_entropy_limit` (owed in #62);
/// `Physics/Spacetime/StressEnergy.sourceMap`: with a dyadic population the heat is a rational
/// number of bits, `Q = 1/4`. The port's reservoir at `T = 3` gives `T·Q = 3/4`, its entropy
/// changes by exactly `−Q = −1/4` (the rational case is `Reservoir::receive`), its external
/// support returns the `3/4`, and through the bath region's internal energy the `−3/4` reaches the
/// stress–energy source's `T⁰⁰`.
#[test]
fn the_port_heat_returns_to_the_reservoir_and_the_source() {
    let (port, population, covector) = four_state_port();
    let returned = apply(&port, &population, &covector).unwrap();
    assert!(returned.balances());
    assert_eq!(returned.heat(), bits(rat(1, 4)));
    assert_eq!(returned.bath.temperature, integer(3));
    assert_eq!(returned.bath.energy_given, bits(rat(3, 4)));
    assert_eq!(returned.bath.entropy, bits(rat(-1, 4)));
    assert_eq!(returned.bath.support_return, bits(rat(3, 4)));
    assert_eq!(returned.bath.rational_energy_given().unwrap(), rat(3, 4));
    let booked = port.bath().receive(&rat(-3, 4));
    assert_eq!(bits(booked.entropy), returned.bath.entropy);
    assert_eq!(bits(booked.support_return), returned.bath.support_return);
    // The stress–energy chart of the bath region: its internal energy is moved by the reservoir's
    // energy and read at `T⁰⁰`; no entropy is read from this cell.
    let region = port.bath().cell(&integer(2)).unwrap();
    let region_after = ThermalCell::new(
        region.capacity().clone(),
        region.energy() - returned.bath.rational_energy_given().unwrap(),
    )
    .unwrap();
    assert_eq!(region_after.energy(), &rat(21, 4));
    let volume = ControlVolume::new(GridCell::unit_cube(3).unwrap()).unwrap();
    let flow = AffineFlow {
        velocity: RatVec3::zero(),
        gradient: RatMat3::from_i64([[0, 0, 0], [0, 0, 0], [0, 0, 0]]),
    };
    let source = |cell: &ThermalCell| {
        source_map(&ConstitutedState::of_cells(
            &volume,
            integer(1),
            cell,
            Rat::zero(),
            NewtonianMaterial::new(Rat::zero(), Rat::zero()),
            &flow,
            RatVec3::zero(),
        ))
    };
    assert_eq!(
        source(&region_after).at(0, 0) - source(&region).at(0, 0),
        rat(-3, 4)
    );
}

/// [counterexample] The fixture's heat `H₂(q) − H₂(p)` is irrational in bits. The reservoir
/// receives it exactly as a form, its entropy the negated heat; a consumer whose energy is rational
/// (the stress–energy source, a finite cell) cannot, and refuses it rather than rounding.
#[test]
fn an_irrational_heat_is_received_exactly_by_the_reservoir_and_refused_by_a_rational_consumer() {
    let (port, population, covector) = port_and_covector();
    let returned = apply(&port, &population, &covector).unwrap();
    assert_eq!(returned.bath.entropy, returned.heat().scaled(&-Rat::one()));
    assert_eq!(
        returned.bath.energy_given,
        returned.heat().scaled(&integer(3))
    );
    assert!(matches!(
        returned.bath.rational_energy_given(),
        Err(InformationError::IrrationalHeat { .. })
    ));
    assert!(matches!(
        returned.closed_entropy_against(&finite_bath()),
        Err(InformationError::IrrationalHeat { .. })
    ));
    let closed = returned.closed_entropy();
    assert_eq!(closed.second_law(), Ok(SecondLaw::Certified));
    let total = closed.total().unwrap();
    assert_eq!(total, EntropyEnclosure::point(Rat::zero()));
}

/// [counterexample] **A balance is not a second-law certificate** (G13; Lean
/// `Physics/Thermal/Exchange.finite_bath_destroys_entropy`, `finite_bath_fixture`, owed in #62). The four-state
/// fixture closes every balance of the protocol: the matched covector produces nothing, the first
/// law closes, and at `T = 3` the ensemble's `+1/4` bit is met by the reservoir's exact `−1/4`, a
/// total of exactly zero. Drawn from the finite cell of capacity 2 and energy 6 instead, the cell
/// goes to `21/4`, its temperature to `21/8`, and its entropy `2 ln(7/8)` is below `−1/4`: the
/// Clausius readings give the total `[−1/28, 0]`, undecided because `ln(1 − x) < −x` is strict, and
/// the series enclosure decides it strictly negative, between `−1/58` and `−1/64`.
#[test]
fn a_balance_is_not_a_second_law_certificate_the_finite_bath_fixture() {
    let (port, population, covector) = four_state_port();
    let returned = apply(&port, &population, &covector).unwrap();
    assert!(returned.balances());
    assert!(returned.production.is_zero());
    assert_eq!(returned.entropy_change, bits(rat(1, 4)));
    // The reservoir: the series is `(+1/4, −1/4)` and the sum exactly zero.
    let closed = returned.closed_entropy();
    assert_eq!(closed.ensemble, bits(rat(1, 4)));
    assert_eq!(closed.bath, BathEntropy::Exact(bits(rat(-1, 4))));
    assert_eq!(closed.second_law(), Ok(SecondLaw::Certified));
    assert_eq!(
        closed.total().unwrap(),
        EntropyEnclosure::point(Rat::zero())
    );
    // The finite cell: the same ensemble, the cell's own entropy.
    let finite = returned.closed_entropy_against(&finite_bath()).unwrap();
    assert_eq!(finite.ensemble, bits(rat(1, 4)));
    let after = ThermalCell::new(integer(2), rat(21, 4)).unwrap();
    assert_eq!(after.temperature(), rat(21, 8));
    let clausius = EntropyEnclosure::of_cell(&finite_bath(), &after);
    assert_eq!(
        (clausius.lower.clone(), clausius.upper.clone()),
        (rat(-2, 7), rat(-1, 4))
    );
    let touching = finite.ensemble_enclosure().unwrap().plus(&clausius);
    assert_eq!(
        (touching.lower.clone(), touching.upper.clone()),
        (rat(-1, 28), Rat::zero())
    );
    assert_eq!(touching.second_law(), SecondLaw::Undecided);
    assert_eq!(finite.second_law(), Ok(SecondLaw::Violated));
    let total = finite.total().unwrap();
    assert!(total.lower > rat(-1, 58) && total.upper < rat(-1, 64));
    // The reservoir's total dominates the cell's: the cell's bath entropy is below `−1/4`.
    match &finite.bath {
        BathEntropy::Enclosed(bath) => assert!(bath.upper < rat(-1, 4)),
        BathEntropy::Exact(_) => unreachable!("a finite cell's entropy is enclosed"),
    }
}

/// [counterexample] The other direction: the ensemble delivers `1/4` bit of heat (`ΔS = −1/4`) to
/// the cell, which goes from 6 to `27/4`; the Clausius total is `[−1/36, 0]`, and the sharp total
/// is strictly negative. A finite bath loses on either side of the heat's sign. Against the
/// reservoir the same protocol is exactly zero.
#[test]
fn a_finite_bath_destroys_entropy_in_either_direction() {
    let (port, population, covector) = four_state_port_reversed();
    let returned = apply(&port, &population, &covector).unwrap();
    assert!(returned.balances());
    assert_eq!(returned.entropy_change, bits(rat(-1, 4)));
    assert_eq!(returned.bath.energy_given, bits(rat(-3, 4)));
    assert_eq!(
        returned.closed_entropy().total().unwrap(),
        EntropyEnclosure::point(Rat::zero())
    );
    let finite = returned.closed_entropy_against(&finite_bath()).unwrap();
    let after = ThermalCell::new(integer(2), rat(27, 4)).unwrap();
    let clausius = EntropyEnclosure::of_cell(&finite_bath(), &after);
    assert_eq!(
        (clausius.lower.clone(), clausius.upper.clone()),
        (rat(2, 9), rat(1, 4))
    );
    let touching = finite.ensemble_enclosure().unwrap().plus(&clausius);
    assert_eq!(
        (touching.lower.clone(), touching.upper.clone()),
        (rat(-1, 36), Rat::zero())
    );
    assert_eq!(touching.second_law(), SecondLaw::Undecided);
    assert_eq!(finite.second_law(), Ok(SecondLaw::Violated));
}

/// The idealization's cost shrinks with the capacity: the same matched protocol against cells of
/// capacity `10⁶` and `10⁹` at `T = 3` is still strictly negative, within `−1/10⁷` and `−1/10¹⁰`
/// respectively (the defect is `Q²/2C` to first order, `1/(32·10⁶)` and `1/(32·10⁹)`), and the
/// reservoir is the limit where it vanishes.
#[test]
fn the_finite_bath_defect_shrinks_with_the_capacity() {
    let (port, population, covector) = four_state_port();
    let returned = apply(&port, &population, &covector).unwrap();
    for (capacity, floor) in [
        (1_000_000i64, rat(-1, 10_000_000)),
        (1_000_000_000, rat(-1, 10_000_000_000)),
    ] {
        let cell = port.bath().cell(&integer(capacity)).unwrap();
        let finite = returned.closed_entropy_against(&cell).unwrap();
        assert_eq!(finite.second_law(), Ok(SecondLaw::Violated));
        let total = finite.total().unwrap();
        assert!(total.lower > floor && total.upper < Rat::zero());
    }
}

/// A cell at another temperature is not the port's bath: the account refuses it.
#[test]
fn a_cell_at_another_temperature_is_refused() {
    let (port, population, covector) = four_state_port();
    let returned = apply(&port, &population, &covector).unwrap();
    let colder = ThermalCell::new(integer(2), integer(4)).unwrap();
    assert_eq!(
        returned.closed_entropy_against(&colder),
        Err(InformationError::BathTemperature {
            reservoir: Box::new(integer(3)),
            cell: Box::new(integer(2)),
        })
    );
}

/// [counterexample] Lean `equal_face_different_effort`: the populations `(1/3, 2/3)` and `(2/3, 1/3)`
/// return one cross-entropy face against the uniform reference, but their efforts at the uniform
/// port differ.
#[test]
fn equal_cross_entropy_conceals_different_efforts() {
    let uniform = law(&[rat(1, 2), rat(1, 2)]);
    let (left, right) = (law(&[rat(1, 3), rat(2, 3)]), law(&[rat(2, 3), rat(1, 3)]));
    assert_eq!(
        uniform.cross_entropy(&left).unwrap(),
        uniform.cross_entropy(&right).unwrap()
    );
    let port = ThermalPort::new(bath(), levels_of(&uniform), uniform.clone()).unwrap();
    let covector = |population: &PositiveLaw| -> Vec<LevelCovector> {
        uniform
            .masses()
            .iter()
            .zip(population.masses())
            .map(|(q, p)| LevelCovector::of_intensities(q, p).unwrap())
            .collect()
    };
    let left_return = apply(&port, &left, &covector(&left)).unwrap();
    let right_return = apply(&port, &right, &covector(&right)).unwrap();
    assert_ne!(left_return.effort, right_return.effort);
}

/// Lean `Aeon/Production/FirstLaw.hasDerivAt_crossEntropy`: both motions enter the rate. A population moving
/// at `(1, −1)` against `(1/4, 3/4)` gives `ln 2 · log₂ 3 = ln 3`; the reference's motion enters as the
/// exact rational `−Σ p q̇/q`.
#[test]
fn the_cross_entropy_rate_carries_both_motions() {
    let rate = cross_entropy_rate(
        &law(&[rat(1, 2), rat(1, 2)]),
        &[integer(1), integer(-1)],
        &law(&[rat(1, 4), rat(3, 4)]),
        &[rat(1, 8), rat(-1, 8)],
    )
    .unwrap();
    assert_eq!(rate.log2_part, log2(&integer(3)));
    assert_eq!(
        rate.rational_part,
        -(rat(1, 2) * rat(1, 8) / rat(1, 4)) + rat(1, 2) * rat(1, 8) / rat(3, 4)
    );
}

/// [counterexample] Lean `moving_reference_rate`: a fixed population against a moving reference
/// changes its cross-entropy at `2/3` while the population term is zero.
#[test]
fn the_reference_motion_is_load_bearing() {
    let population = law(&[rat(1, 3), rat(2, 3)]);
    let reference = law(&[rat(1, 2), rat(1, 2)]);
    let with_motion = cross_entropy_rate(
        &population,
        &[Rat::zero(), Rat::zero()],
        &reference,
        &[integer(1), integer(-1)],
    )
    .unwrap();
    let population_only = cross_entropy_rate(
        &population,
        &[Rat::zero(), Rat::zero()],
        &reference,
        &[Rat::zero(), Rat::zero()],
    )
    .unwrap();
    assert_eq!(with_motion.rational_part, rat(2, 3));
    assert!(with_motion.log2_part.is_zero());
    assert!(population_only.is_zero());
}

/// [counterexample] Lean `sum_rate_eq_zero`: a rate that changes the total mass is a moving support,
/// refused.
#[test]
fn a_moving_support_is_refused() {
    let half = law(&[rat(1, 2), rat(1, 2)]);
    let refused = cross_entropy_rate(
        &half,
        &[integer(1), Rat::zero()],
        &half,
        &[Rat::zero(), Rat::zero()],
    );
    assert!(matches!(
        refused,
        Err(InformationError::MovingSupport { .. })
    ));
}

/// Lean `hasDerivAt_crossEntropy_clocks`: on plural clocks each dot is converted through the join of
/// the axes, `dτ_axis/dτ_common`.
#[test]
fn the_rate_on_plural_clocks_converts_each_dot_through_the_join() {
    let rates = [
        AxisRate::new(
            ClockAxis::Source,
            ClockAxis::Observation,
            Presentation::new(integer(3), integer(1)),
        )
        .unwrap(),
        AxisRate::new(
            ClockAxis::Receiving,
            ClockAxis::Observation,
            Presentation::new(integer(1), integer(2)),
        )
        .unwrap(),
    ];
    let join = join_axes(&rates).unwrap();
    let (population, population_rate) = (law(&[rat(1, 2), rat(1, 2)]), [integer(1), integer(-1)]);
    let (reference, reference_rate) = (law(&[rat(1, 4), rat(3, 4)]), [rat(1, 8), rat(-1, 8)]);
    let clocked = cross_entropy_rate_on_clocks(
        Clocked {
            law: &population,
            rate: &population_rate,
            axis: ClockAxis::Source,
        },
        Clocked {
            law: &reference,
            rate: &reference_rate,
            axis: ClockAxis::Receiving,
        },
        &join,
        ClockAxis::Observation,
    )
    .unwrap();
    let still = [Rat::zero(), Rat::zero()];
    let population_term =
        cross_entropy_rate(&population, &population_rate, &reference, &still).unwrap();
    let reference_term =
        cross_entropy_rate(&population, &still, &reference, &reference_rate).unwrap();
    assert_eq!(
        clocked,
        population_term
            .scaled(&integer(3))
            .plus(&reference_term.scaled(&rat(1, 2)))
    );
}

/// [counterexample] Lean `triangle_defect`: when the declared rates do not close around a cycle, the
/// rate on plural clocks is refused with the join's defect.
#[test]
fn a_clock_defect_refuses_the_rate() {
    let rates = [
        AxisRate::new(
            ClockAxis::Source,
            ClockAxis::Receiving,
            Presentation::new(integer(2), integer(1)),
        )
        .unwrap(),
        AxisRate::new(
            ClockAxis::Receiving,
            ClockAxis::Fluid,
            Presentation::new(integer(3), integer(1)),
        )
        .unwrap(),
        AxisRate::new(
            ClockAxis::Fluid,
            ClockAxis::Source,
            Presentation::new(integer(1), integer(5)),
        )
        .unwrap(),
    ];
    let join = join_axes(&rates).unwrap();
    let population = law(&[rat(1, 2), rat(1, 2)]);
    let still = [Rat::zero(), Rat::zero()];
    let refused = cross_entropy_rate_on_clocks(
        Clocked {
            law: &population,
            rate: &still,
            axis: ClockAxis::Source,
        },
        Clocked {
            law: &population,
            rate: &still,
            axis: ClockAxis::Receiving,
        },
        &join,
        ClockAxis::Fluid,
    );
    assert!(matches!(
        refused,
        Err(InformationError::Aeon(error)) if matches!(*error, AeonError::AxesDefect { .. })
    ));
}

/// Lean `hasDerivAt_kl` at a fixed reference: the free energy's rate is the ratio covector paired with
/// the produced velocity, `Σ ṗ log₂(p/q)`; at the reference it vanishes.
#[test]
fn the_free_energy_rate_pairs_the_covector_with_the_velocity() {
    let rate = free_energy_rate(
        &law(&[rat(1, 3), rat(2, 3)]),
        &[integer(1), integer(-1)],
        &law(&[rat(2, 3), rat(1, 3)]),
    )
    .unwrap();
    assert_eq!(rate, log2(&rat(1, 2)).minus(&log2(&integer(2))));
    let at_rest = free_energy_rate(
        &law(&[rat(2, 3), rat(1, 3)]),
        &[integer(1), integer(-1)],
        &law(&[rat(2, 3), rat(1, 3)]),
    )
    .unwrap();
    assert!(at_rest.is_zero());
}

fn fluid_step() -> ExactRatMatrix {
    ExactRatMatrix::new(vec![
        vec![integer(1), rat(1, 2)],
        vec![Rat::zero(), rat(1, 2)],
    ])
    .unwrap()
}

fn thermal_step() -> ExactRatMatrix {
    ExactRatMatrix::new(vec![
        vec![rat(1, 2), Rat::zero()],
        vec![rat(1, 2), integer(1)],
    ])
    .unwrap()
}

/// Lean `commuting_square_reads_alike`: a commuting square returns one population and one
/// cross-entropy.
#[test]
fn a_commuting_flow_square_returns_one_cross_entropy() {
    let squared = fluid_step().multiply(&fluid_step()).unwrap();
    let square = flow_square(
        &fluid_step(),
        &squared,
        &law(&[rat(1, 2), rat(1, 2)]),
        &law(&[rat(1, 3), rat(2, 3)]),
    )
    .unwrap();
    assert!(matches!(
        square,
        FlowSquare::ClosesOnState {
            matrices_commute: true,
            ..
        }
    ));
}

/// [counterexample] Agreement on one state is not commutation: the two swaps `(0 1)` and `(1 2)` do
/// not commute, yet both fix the uniform law, so the square closes on it; and a step that does not
/// keep a population a population is refused.
#[test]
fn a_square_can_close_on_a_state_without_commuting() {
    let permutation = |image: [usize; 3]| {
        ExactRatMatrix::new(
            (0..3)
                .map(|row| {
                    (0..3)
                        .map(|column| {
                            if image[column] == row {
                                Rat::one()
                            } else {
                                Rat::zero()
                            }
                        })
                        .collect()
                })
                .collect(),
        )
        .unwrap()
    };
    let uniform = law(&[rat(1, 3), rat(1, 3), rat(1, 3)]);
    let square = flow_square(
        &permutation([1, 0, 2]),
        &permutation([0, 2, 1]),
        &uniform,
        &uniform,
    )
    .unwrap();
    assert!(matches!(
        square,
        FlowSquare::ClosesOnState {
            matrices_commute: false,
            ..
        }
    ));
    let scaling = ExactRatMatrix::from_diagonal(vec![integer(1), integer(2)]).unwrap();
    assert_eq!(
        flow_square(
            &scaling,
            &fluid_step(),
            &law(&[rat(1, 2), rat(1, 2)]),
            &law(&[rat(1, 2), rat(1, 2)]),
        ),
        Err(InformationError::NotAStep {
            what: "the first step",
            column: 1
        })
    );
}

/// [counterexample] Lean `flow_square_orders`, `square_defect`, `flow_square_crossEntropy_differs`:
/// the fluid and thermal steps do not commute; the orders return `(3/8, 5/8)` and `(5/8, 3/8)`, the
/// commutator on the state is their difference, and their cross-entropies against `(1/3, 2/3)` differ
/// by exactly `−1/4` bit.
#[test]
fn a_noncommuting_flow_square_changes_the_cross_entropy() {
    let square = flow_square(
        &fluid_step(),
        &thermal_step(),
        &law(&[rat(1, 2), rat(1, 2)]),
        &law(&[rat(1, 3), rat(2, 3)]),
    )
    .unwrap();
    let FlowSquare::Defect {
        first_then_second,
        second_then_first,
        commutator_on_state,
        cross_entropy_difference,
    } = square
    else {
        panic!("the steps do not commute");
    };
    assert_eq!(first_then_second, vec![rat(3, 8), rat(5, 8)]);
    assert_eq!(second_then_first, vec![rat(5, 8), rat(3, 8)]);
    assert_eq!(commutator_on_state, vec![rat(-1, 4), rat(1, 4)]);
    assert_eq!(
        cross_entropy_difference,
        log2(&integer(2)).scaled(&rat(-1, 4))
    );
}
