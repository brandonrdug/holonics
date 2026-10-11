//! The contact material's forward tangent (Refs #73 #62; the held-carry record §2 (e), §3).
//!
//! On 0279's field and constitution, with one contact's factors declared as a test chart, the
//! tangent `χ` carried beside an exact Word along one factor direction `H` is checked against the
//! Word itself run at `θ ± εH`: the passage is a rational function of `ε`, so the central residual
//! `(x(ε) − x(−ε))/2ε − χ` is `O(ε²)`. That is read as exact inequalities on the dyadic ladder
//! `ε = 2⁻ʲ`, never a decimal tolerance. A wrong or missing material forcing leaves the residual
//! at `O(1)`, and the ladder fails. The crossing into the next opening (eq. 3) is checked the same
//! way against the next Word's actual opening change.

use std::sync::Arc;

use num_traits::{Signed, Zero};

use super::support::{contact, encoded, ring};
use crate::compression::landmark::context::{BaseMeasure, StopPrior};
use crate::hnn::constitution::{Constitution, Locus};
use crate::hnn::field::{CribDeclaration, Current, Field, FieldDeclaration, ReceiverDeclaration};
use crate::hnn::moment::SourceMoment;
use crate::hnn::prediction::DamagedSection;
use crate::hnn::receiving::ReceivingPhases;
use crate::hnn::HnnError;
use crate::hnn::word::continuation::{MaterialDirection, MaterialTangent};
use crate::hnn::word::{Absorption, EndChange, Word, WordOpening};
use crate::ratio::linear::ExactRatMatrix;
use crate::ratio::{Rat, integer, rat};

// 0279's own fixture (`tests/finite_decrease.rs`), declared before any observation.

fn receiver() -> ReceiverDeclaration {
    ReceiverDeclaration {
        ring: 0,
        aperture: 3,
        tolerance: rat(1, 16),
        depth: 1,
        prior: StopPrior::half(),
        mass: 1,
        base: BaseMeasure::Even,
        receiving_prior: 0,
    }
}

fn field() -> Field {
    Field::declare(
        FieldDeclaration {
            rings: vec![ring(4, (0..4).collect()), ring(3, Vec::new())],
            contacts: vec![contact(0, 1, 3, 0)],
            loops: Vec::new(),
            sources: vec![0],
            offsets: Vec::new(),
            alphabet: 4,
            step: integer(1),
            exponent_grain: 1,
            receivers: vec![receiver()],
            crib: CribDeclaration {
                window: 16,
                offset: 1,
            },
            population: 1 << 16,
            lattice: Default::default(),
        }
        .by_lattice_rule(),
    )
    .unwrap()
}

fn material(field: &Field) -> Constitution {
    let reads = crate::hnn::retention::loci(field).into_iter().collect();
    super::learning::generic(field, 81)
        .rebased(Locus::Channel(0), 7, &reads)
        .unwrap()
}

/// 0279's exact Word on `theta` (source `[0, 1]`) opened on `opening` and left unrun, with its
/// junction steps.
fn unrun<'f>(
    field: &'f Field,
    theta: &Constitution,
    current: &Current,
    opening: &WordOpening,
) -> (Word<'f>, usize) {
    unrun_on(field, theta, current, &source(field, theta, current), opening)
}

/// 0279's source moment (source `[0, 1]`) at `theta` and `current`: one declared object, which a
/// test shares between Words to vary only their other context.
fn source(field: &Field, theta: &Constitution, current: &Current) -> Arc<SourceMoment> {
    let declared = receiver();
    let chart = encoded(field, &[0, 1]);
    let section =
        DamagedSection::of_runs(declared.aperture, &chart, vec![(0, chart.clone())]).unwrap();
    let phases = ReceivingPhases::declare(field, theta, current, &declared).unwrap();
    section.admit(field, theta, &phases).unwrap();
    let mut moment = SourceMoment::open_with(field, current, theta).unwrap();
    for &g in field.sources() {
        moment = moment
            .station_section(field, current, g, &section.placed())
            .unwrap();
    }
    Arc::new(moment)
}

/// [`unrun`] on the given source moment.
fn unrun_on<'f>(
    field: &'f Field,
    theta: &Constitution,
    current: &Current,
    source: &Arc<SourceMoment>,
    opening: &WordOpening,
) -> (Word<'f>, usize) {
    let phases = ReceivingPhases::declare(field, theta, current, &receiver()).unwrap();
    let (word, _) =
        Word::open_source_exact_received(field, theta, current, Arc::clone(source), opening).unwrap();
    (word, phases.junction_steps())
}

/// A `rows × rows` test-chart factor with exact entries `diagonal(i)` on the diagonal and
/// `upper` just above it.
fn factor(rows: usize, diagonal: impl Fn(usize) -> Rat, upper: Rat) -> ExactRatMatrix {
    ExactRatMatrix::new(
        (0..rows)
            .map(|i| {
                (0..rows)
                    .map(|j| {
                        if i == j {
                            diagonal(i)
                        } else if j == i + 1 {
                            upper.clone()
                        } else {
                            Rat::zero()
                        }
                    })
                    .collect()
            })
            .collect(),
    )
    .unwrap()
}

fn plus(a: &ExactRatMatrix, b: &ExactRatMatrix, s: &Rat) -> ExactRatMatrix {
    ExactRatMatrix::new(
        (0..a.rows())
            .map(|i| {
                (0..a.columns())
                    .map(|j| a.get(i, j).unwrap() + s * b.get(i, j).unwrap())
                    .collect()
            })
            .collect(),
    )
    .unwrap()
}

/// The declared material at `θ + εH` on contact 0's storage factor.
struct Declared {
    base: Constitution,
    storage: ExactRatMatrix,
    stiffness: ExactRatMatrix,
    dissipation: ExactRatMatrix,
    direction: ExactRatMatrix,
}

impl Declared {
    fn at(&self, epsilon: &Rat) -> Constitution {
        self.base
            .clone()
            .with_channel(
                0,
                plus(&self.storage, &self.direction, epsilon),
                self.stiffness.clone(),
                self.dissipation.clone(),
            )
            .unwrap()
    }
}

fn declared(field: &Field, current: &Current) -> Declared {
    let base = material(field);
    let (word, _) = unrun(field, &base, current, &WordOpening::Rest);
    let width = word.operands().contacts()[0].width();
    drop(word);
    Declared {
        base,
        storage: factor(width, |i| rat(2 + i as i64, 3), rat(1, 4)),
        stiffness: factor(width, |i| rat(1, 2 + i as i64), rat(1, 8)),
        dissipation: factor(width, |_| rat(1, 3), Rat::zero()),
        direction: factor(
            width,
            |i| if i == 0 { integer(1) } else { Rat::zero() },
            rat(1, 2),
        ),
    }
}

/// The storage form `C` of contact 0 that a Word on `theta` executes.
fn storage_form(field: &Field, theta: &Constitution, current: &Current) -> ExactRatMatrix {
    let (word, _) = unrun(field, theta, current, &WordOpening::Rest);
    word.operands().contacts()[0].forms().0.clone()
}

/// Every coordinate of a change, in one order.
fn flat(change: &EndChange) -> Vec<Rat> {
    let mut out = Vec::new();
    for wave in &change.storage {
        out.extend(wave.iter().cloned());
    }
    for [g, h] in &change.arrivals {
        out.extend(g.iter().cloned());
        out.extend(h.iter().cloned());
    }
    for [u, w] in &change.states {
        out.extend(u.iter().cloned());
        out.extend(w.iter().cloned());
    }
    for state in change.resonators.iter().flatten() {
        out.extend(state[0].iter().cloned());
        out.extend(state[1].iter().cloned());
    }
    out
}

fn l1(v: &[Rat]) -> Rat {
    v.iter().map(|x| x.abs()).sum()
}

/// The central residual's L1 norm, `‖(x(ε) − x(−ε))/2ε − χ‖₁`.
fn central(up: &[Rat], down: &[Rat], epsilon: &Rat, tangent: &[Rat]) -> Rat {
    let two_epsilon = integer(2) * epsilon;
    l1(&up
        .iter()
        .zip(down)
        .zip(tangent)
        .map(|((a, b), t)| (a - b) / &two_epsilon - t)
        .collect::<Vec<_>>())
}

/// The ladder's law: on `ε_j = 2⁻ʲ` an `O(ε²)` residual `r_j` satisfies `r_(j+1) ≤ r_j / 2` once
/// the expansion holds, and its scaled reading `4ʲ r_j` stays within twice the first one's.
fn second_order(residuals: &[(Rat, Rat)]) {
    let (first_epsilon, first) = &residuals[0];
    let scaled_first = first / (first_epsilon * first_epsilon);
    for pair in residuals.windows(2) {
        let ((_, r0), (_, r1)) = (&pair[0], &pair[1]);
        assert!(
            r1 * integer(2) <= *r0,
            "the central residual halves at least along the ladder: {r0} then {r1}"
        );
    }
    for (epsilon, residual) in residuals {
        assert!(
            residual / (epsilon * epsilon) <= &scaled_first * integer(2),
            "the central residual stays O(ε²): {residual} at ε = {epsilon}"
        );
    }
}

/// **(e), within one Word: the tangent is the passage's exact derivative.** The declared storage
/// direction's form derivative is read from the Words' own executed forms (`C(ε) − C(−ε)` over
/// `2ε`, exact for the quadratic `c cᵀ`). The tangent follows every full tick of the Word on `θ`,
/// and it is compared with the same Word run on `θ ± εH`.
#[test]
fn the_material_tangent_is_the_exact_derivative_of_its_passage() {
    let field = field();
    let current = Current::at_rest(&field);
    let declared = declared(&field, &current);
    let theta = declared.at(&Rat::zero());
    let one = Rat::from_integer(1.into());
    let delta_storage = plus(
        &storage_form(&field, &declared.at(&one), &current),
        &storage_form(&field, &declared.at(&-one.clone()), &current),
        &-one.clone(),
    );
    let delta_storage = plus(&delta_storage, &delta_storage, &-rat(1, 2));
    let direction = MaterialDirection {
        contact: 0,
        storage: Some(delta_storage),
        stiffness: None,
        dissipation: None,
    };

    let (mut word, steps) = unrun(&field, &theta, &current, &WordOpening::Rest);
    let mut tangent = MaterialTangent::held_opening(&word, theta.commit(), direction).unwrap();
    for _ in 0..steps {
        word.tick().unwrap();
        tangent.step(&word).unwrap();
    }
    let chi = flat(tangent.tangent());
    assert!(
        chi.iter().any(|x| !x.is_zero()),
        "the direction moves the passage"
    );

    let run = |epsilon: &Rat| {
        let (mut word, steps) = unrun(&field, &declared.at(epsilon), &current, &WordOpening::Rest);
        word.run(steps).unwrap();
        flat(&word.change().unwrap())
    };
    let residuals: Vec<(Rat, Rat)> = (4..9)
        .map(|j| {
            let epsilon = rat(1, 1i64 << j);
            let r = central(&run(&epsilon), &run(&-epsilon.clone()), &epsilon, &chi);
            println!("material tangent: ε = 2^-{j}: central residual {r}");
            (epsilon, r)
        })
        .collect();
    second_order(&residuals);
}

/// **(e), across the passage boundary: the crossing is eq. (3).** The tangent of the first Word's
/// carry, crossed by [`MaterialTangent::opened`], equals the derivative of the next Word's actual
/// opening change on the same material (opened on that carry with nothing absorbed), to `O(ε²)`
/// on the ladder. The same-`C` crossing keeps `χ_w`; a crossing that held the recorded momentum
/// parameter-constant would leave an `O(1)` residual here.
#[test]
fn the_material_tangent_crosses_into_the_next_opening() {
    let field = field();
    let current = Current::at_rest(&field);
    let declared = declared(&field, &current);
    let theta = declared.at(&Rat::zero());
    let one = Rat::from_integer(1.into());
    let delta_storage = plus(
        &storage_form(&field, &declared.at(&one), &current),
        &storage_form(&field, &declared.at(&-one.clone()), &current),
        &-one.clone(),
    );
    let delta_storage = plus(&delta_storage, &delta_storage, &-rat(1, 2));
    let direction = MaterialDirection {
        contact: 0,
        storage: Some(delta_storage),
        stiffness: None,
        dissipation: None,
    };

    let (mut word, steps) = unrun(&field, &theta, &current, &WordOpening::Rest);
    let mut tangent = MaterialTangent::held_opening(&word, theta.commit(), direction).unwrap();
    for _ in 0..steps {
        word.tick().unwrap();
        tangent.step(&word).unwrap();
    }
    let carry = word.reception_end().unwrap();
    let opening = WordOpening::Received {
        carry: carry.clone(),
        absorption: Absorption::Nothing,
    };
    let (second, _) = unrun(&field, &theta, &current, &opening);
    let conductances: Vec<Rat> = second
        .operands()
        .contacts()
        .iter()
        .map(|c| c.conductance().clone())
        .collect();
    drop(second);
    let opened = flat(&tangent.opened(&carry, &conductances, &field).unwrap());
    assert!(
        opened.iter().any(|x| !x.is_zero()),
        "the tangent survives the crossing"
    );

    let next_opening = |epsilon: &Rat| {
        let theta = declared.at(epsilon);
        let (mut first, steps) = unrun(&field, &theta, &current, &WordOpening::Rest);
        first.run(steps).unwrap();
        let opening = WordOpening::Received {
            carry: first.reception_end().unwrap(),
            absorption: Absorption::Nothing,
        };
        let (second, _) = unrun(&field, &theta, &current, &opening);
        flat(&second.change().unwrap())
    };
    let residuals: Vec<(Rat, Rat)> = (4..9)
        .map(|j| {
            let epsilon = rat(1, 1i64 << j);
            let r = central(
                &next_opening(&epsilon),
                &next_opening(&-epsilon.clone()),
                &epsilon,
                &opened,
            );
            println!("material tangent crossing: ε = 2^-{j}: central residual {r}");
            (epsilon, r)
        })
        .collect();
    second_order(&residuals);
}

/// A storage direction on contact 0 of the declared fixture.
fn storage_direction(declared: &Declared) -> MaterialDirection {
    MaterialDirection {
        contact: 0,
        storage: Some(declared.direction.clone()),
        stiffness: None,
        dissipation: None,
    }
}

/// **A tangent rides the Word it was opened on** (the word-binding defect). Word `A` and Word `B`
/// are of the same shape and the same opening, and differ only in contact 0's storage material
/// (`ε = 0` against `ε = 1/4`): `B`'s operands are not `A`'s, and `A`'s tangent is refused `B` at
/// every method that is handed a Word, with the tangent and its count unchanged. A Word of equal
/// values with a separately opened source (another declared object) is refused as well; the Word the
/// tangent was opened on continues.
#[test]
fn a_tangent_refuses_a_same_shape_word_of_changed_material_or_source() {
    let field = field();
    let current = Current::at_rest(&field);
    let declared = declared(&field, &current);
    let (theta_a, theta_b) = (declared.at(&Rat::zero()), declared.at(&rat(1, 4)));
    let (mut a, _) = unrun(&field, &theta_a, &current, &WordOpening::Rest);
    let (mut b, _) = unrun(&field, &theta_b, &current, &WordOpening::Rest);
    let (mut same_values, _) = unrun(&field, &theta_a, &current, &WordOpening::Rest);
    assert_ne!(a.operands(), b.operands(), "B's contact material is not A's");
    assert_eq!(a.operands(), same_values.operands());

    let mut tangent =
        MaterialTangent::held_opening(&a, theta_a.commit(), storage_direction(&declared)).unwrap();
    a.tick().unwrap();
    b.tick().unwrap();
    same_values.tick().unwrap();
    let before = tangent.clone();
    assert!(tangent.step(&b).is_err());
    assert!(tangent.anchor(&b, 0).is_err());
    assert!(tangent.clone().crossed_at_held_momentum(&b).is_err());
    assert!(tangent.step(&same_values).is_err());
    assert_eq!(tangent, before, "a refused tick changes nothing");
    assert_eq!(tangent.ticks(), 0);

    tangent.step(&a).unwrap();
    assert_eq!(tangent.ticks(), 1);
    assert!(flat(tangent.tangent()).iter().any(|x| !x.is_zero()), "A's tick moved the tangent");

    // A commit the Word was not opened at is refused at the opening.
    let (c, _) = unrun(&field, &theta_a, &current, &WordOpening::Rest);
    assert!(
        MaterialTangent::held_opening(&c, theta_a.commit() + 1, storage_direction(&declared)).is_err()
    );
}

/// **A port step is all or none** (the atomic-port defect). A tangent that declares no port, an
/// exchange whose matrices do not fit the World's extent, and one whose outputs would shrink the
/// World's tangent or the reflected storage (each matrix fits its input, but `F` is `1 × 2` where
/// the World has extent `2`: Codex's case) are refused without moving the tangent, the World's
/// tangent or the tick count, with a typed shape error that names the matrix; a fitting exchange
/// publishes the tick, the reflected storage and the World's successor together.
#[test]
fn a_port_step_publishes_the_tick_and_the_exchange_together_or_not_at_all() {
    let field = field();
    let current = Current::at_rest(&field);
    let declared = declared(&field, &current);
    let theta = declared.at(&Rat::zero());
    let (mut word, _) = unrun(&field, &theta, &current, &WordOpening::Rest);
    let extent = 2;
    let ring = 0;
    let identity = ExactRatMatrix::identity(extent).unwrap();
    let to_world = ExactRatMatrix::zero(extent, field.ring(ring).width()).unwrap();
    let from_world = ExactRatMatrix::zero(field.ring(ring).width(), extent).unwrap();
    let through = ExactRatMatrix::zero(field.ring(ring).width(), field.ring(ring).width()).unwrap();
    let mut none = MaterialTangent::held_opening(&word, theta.commit(), storage_direction(&declared)).unwrap();
    let mut ported = MaterialTangent::held_opening(&word, theta.commit(), storage_direction(&declared))
        .unwrap()
        .with_port(ring, extent);
    word.tick().unwrap();

    // No port declared.
    let before = none.clone();
    assert!(none.step_through_port(&word, &identity, &to_world, &from_world, &through).is_err());
    assert_eq!(none, before);
    assert_eq!(none.ticks(), 0);

    // A port whose matrices do not fit the extent: refused before the tick is staged, nothing published.
    let before = ported.clone();
    let misfit = ExactRatMatrix::identity(extent + 1).unwrap();
    assert!(ported.step_through_port(&word, &misfit, &to_world, &from_world, &through).is_err());
    assert_eq!(ported, before);
    assert_eq!((ported.ticks(), ported.world().unwrap().to_vec()), (0, vec![Rat::zero(); extent]));

    // Codex's shrinking case: every matrix fits its input, yet `F` has one output row where the World
    // has two, so a sum by zip would silently shorten the World's tangent. Each matrix's rows and
    // columns are checked, and the refusal is typed and changes nothing.
    let width = field.ring(ring).width();
    let zero = |rows: usize, columns: usize| ExactRatMatrix::zero(rows, columns).unwrap();
    // For each matrix, one case with the wrong number of output rows (the input columns fit) and one
    // with the wrong number of input columns.
    let cases = [
        ("F", zero(1, extent), "output rows"),
        ("F", zero(extent, extent + 1), "input columns"),
        ("G", zero(extent + 1, width), "output rows"),
        ("G", zero(extent, width + 1), "input columns"),
        ("P", zero(width + 1, extent), "output rows"),
        ("P", zero(width, extent + 1), "input columns"),
        ("Q", zero(width + 1, width), "output rows"),
        ("Q", zero(width, width + 1), "input columns"),
    ];
    for (which, bad, kind) in cases {
        let (mut f, mut g, mut p, mut q) =
            (identity.clone(), to_world.clone(), from_world.clone(), through.clone());
        match which {
            "F" => f = bad,
            "G" => g = bad,
            "P" => p = bad,
            _ => q = bad,
        }
        match ported.step_through_port(&word, &f, &g, &p, &q) {
            Err(HnnError::Shape { what, .. }) => assert!(what.contains(which), "{what} names {which}"),
            other => panic!("expected a shape refusal naming {which} ({kind}), found {other:?}"),
        }
        assert_eq!(ported, before, "a refused exchange ({which}, {kind}) changes nothing");
        assert_eq!(ported.world().unwrap().len(), extent);
    }

    // A fitting exchange publishes the tick, the reflected storage and the World's successor.
    ported.step_through_port(&word, &identity, &to_world, &from_world, &through).unwrap();
    assert_eq!(ported.ticks(), 1);
    assert_eq!(ported.world().unwrap(), vec![Rat::zero(); extent]);
    assert!(ported.tangent().storage[ring].iter().all(Zero::is_zero), "the reflected storage replaced the emitted one");
}

/// 0279's source moment for `symbols` (the chart the `unrun` helper builds), for the raw openers.
fn moment_of(field: &Field, theta: &Constitution, current: &Current, symbols: &[usize]) -> SourceMoment {
    let declared = receiver();
    let chart = encoded(field, symbols);
    let section =
        DamagedSection::of_runs(declared.aperture, &chart, vec![(0, chart.clone())]).unwrap();
    let phases = ReceivingPhases::declare(field, theta, current, &declared).unwrap();
    section.admit(field, theta, &phases).unwrap();
    let mut moment = SourceMoment::open_with(field, current, theta).unwrap();
    for &g in field.sources() {
        moment = moment
            .station_section(field, current, g, &section.placed())
            .unwrap();
    }
    moment
}

/// **A Word with no declared producer is no context** (the raw-opener route). The raw openers
/// (`Word::open_exact_received`) leave the Word without its producing material, current and source
/// binding. Two raw Words of one field and material on different source moments have equal operands,
/// and a tangent that treated "no producer" as equal to "no producer" would follow either: it is
/// refused at the opening instead, never silently identified.
#[test]
fn a_raw_word_with_no_declared_producer_is_refused_never_identified_with_another() {
    let field = field();
    let current = Current::at_rest(&field);
    let declared = declared(&field, &current);
    let theta = declared.at(&Rat::zero());
    let (moment_a, moment_b) = (
        moment_of(&field, &theta, &current, &[0, 1]),
        moment_of(&field, &theta, &current, &[0, 2]),
    );
    let (raw_a, _) =
        Word::open_exact_received(&field, &theta, &current, &moment_a, &WordOpening::Rest).unwrap();
    let (raw_b, _) =
        Word::open_exact_received(&field, &theta, &current, &moment_b, &WordOpening::Rest).unwrap();
    assert_eq!(raw_a.operands(), raw_b.operands(), "the same field and material");
    assert!(MaterialTangent::held_opening(&raw_a, theta.commit(), storage_direction(&declared)).is_err());
    assert!(MaterialTangent::held_opening(&raw_b, theta.commit(), storage_direction(&declared)).is_err());
    // The source-bound opener declares its producer, and the same call is admitted.
    let (bound, _) = unrun(&field, &theta, &current, &WordOpening::Rest);
    assert!(MaterialTangent::held_opening(&bound, theta.commit(), storage_direction(&declared)).is_ok());
}

/// **The full producing context is bound** (commit, opening and current, with equal operands). Every
/// Word here is opened on one shared source moment, so each case varies only its declared context: a
/// Word on the same contact material at another commit, a Word entered on the same carry under another
/// absorption (the same operands, the same tick), and a Word at a current one whole winding of ring 0
/// away (the same phase, the same operands) are not the Word the tangent was opened on. Each is refused
/// at `step`, with the tangent unchanged. A twin of equal context on the same source is the same Word
/// for the tangent and carries it, so each refusal is its varied context's alone.
#[test]
fn a_tangent_refuses_equal_operands_of_another_commit_opening_or_current() {
    let field = field();
    let current = Current::at_rest(&field);
    let declared = declared(&field, &current);
    let theta = declared.at(&Rat::zero());
    let direction = storage_direction(&declared);

    // Another commit, the same contact material: the channel re-based one level finer (a deposit
    // clock tick), then the same factors declared again.
    let reads = crate::hnn::retention::loci(&field).into_iter().collect();
    let again = declared
        .base
        .clone()
        .rebased(Locus::Channel(0), 8, &reads)
        .unwrap()
        .with_channel(
            0,
            declared.storage.clone(),
            declared.stiffness.clone(),
            declared.dissipation.clone(),
        )
        .unwrap();
    let shared = source(&field, &theta, &current);
    let (mut a, _) = unrun_on(&field, &theta, &current, &shared, &WordOpening::Rest);
    let (mut b, _) = unrun_on(&field, &again, &current, &shared, &WordOpening::Rest);
    let (mut twin, _) = unrun_on(&field, &theta, &current, &shared, &WordOpening::Rest);
    assert_ne!(theta.commit(), again.commit());
    assert_eq!(a.operands(), b.operands(), "equal operands at another commit");
    let mut tangent = MaterialTangent::held_opening(&a, theta.commit(), direction.clone()).unwrap();
    a.tick().unwrap();
    b.tick().unwrap();
    twin.tick().unwrap();
    let before = tangent.clone();
    assert!(tangent.step(&b).is_err(), "another commit, the same source");
    assert_eq!(tangent, before);
    tangent.step(&twin).unwrap();
    assert_eq!(tangent.ticks(), 1, "the twin of equal context carries the tangent");

    // Another current: ring 0 one whole winding on (its period is 4), the same phase.
    let wound = Current::at(&field, vec![4.into(), 0.into()]).unwrap();
    assert_ne!(wound, current);
    let (mut c, _) = unrun_on(&field, &theta, &current, &shared, &WordOpening::Rest);
    let (mut w, _) = unrun_on(&field, &theta, &wound, &shared, &WordOpening::Rest);
    assert_eq!(c.operands(), w.operands(), "equal operands at another current");
    let mut tangent = MaterialTangent::held_opening(&c, theta.commit(), direction.clone()).unwrap();
    assert!(tangent.clone().crossed_at_held_momentum(&w).is_err(), "another current at the crossing");
    tangent.clone().crossed_at_held_momentum(&c).unwrap();
    c.tick().unwrap();
    w.tick().unwrap();
    let before = tangent.clone();
    assert!(tangent.step(&w).is_err(), "another current, the same source");
    assert_eq!(tangent, before);
    tangent.step(&c).unwrap();

    // Another opening: the same carry crossed under complete absorption against none.
    let (mut first, steps) = unrun_on(&field, &theta, &current, &shared, &WordOpening::Rest);
    first.run(steps).unwrap();
    let carry = first.reception_end().unwrap();
    let nothing = WordOpening::Received { carry: carry.clone(), absorption: Absorption::Nothing };
    let complete = WordOpening::Received { carry, absorption: Absorption::Complete };
    let (mut x, _) = unrun_on(&field, &theta, &current, &shared, &nothing);
    let (mut y, _) = unrun_on(&field, &theta, &current, &shared, &complete);
    let (mut z, _) = unrun_on(&field, &theta, &current, &shared, &nothing);
    assert_eq!(x.opened_at(), y.opened_at());
    assert_eq!(x.operands(), y.operands(), "equal operands and tick under another opening");
    let mut tangent = MaterialTangent::held_opening(&x, theta.commit(), direction).unwrap();
    x.tick().unwrap();
    y.tick().unwrap();
    z.tick().unwrap();
    let before = tangent.clone();
    assert!(tangent.step(&y).is_err(), "another opening, the same source");
    assert_eq!(tangent, before);
    tangent.step(&z).unwrap();
    assert_eq!(tangent.ticks(), 1, "the twin of equal opening carries the tangent");
}
