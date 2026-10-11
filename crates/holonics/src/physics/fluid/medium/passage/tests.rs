//! The cross-medium passage's acceptance (the cross-medium record §4), each read exactly: (a) every
//! tick closes the joint balance with its heat at the reservoir and the closed second law
//! certified; (b) a two-mode arrival crosses the torus one hop per tick and the globe reads news on
//! its two excited modes and nothing on the contact's; (c) one deposit from that news, through the
//! joint return, moves only the touched rings' stiffness by the certified step, and a later
//! identical arrival is read on the same family; (d) the learned Holarchy releases from a declared
//! prelude and an independent globe reads it; (e) warm and cold remounts continue identically;
//! (f) a face-preserving relabelling moves no receipt. Readings print with `--nocapture`.

use num_traits::{One, Signed, Zero};

use super::*;
use crate::physics::fluid::medium::{CubicalTorus, Fibre, FluidMaterial};
use crate::ratio::gaussian::GaussianRat;
use crate::ratio::{integer, rat};

/// `n/d` with the denominator's factorization over the primes below 100 (the cofactor kept).
fn exact(value: &Rat) -> String {
    let mut d = value.denom().clone();
    if d == num_bigint::BigInt::one() {
        return value.to_string();
    }
    let mut factors = Vec::new();
    for p in [2u32, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] {
        let prime = num_bigint::BigInt::from(p);
        let mut power = 0;
        while (&d % &prime).is_zero() {
            d /= &prime;
            power += 1;
        }
        if power > 0 {
            factors.push(if power == 1 { p.to_string() } else { format!("{p}^{power}") });
        }
    }
    if d != num_bigint::BigInt::one() {
        factors.push(format!("[{d}]"));
    }
    format!("{} / ({})", value.numer(), factors.join("·"))
}

fn gaussian(z: &GaussianRat) -> String {
    format!("({}) + i({})", exact(&z.re), exact(&z.im))
}

fn polynomial(p: &crate::ratio::polynomial::RationalPolynomial) -> String {
    p.coefficients()
        .iter()
        .enumerate()
        .rev()
        .filter(|(_, c)| !c.is_zero())
        .map(|(k, c)| match k {
            0 => c.to_string(),
            1 => format!("({c})s"),
            _ => format!("({c})s^{k}"),
        })
        .collect::<Vec<_>>()
        .join(" + ")
}

/// The 6×6 torus under its acoustic law: `K = ρ₀ = 1`, `ν = 0`, `h = 1/2` (`h²β = 2 < 4`).
fn medium() -> FluidMedium {
    FluidMedium::acoustic(
        CubicalTorus::new(vec![6, 6]).unwrap(),
        FluidMaterial::new(Rat::one(), Rat::one(), Rat::zero()).unwrap(),
        Fibre::Real,
        rat(1, 2),
    )
    .unwrap()
}

/// The bank: three rings `C = 1`, `D = 1/4`, stiffness `65/64, 145/64, 257/64` (lines
/// `(s + 1/8)² + ω²` at `ω = 1, 3/2, 2`), the first two joined to both boundary vertices with one
/// orientation, the third (the contact) with opposite orientations. `order` permutes the rings.
fn bank(order: &[usize]) -> Bank {
    let stiffness = [rat(65, 64), rat(145, 64), rat(257, 64)];
    let rows = [[1, 1], [1, 1], [1, -1]];
    let n = order.len();
    Bank::found(
        Parametron::new(
            ExactRatMatrix::identity(n).unwrap(),
            vec![Rat::one(); n],
            order.iter().map(|k| stiffness[*k].clone()).collect(),
        )
        .unwrap(),
        ExactRatMatrix::identity(n).unwrap().scaled(&rat(1, 4)),
        ExactRatMatrix::new(
            order
                .iter()
                .map(|k| rows[*k].iter().map(|x| integer(*x)).collect())
                .collect(),
        )
        .unwrap(),
    )
    .unwrap()
}

/// The two-mode arrival: `a_t = Re z₁ᵗ + Re z₂ᵗ` for `t < 12`, `z₁ = (15 + 8i)/17`,
/// `z₂ = (55 + 48i)/73` (the Cayley images at `h = 1/2` of `i` and `3i/2`), then silence, over 24 ticks.
fn two_mode(vertex: usize) -> Arc<Arrival> {
    two_mode_over(vertex, 24, 12)
}

/// The same two-mode arrival over `span` ticks with a burst of `burst`: the remount and relabelling
/// tests read continuity and invariance, not the readings, so they run the shorter span.
fn two_mode_over(vertex: usize, span: u32, burst: u32) -> Arc<Arrival> {
    let (z1, z2) = (
        GaussianRat::new(rat(15, 17), rat(8, 17)),
        GaussianRat::new(rat(55, 73), rat(48, 73)),
    );
    let waveform = (0..span)
        .map(|t| if t < burst { z1.pow(t).re + z2.pow(t).re } else { Rat::zero() })
        .collect();
    Arc::new(Arrival::new(vertex, waveform))
}

struct Fixture {
    passage: CrossMediumPassage,
    arrival: Arc<Arrival>,
}

/// The passage at rest, translated by `(dx, dy)` with the rings in `order`: boundary `(5, 0)` and
/// `(1, 0)`, arrival at `(3, 3)` (five hops from each).
fn fixture(shift: [usize; 2], order: &[usize]) -> Fixture {
    let medium = medium();
    let torus = medium.torus().clone();
    let at = |x: usize, y: usize| torus.vertex(&[(x + shift[0]) % 6, (y + shift[1]) % 6]);
    let passage = CrossMediumPassage::found(
        medium,
        vec![at(5, 0), at(1, 0)],
        bank(order),
        Reservoir::new(integer(3)).unwrap(),
    )
    .unwrap();
    Fixture {
        arrival: two_mode(at(3, 3)),
        passage,
    }
}

fn contact_mode(perception: &Perception) -> usize {
    perception
        .modes()
        .iter()
        .find(|m| m.factor.coefficient(0) == rat(257, 64))
        .unwrap()
        .mode
}

/// A perception's readings, unbound: the binding is the producer's, and no equality of readings
/// stands in for it.
fn perceived(p: &Perception) -> impl PartialEq + std::fmt::Debug + use<> {
    (
        (p.opened(), p.ticks().to_vec(), p.gradient().to_vec(), p.score().clone(), p.modes().to_vec()),
        (p.excited().to_vec(), p.silent().to_vec(), p.reached(), p.distance(), p.weights().to_vec()),
    )
}

/// A deposit's readings, unbound.
fn deposited(d: &DepositReading) -> impl PartialEq + std::fmt::Debug + use<> {
    (
        (
            d.returned.covector().to_vec(),
            d.returned.reached().to_vec(),
            d.step.clone(),
            d.curvature.clone(),
            d.probes.clone(),
            d.landings.clone(),
            d.before.clone(),
            d.after.clone(),
        ),
        (
            d.epsilon.clone(),
            d.storage.clone(),
            d.score.clone(),
            d.bound.clone(),
            d.published.clone(),
            d.tangent_pairing.clone(),
            d.commit.clone(),
        ),
    )
}

fn print_modes(label: &str, modes: &[ModeReading]) {
    for mode in modes {
        println!(
            "{label} mode {} line {} silent {}",
            mode.mode,
            polynomial(&mode.factor),
            mode.silent
        );
        if let Some(series) = &mode.series {
            for (t, ((point, quadrance), winding)) in series
                .points
                .iter()
                .zip(&series.quadrance)
                .zip(&series.winding)
                .enumerate()
            {
                if point.is_zero() {
                    continue;
                }
                println!(
                    "{label} mode {} tick {}: point {} quadrance {} winding {:?}",
                    mode.mode,
                    t + 1,
                    gaussian(point),
                    exact(quadrance),
                    winding
                );
            }
            println!("{label} mode {} restarts {:?}", mode.mode, series.restarts);
        }
    }
}

fn check_ticks(label: &str, ticks: &[TickReading]) {
    for (t, tick) in ticks.iter().enumerate() {
        assert!(tick.residual.is_zero(), "{label} tick {t}: joint residual");
        assert!(tick.interface.is_zero(), "{label} tick {t}: interface power");
        assert_eq!(tick.second_law, SecondLaw::Certified, "{label} tick {t}");
        assert!(!tick.heat.is_negative());
    }
}

/// (a), (b), (c), (d) on one continuing passage.
#[test]
fn a_fluid_torus_drives_a_globe_that_learns_through_their_joint_return() {
    let Fixture {
        mut passage,
        arrival,
    } = fixture([0, 0], &[0, 1, 2]);

    // The founding storage form is full rank by exact inertia (F9's first branch).
    let founding_inertia = inertia(&passage.bank().storage().unwrap());
    println!("(F9) founding storage inertia {founding_inertia:?}");
    assert_eq!(founding_inertia.positive, 6);

    // (b) perception through the medium.
    let clock = std::time::Instant::now();
    let first = passage.receive(&arrival).unwrap();
    println!("(time) first reception {} ms", clock.elapsed().as_millis());
    check_ticks("(a) first", first.ticks());
    let heat: Rat = first.ticks().iter().map(|t| t.heat.clone()).sum();
    let delivered: Rat = first.ticks().iter().map(|t| t.arrival.clone()).sum();
    let stored: Rat = first.ticks().iter().map(|t| t.joint.clone()).sum();
    println!(
        "(a) first passage: delivered {} = stored {} + heat {}",
        exact(&delivered),
        exact(&stored),
        exact(&heat)
    );
    assert_eq!(delivered, &stored + &heat);
    let contact = contact_mode(&first);
    println!(
        "(b) distance {}, the bank first moves after {:?} ticks; excited {:?}, silent {:?} (contact line {contact})",
        first.distance(),
        first.reached(),
        first.excited(),
        first.silent()
    );
    assert_eq!(first.distance(), 5);
    assert_eq!(first.reached(), Some(first.distance() + 1));
    assert_eq!(first.silent(), [contact]);
    assert_eq!(first.excited().len(), 2);
    print_modes("(b) first", first.modes());
    println!("(b) score φ = {}", exact(first.score()));

    // (c) one deposit from that news.
    let clock = std::time::Instant::now();
    let deposit = passage.deposit(&first, &arrival).unwrap();
    println!("(time) deposit {} ms", clock.elapsed().as_millis());
    println!(
        "(c) covector {:?}, reached loci {:?}",
        deposit.returned.covector().iter().map(exact).collect::<Vec<_>>(),
        deposit.returned.reached()
    );
    assert!(deposit.returned.covector()[2].is_zero());
    assert_eq!(deposit.returned.reached(), [0, 1]);
    let step = deposit.step.clone().unwrap();
    println!(
        "(c) step 2^{} alignment {} curvature C₀ {} covector scale {} tangent pairing {:?}",
        step.exponent,
        exact(&step.alignment),
        exact(&deposit.curvature),
        exact(&step.covector),
        (exact(&deposit.tangent_pairing.0), exact(&deposit.tangent_pairing.1))
    );
    for probe in &deposit.probes {
        println!(
            "(c) probe 2^{}: φ(θ′) at the landed material {} secant {} admitted {}",
            probe.exponent,
            exact(&probe.score),
            exact(&probe.secant),
            probe.admitted
        );
    }
    for (k, landing) in deposit.landings.iter().enumerate() {
        println!(
            "(c) weight {k}: {} → {} on grain 2^-{} (refined {} levels), landed {}, carried {}",
            exact(&deposit.before[k]),
            exact(&deposit.after[k]),
            landing.lattice.exponent(),
            landing.levels,
            exact(&landing.landed),
            exact(&landing.carried)
        );
    }
    assert_eq!(deposit.after[2], deposit.before[2]);
    let storage = deposit.storage.clone().unwrap();
    println!(
        "(c) ε {}, storage at the held state {} → {}, work {}",
        exact(&deposit.epsilon),
        exact(&storage.before),
        exact(&storage.after),
        exact(&storage.work)
    );
    assert_eq!(&storage.after - &storage.before, storage.work);
    assert_eq!(deposit.commit.second_law().unwrap(), SecondLaw::Certified);
    println!(
        "(c) φ(θ) {} certified bound φ(θ) − ½ηa {} published φ(θ′) {}",
        exact(&deposit.score),
        exact(&deposit.bound),
        exact(&deposit.published)
    );
    assert!(deposit.published <= deposit.bound);

    // The later identical arrival, a new occurrence on a Holarchy that still carries the first.
    let clock = std::time::Instant::now();
    let later = passage.receive(&arrival).unwrap();
    println!("(time) later reception {} ms", clock.elapsed().as_millis());
    check_ticks("(a) later", later.ticks());
    assert_ne!(later.ticks(), first.ticks());
    assert_eq!(*later.score(), deposit.published);
    assert_eq!(later.silent(), [contact]);
    print_modes("(c) later", later.modes());
    println!(
        "(c) later score {} against first {}: {:?}",
        exact(later.score()),
        exact(first.score()),
        later.score().cmp(first.score())
    );
    for (a, b) in first.modes().iter().zip(later.modes()) {
        if let (Some(a), Some(b)) = (&a.series, &b.series) {
            let mut order = [0usize; 3];
            for (x, y) in a.quadrance.iter().zip(&b.quadrance) {
                order[match y.cmp(x) {
                    std::cmp::Ordering::Less => 0,
                    std::cmp::Ordering::Equal => 1,
                    std::cmp::Ordering::Greater => 2,
                }] += 1;
            }
            let total = |s: &PhaseSeries| s.quadrance.iter().sum::<Rat>();
            println!(
                "(c) mode {}: ticks where the later quadrance is below, equal, above the first: {:?}; sums {} → {}; windings at the end {:?} → {:?}",
                a.mode,
                order,
                exact(&total(a)),
                exact(&total(b)),
                a.winding.last(),
                b.winding.last()
            );
        }
    }
    let identity = passage
        .finite_return(&first, &deposit.returned, &later, &arrival)
        .unwrap();
    println!(
        "(c) finite return: Δφ {} = ⟨g, Δθ⟩ {} + cross {} + quadratic {} closes {}",
        exact(&identity.change),
        exact(&identity.first),
        exact(&identity.cross),
        exact(&identity.quadratic),
        identity.closes
    );
    assert!(identity.closes);

    // The comparison is consumed by the producer that issued it, on its present law: after the
    // deposit the first perception is no longer this producer's, and it is not of the present
    // declaration either (its producing weights are the predecessor's).
    assert!(passage.returned(&first).is_err());
    assert!(passage.recompared(&first, &arrival).is_err());

    // (d) generation from the changed field.
    let prelude = vec![
        Rat::one(),
        Rat::one(),
        Rat::one(),
        Rat::zero(),
        Rat::zero(),
        Rat::zero(),
    ];
    let learned = passage.release(&prelude, 16).unwrap();
    check_ticks("(d) learned release", &learned.ticks);
    let founding = fixture([0, 0], &[0, 1, 2]).passage;
    let unlearned = founding.release(&prelude, 16).unwrap();
    for (t, (a, b)) in learned.pressures.iter().zip(&unlearned.pressures).enumerate() {
        assert_eq!(&a[0] - &a[1], &b[0] - &b[1], "(d) tick {t}: the contact's antisymmetric release");
        println!(
            "(d) section {t}: learned release ({}, {}), founding release ({}, {})",
            exact(&a[0]),
            exact(&a[1]),
            exact(&b[0]),
            exact(&b[1])
        );
    }
    let read_learned = passage.family().read_release(&learned).unwrap();
    let read_founding = passage.family().read_release(&unlearned).unwrap();
    print_modes("(d) independent globe, learned release", &read_learned);
    print_modes("(d) independent globe, founding release", &read_founding);
    assert_eq!(read_learned[contact], read_founding[contact]);
    for globe in [passage.bank().globe().unwrap(), passage.founding().globe().unwrap()] {
        for mode in globe.modes() {
            let residue = mode.residue().unwrap();
            let entries: Vec<String> = (0..residue.rows())
                .flat_map(|i| (0..residue.columns()).map(move |j| (i, j)))
                .map(|(i, j)| polynomial(residue.entry(i, j).unwrap()))
                .collect();
            println!(
                "(d) chord line {} order {} residue [{}]",
                polynomial(mode.factor()),
                mode.order(),
                entries.join("; ")
            );
        }
    }
}

/// (b)'s discriminating contrast: the contact line's silence is the arrival's symmetry, not the
/// line's. An arrival off the mirror axis excites it.
#[test]
fn an_arrival_off_the_mirror_axis_excites_the_contact() {
    let Fixture { mut passage, .. } = fixture([0, 0], &[0, 1, 2]);
    let torus = passage.medium().torus().clone();
    let skew = Arc::new(Arrival::new(torus.vertex(&[2, 3]), two_mode(0).waveform().to_vec()));
    let perception = passage.receive(&skew).unwrap();
    println!(
        "(b) off-axis arrival: excited {:?}, silent {:?}",
        perception.excited, perception.silent
    );
    assert!(perception.silent.is_empty());
}

/// (e) **Warm and cold remounts continue identically** after a deposit: the next arrival's
/// perception, deposit and balances are equal on the continuing passage, its in-memory
/// continuation and its exact text read back.
#[test]
fn warm_and_cold_remounts_continue_identically() {
    let Fixture {
        mut passage,
        arrival,
    } = fixture([0, 0], &[0, 1, 2]);
    let arrival = two_mode_over(arrival.vertex(), 16, 8);
    let first = passage.receive(&arrival).unwrap();
    passage.deposit(&first, &arrival).unwrap();
    let continuation = passage.continuation();
    let text = continuation.text();
    println!("(e) continuation text: {} bytes", text.len());
    let remount = |continuation: &Continuation| {
        let medium = medium();
        let torus = medium.torus().clone();
        CrossMediumPassage::remount(
            medium,
            vec![torus.vertex(&[5, 0]), torus.vertex(&[1, 0])],
            bank(&[0, 1, 2]),
            Reservoir::new(integer(3)).unwrap(),
            continuation,
        )
        .unwrap()
    };
    let mut warm = remount(&continuation);
    let mut cold = remount(&Continuation::read(&text).unwrap());
    let mut readings = Vec::new();
    let mut second_weights = Vec::new();
    for continuing in [&mut passage, &mut warm, &mut cold] {
        let perception = continuing.receive(&arrival).unwrap();
        let deposit = continuing.deposit(&perception, &arrival).unwrap();
        second_weights = deposit.after.clone();
        readings.push((perceived(&perception), deposited(&deposit), continuing.continuation()));
    }
    assert_eq!(readings[0], readings[1]);
    assert_eq!(readings[0], readings[2]);
    println!(
        "(e) continuing, warm and cold: equal perceptions, deposits and continuations; second deposit's weights {:?}",
        second_weights.iter().map(exact).collect::<Vec<_>>()
    );
}

/// (f) **A face-preserving relabelling moves no receipt**: the torus translated by `(2, 3)` and
/// the rings reordered `(contact, S₂, S₁)`. Every balance, news value, mode reading and score is
/// equal; the covector and the landed weights are permuted with the rings.
#[test]
fn a_face_preserving_relabelling_moves_no_receipt() {
    let order = [2, 1, 0];
    let run = |shift: [usize; 2], order: &[usize]| {
        let Fixture {
            mut passage,
            arrival,
        } = fixture(shift, order);
        let arrival = two_mode_over(arrival.vertex(), 16, 8);
        let first = passage.receive(&arrival).unwrap();
        let deposit = passage.deposit(&first, &arrival).unwrap();
        let later = passage.receive(&arrival).unwrap();
        (first, deposit, later, passage.port().vertices().to_vec(), arrival.vertex())
    };
    let (a_first, a_deposit, a_later, a_boundary, a_vertex) = run([0, 0], &[0, 1, 2]);
    let (b_first, b_deposit, b_later, b_boundary, b_vertex) = run([2, 3], &order);
    println!(
        "(f) moved: boundary {a_boundary:?} → {b_boundary:?}, arrival {a_vertex} → {b_vertex}, ring order (S₁, S₂, contact) → (contact, S₂, S₁)"
    );
    for (a, b) in [(&a_first, &b_first), (&a_later, &b_later)] {
        assert_eq!(a.ticks(), b.ticks());
        for (k, ring) in order.iter().enumerate() {
            assert_eq!(b.gradient()[k], a.gradient()[*ring]);
        }
        assert_eq!(a.score(), b.score());
        assert_eq!(a.modes(), b.modes());
        assert_eq!(
            (a.excited(), a.silent(), a.reached(), a.distance()),
            (b.excited(), b.silent(), b.reached(), b.distance())
        );
    }
    for (k, ring) in order.iter().enumerate() {
        assert_eq!(b_deposit.returned.covector()[k], a_deposit.returned.covector()[*ring]);
        assert_eq!(b_deposit.after[k], a_deposit.after[*ring]);
        assert_eq!(b_deposit.landings[k], a_deposit.landings[*ring]);
    }
    assert_eq!(a_deposit.step, b_deposit.step);
    assert_eq!(a_deposit.probes, b_deposit.probes);
    assert_eq!(a_deposit.storage, b_deposit.storage);
    println!("(f) kept: every balance, news value, mode reading (lines, points, quadrances, windings), score, step, probe and storage return");
}

/// A one-node bank on the incidence rows `rows` (branches × nodes), capacities `[1, 1]`, the given
/// stiffness weights, no dissipation and one boundary port.
fn one_node_bank(rows: [i64; 2], stiffness: [i64; 2]) -> Bank {
    Bank::found(
        Parametron::new(
            ExactRatMatrix::new(rows.iter().map(|r| vec![integer(*r)]).collect()).unwrap(),
            vec![Rat::one(); 2],
            stiffness.iter().map(|w| integer(*w)).collect(),
        )
        .unwrap(),
        ExactRatMatrix::zero(1, 1).unwrap(),
        ExactRatMatrix::new(vec![vec![integer(1)]]).unwrap(),
    )
    .unwrap()
}

/// The one-node passage on `rows` with stiffness weights `[1, 1]`, and a short arrival beside the
/// port. The rows `[1; 2]` and `[2; 1]` give the same `C = K = 5` (Codex's counterexample).
fn one_node(rows: [i64; 2]) -> (CrossMediumPassage, Arc<Arrival>) {
    let medium = medium();
    let torus = medium.torus().clone();
    let passage = CrossMediumPassage::found(
        medium,
        vec![torus.vertex(&[1, 0])],
        one_node_bank(rows, [1, 1]),
        Reservoir::new(integer(3)).unwrap(),
    )
    .unwrap();
    let arrival = Arc::new(Arrival::new(
        torus.vertex(&[1, 1]),
        vec![integer(1), rat(-1, 2), rat(1, 4), Rat::zero(), Rat::zero(), Rat::zero()],
    ));
    (passage, arrival)
}

/// **Equal primal trajectories do not identify the coordinate return** (Codex's counterexample):
/// the incidence rows `[1; 2]` and `[2; 1]` give the same `C = K = 5`, the same trajectories, news
/// and score, and the returns `[a, 4a]` and `[4a, a]`. A perception of the one is refused by the
/// other, directly and by the current-producer comparison (the declarations differ).
#[test]
fn equal_primal_trajectories_do_not_identify_the_coordinate_return() {
    let (mut a, arrival) = one_node([1, 2]);
    let (mut b, _) = one_node([2, 1]);
    let (pa, pb) = (a.receive(&arrival).unwrap(), b.receive(&arrival).unwrap());
    assert!(!pa.score().is_zero());
    assert_eq!(pa.score(), pb.score());
    assert_eq!(pa.modes(), pb.modes());
    let (ga, gb) = (a.returned(&pa).unwrap(), b.returned(&pb).unwrap());
    println!(
        "(counterexample) score φ {}; returns {:?} against {:?}",
        exact(pa.score()),
        ga.covector().iter().map(exact).collect::<Vec<_>>(),
        gb.covector().iter().map(exact).collect::<Vec<_>>()
    );
    assert!(!ga.covector()[0].is_zero());
    assert_eq!(ga.covector()[1], integer(4) * &ga.covector()[0]);
    assert_eq!(gb.covector()[0], integer(4) * &gb.covector()[1]);
    assert_eq!(ga.covector()[0], gb.covector()[1]);
    assert!(b.returned(&pa).is_err());
    assert!(a.returned(&pb).is_err());
    assert!(b.recompared(&pa, &arrival).is_err());
    assert!(a.recompared(&pb, &arrival).is_err());
}

/// **The current-producer comparison**: a perception produced by an independently founded passage
/// of an equal declaration is refused by direct consumption (the other producer issued it) and
/// consumed through `recompared`, which runs this passage's own response from rest under its law
/// and issues its own comparison. The readings are equal, and the original producer refuses the
/// re-issued perception in turn.
#[test]
fn a_perception_produced_elsewhere_under_an_equal_declaration_is_re_issued_by_the_current_producer() {
    let (mut a, arrival) = one_node([1, 2]);
    let (mut other, _) = one_node([1, 2]);
    let pa = a.receive(&arrival).unwrap();
    assert!(other.returned(&pa).is_err());
    assert!(other.deposit(&pa, &arrival).is_err());
    let re = other.recompared(&pa, &arrival).unwrap();
    assert_eq!(re.score(), pa.score());
    assert_eq!(re.gradient(), pa.gradient());
    assert_eq!(re.modes(), pa.modes());
    assert_eq!(re.weights(), pa.weights());
    let own = other.returned(&re).unwrap();
    assert_eq!(own.covector(), a.returned(&pa).unwrap().covector());
    assert!(a.returned(&re).is_err());
}

/// **The source is borrowed, and read again against the comparison.** The comparison keeps `φ`, `g`
/// and its declaration, not the arrival; a deposit, a current-producer comparison and a finite return
/// are given the immutable source and refuse another one: under the producing law it must reproduce the
/// issued `φ` (and `g`).
#[test]
fn another_source_is_refused_where_the_comparison_is_read_again() {
    let (mut a, arrival) = one_node([1, 2]);
    let (other, _) = one_node([1, 2]);
    let doubled = Arc::new(Arrival::new(
        arrival.vertex(),
        arrival.waveform().iter().map(|x| x * integer(2)).collect(),
    ));
    let pa = a.receive(&arrival).unwrap();
    assert!(a.deposit(&pa, &doubled).is_err());
    assert!(other.recompared(&pa, &doubled).is_err());
    let second = a.receive(&arrival).unwrap();
    let returned = a.returned(&pa).unwrap();
    assert!(a.finite_return(&pa, &returned, &second, &doubled).is_err());
    // The right source is not refused as another source (the step itself may land or not).
    assert!(!matches!(
        a.deposit(&pa, &arrival),
        Err(FluidError::Holon(HolonError::ConformanceFailed { what })) if what.starts_with("the borrowed source")
    ));
}

/// **A finite return reads only the return issued for the comparison it compares**: a return of
/// the passage's other reception (equal values, no deposit between), and a return of another
/// passage's comparison, are refused; its own return closes the identity.
#[test]
fn a_finite_return_reads_only_the_return_issued_for_its_comparison() {
    let (mut a, arrival) = one_node([1, 2]);
    let (first, second) = (a.receive(&arrival).unwrap(), a.receive(&arrival).unwrap());
    let (r_first, r_second) = (a.returned(&first).unwrap(), a.returned(&second).unwrap());
    assert_eq!(r_first.covector(), r_second.covector());
    assert!(a.finite_return(&first, &r_second, &second, &arrival).is_err());
    let identity = a.finite_return(&first, &r_first, &second, &arrival).unwrap();
    assert!(identity.closes);
    let (mut b, _) = one_node([1, 2]);
    let pb = b.receive(&arrival).unwrap();
    let r_b = b.returned(&pb).unwrap();
    assert!(a.finite_return(&first, &r_b, &second, &arrival).is_err());
}

/// **A remount continues the founding declaration its continuation carries.** The continuation
/// carries the medium, the placement, the founding bank (incidence coordinates, capacities, stiffness
/// weights, dissipation, boundary) and the reservoir, by value. A founding that differs only in its
/// founding stiffness (the same incidence, `C`, `D` and `P`) accepts the carried weights and restores
/// the same running dynamics, yet the declared receiving family is a function of the founding
/// stiffness, so later modal perception would differ: the remount is refused, as is a founding of
/// another incidence, placement, reservoir or tick. The same declaration remounts, in memory and from
/// the exact text.
#[test]
fn a_remount_refuses_another_founding_declaration() {
    let (mut a, arrival) = one_node([1, 2]);
    a.receive(&arrival).unwrap();
    let continuation = a.continuation();
    let text = continuation.text();
    assert_eq!(Continuation::read(&text).unwrap(), continuation);
    let torus = medium().torus().clone();
    let boundary = vec![torus.vertex(&[1, 0])];
    let remount = |medium: FluidMedium, vertices: Vec<usize>, bank: Bank, temperature: i64| {
        move |continuation: &Continuation| {
            CrossMediumPassage::remount(
                medium,
                vertices,
                bank,
                Reservoir::new(integer(temperature)).unwrap(),
                continuation,
            )
        }
    };
    let same = || remount(medium(), boundary.clone(), one_node_bank([1, 2], [1, 1]), 3);
    assert!(same()(&continuation).is_ok());
    assert!(same()(&Continuation::read(&text).unwrap()).is_ok());
    let declined = |result: Result<CrossMediumPassage, FluidError>| {
        matches!(
            result,
            Err(FluidError::Holon(HolonError::ConformanceFailed { what }))
                if what.starts_with("a remount continues the founding declaration")
        )
    };
    // Only the founding stiffness changed: the carried weights [1, 1] fit the bank.
    assert!(declined(remount(medium(), boundary.clone(), one_node_bank([1, 2], [1, 2]), 3)(&continuation)));
    // Another incidence, placement, reservoir, tick.
    assert!(declined(remount(medium(), boundary.clone(), one_node_bank([2, 1], [1, 1]), 3)(&continuation)));
    assert!(declined(remount(medium(), vec![torus.vertex(&[3, 0])], one_node_bank([1, 2], [1, 1]), 3)(&continuation)));
    assert!(declined(remount(medium(), boundary.clone(), one_node_bank([1, 2], [1, 1]), 5)(&continuation)));
    let quarter = FluidMedium::acoustic(
        CubicalTorus::new(vec![6, 6]).unwrap(),
        FluidMaterial::new(Rat::one(), Rat::one(), Rat::zero()).unwrap(),
        Fibre::Real,
        rat(1, 4),
    )
    .unwrap();
    assert!(declined(remount(quarter, boundary.clone(), one_node_bank([1, 2], [1, 1]), 3)(&continuation)));
}

/// **The executed midpoint map can be singular** (Codex's counterexample to reversing it): for
/// `h = 1`, bulk `1`, one boundary node and one bank node, `C = K = 1`, `D = 3`, `P = 1`, the generator
/// `G` on `(q, x, v)` has eigenvalues `0, −1, −2`; `S = I − G/2` is invertible and `R = I + G/2` has the
/// kernel vector `(1, −1, 2)`, so `T = S⁻¹R` is singular with positive-definite storage and positive
/// weights. The stream therefore uses `S` and never `R⁻¹`.
#[test]
fn the_executed_midpoint_map_can_be_singular() {
    let g = ExactRatMatrix::new(vec![
        vec![Rat::zero(), Rat::zero(), integer(-1)],
        vec![Rat::zero(), Rat::zero(), integer(1)],
        vec![integer(1), integer(-1), integer(-3)],
    ])
    .unwrap();
    let identity = ExactRatMatrix::identity(3).unwrap();
    let half_g = g.scaled(&rat(1, 2));
    let s = identity.subtract(&half_g).unwrap();
    let r = identity.add(&half_g).unwrap();
    assert!(s.inverse().is_ok());
    assert!(r.inverse().is_err());
    let kernel = vec![integer(1), integer(-1), integer(2)];
    assert!(r.apply(&kernel).unwrap().iter().all(Zero::is_zero));
    // G v = −2 v on that vector: the eigenvalue −2 that h = 1 meets at R = I + G/2.
    let moved = g.apply(&kernel).unwrap();
    assert_eq!(moved, kernel.iter().map(|x| x * integer(-2)).collect::<Vec<_>>());
}

/// **The open nonlinear residual, measured** (Codex's condition 1, its second branch): the full
/// medium (shears, four transport colours, two face colours per turn of duration `h`) and the
/// acoustic law, the same bank at the same boundary and the same arrival on each turn's shears, from
/// rest. The face ticks act on zero vorticity and move nothing, so the difference at the boundary
/// after each turn is the transport `B(u, s)` the acoustic law omits, read exactly; it is zero until
/// the arrival has moved the medium twice over (its first velocity and its first condensation at a
/// common edge), and nonzero after.
#[test]
fn the_omitted_transport_is_measured_at_the_boundary() {
    let full = FluidMedium::new(
        CubicalTorus::new(vec![6, 6]).unwrap(),
        FluidMaterial::new(Rat::one(), Rat::one(), Rat::zero()).unwrap(),
        Fibre::Real,
        rat(1, 2),
    )
    .unwrap();
    let acoustic = medium();
    let torus = acoustic.torus().clone();
    let boundary = vec![torus.vertex(&[5, 0]), torus.vertex(&[1, 0])];
    let arrival = two_mode(torus.vertex(&[3, 3]));
    let holon = bank(&[0, 1, 2]).holon().unwrap();
    let ports = [
        PressurePort::attach(&full, boundary.clone(), holon.clone()).unwrap(),
        PressurePort::attach(&acoustic, boundary.clone(), holon).unwrap(),
    ];
    let v = torus.vertices();
    let rest = || (FluidState::new(zeros(v), zeros(torus.edges())), HolonState::new(zeros(6)));
    let (mut a_fluid, mut a_bank) = rest();
    let (mut f_fluid, mut f_bank) = rest();
    let silent = zeros(v);
    let turns = 6;
    let clock = std::time::Instant::now();
    for turn in 0..turns {
        let sources = arrival.at(turn, v);
        let ported = acoustic
            .tick_with_port(&a_fluid, &ports[1], &a_bank, &sources)
            .unwrap();
        a_bank = ported.bank.unwrap().into_state();
        a_fluid = ported.tick.next;
        for tick in 0..full.turn() {
            let input = if tick == 0 { &sources } else { &silent };
            let ported = full
                .tick_with_port(&f_fluid, &ports[0], &f_bank, input)
                .unwrap();
            if let Some(bank) = ported.bank {
                f_bank = bank.into_state();
            }
            f_fluid = ported.tick.next;
        }
        let residual: Vec<Rat> = boundary
            .iter()
            .map(|b| &f_fluid.pressure()[*b] - &a_fluid.pressure()[*b])
            .collect();
        let anywhere = f_fluid
            .pressure()
            .iter()
            .zip(a_fluid.pressure())
            .filter(|(f, a)| f != a)
            .count();
        println!(
            "(open) turn {} at {} ms: full − acoustic boundary pressures ({}, {}); vertices that differ {anywhere} of {v}; bank states equal {}",
            turn + 1,
            clock.elapsed().as_millis(),
            exact(&residual[0]),
            exact(&residual[1]),
            f_bank == a_bank
        );
    }
}

/// **The development read** (the waiting standard: a run's projection is the declared count times
/// the measured time per unit): the founding, then one forced passage of the fixture's law tick by
/// tick, each tick's wall milliseconds and the widest denominator (in bits) of the bank's state, then
/// one whole reception. Ignored by default; run alone by name.
#[test]
#[ignore]
fn development_read_of_the_passage_unit_costs() {
    let clock = std::time::Instant::now();
    let Fixture { passage, arrival } = fixture([0, 0], &[0, 1, 2]);
    println!("(dev) founding {} ms", clock.elapsed().as_millis());
    let vertices = passage.medium().torus().vertices();
    let mut fluid = FluidState::new(zeros(vertices), zeros(passage.medium().torus().edges()));
    let mut bank = HolonState::new(zeros(6));
    for tick in 0..arrival.waveform().len() {
        let start = std::time::Instant::now();
        let (next, checked, _, _) = passage
            .port_tick(passage.port(), &fluid, &bank, &arrival.at(tick, vertices))
            .unwrap();
        fluid = next;
        bank = checked.into_state();
        let bits = bank
            .configuration
            .iter()
            .map(|x| x.denom().bits())
            .max()
            .unwrap_or(0);
        println!("(dev) tick {tick}: {} ms, bank denominator {bits} bits", start.elapsed().as_millis());
    }
    let mut passage = passage;
    let start = std::time::Instant::now();
    passage.receive(&arrival).unwrap();
    println!("(dev) one reception {} ms", start.elapsed().as_millis());
}

// -------------------------------------------------------------------------------------------
// the borrowed source is an identity (Codex's source-identity findings, 6441f272 and de575737)

/// Codex's one-node passage: torus `[4, 4]`, real fibre, `h = bulk = C = P = 1`, density `20`,
/// viscosity `0`, one bank node of incidence `[1]` with capacity `1` and stiffness `w`, no
/// dissipation, one boundary vertex `(1, 0)`.
fn one_branch(weight: i64) -> CrossMediumPassage {
    let medium = FluidMedium::acoustic(
        CubicalTorus::new(vec![4, 4]).unwrap(),
        FluidMaterial::new(Rat::one(), integer(20), Rat::zero()).unwrap(),
        Fibre::Real,
        Rat::one(),
    )
    .unwrap();
    let torus = medium.torus().clone();
    let bank = Bank::found(
        Parametron::new(
            ExactRatMatrix::identity(1).unwrap(),
            vec![Rat::one()],
            vec![integer(weight)],
        )
        .unwrap(),
        ExactRatMatrix::zero(1, 1).unwrap(),
        ExactRatMatrix::new(vec![vec![Rat::one()]]).unwrap(),
    )
    .unwrap();
    CrossMediumPassage::found(
        medium,
        vec![torus.vertex(&[1, 0])],
        bank,
        Reservoir::new(integer(3)).unwrap(),
    )
    .unwrap()
}

/// The two arrivals of the counterexample at the boundary vertex, over two ticks.
fn jets(passage: &CrossMediumPassage) -> (Arc<Arrival>, Arc<Arrival>) {
    let vertex = passage.port().vertices()[0];
    (
        Arc::new(Arrival::new(vertex, vec![integer(1), rat(-1, 2)])),
        Arc::new(Arrival::new(vertex, vec![integer(2), integer(-4)])),
    )
}

/// **First-jet equivalence is not the source** (Codex's counterexample to the numerical guard). At
/// stiffness `w = 1` the arrivals `A = [1, −1/2]` and `B = [2, −4]` give the same `φ = 5/72` and
/// the same `g = −13/270`, so a source that merely reproduces the issued `φ` and `g` would have
/// passed as `A`; at `w = 2` and `w = 3` their `φ` differ. The comparison binds its source's
/// identity (a weak pointer, keeping no waveform), so `B` is refused for `A`'s comparison before
/// any probe, by every operation that reads the source again, and nothing is changed. A source
/// reconstructed with equal values is another declared object and is refused; an `Arc` clone
/// shares the object and passes; a dropped source is named unavailable.
#[test]
fn a_source_with_equal_first_jet_is_refused_by_identity() {
    let mut passage = one_branch(1);
    let (a, b) = jets(&passage);
    let pa = passage.receive(&a).unwrap();
    let mut twin = one_branch(1);
    let pb = twin.receive(&b).unwrap();
    // The first jet is equal: the numerical guard alone cannot tell them apart.
    assert_eq!(*pa.score(), rat(5, 72));
    assert_eq!(pa.gradient(), [rat(-13, 270)]);
    assert_eq!(pb.score(), pa.score());
    assert_eq!(pb.gradient(), pa.gradient());
    // Away from w = 1 the passages differ (Codex's readings, exactly).
    for (w, phi_a, phi_b) in [(2, rat(17669, 480200), rat(19856, 480200)), (3, rat(4409, 204800), rat(6596, 204800))] {
        let (mut at_a, mut at_b) = (one_branch(w), one_branch(w));
        let (a_w, b_w) = jets(&at_a);
        assert_eq!(*at_a.receive(&a_w).unwrap().score(), phi_a);
        assert_eq!(*at_b.receive(&b_w).unwrap().score(), phi_b);
        assert!(phi_a < phi_b);
    }
    println!(
        "source identity: at w = 1 both give φ = {} and g = {}; at w = 2: {} against {}; at w = 3: {} against {}",
        exact(pa.score()),
        exact(&pa.gradient()[0]),
        exact(&rat(17669, 480200)),
        exact(&rat(19856, 480200)),
        exact(&rat(4409, 204800)),
        exact(&rat(6596, 204800)),
    );

    // B is refused for A's comparison by every reader of the source, by identity, and nothing moves.
    let before = passage.continuation();
    let identity = |error: FluidError| match error {
        FluidError::Holon(HolonError::ConformanceFailed { what }) => what.starts_with("the borrowed source is the object"),
        _ => false,
    };
    assert!(identity(passage.deposit(&pa, &b).unwrap_err()));
    assert!(identity(twin.recompared(&pa, &b).unwrap_err() ));
    let second = passage.receive(&a).unwrap();
    let returned = passage.returned(&pa).unwrap();
    assert!(identity(passage.finite_return(&pa, &returned, &second, &b).unwrap_err()));
    let after_receive = passage.continuation();
    assert_ne!(after_receive, before, "a second reception moved the continuing state");
    assert!(identity(passage.deposit(&pa, &b).unwrap_err()));
    assert_eq!(passage.continuation(), after_receive, "a refused deposit changes nothing");
    assert_eq!(passage.bank().weights(), [integer(1)], "no deposit landed");

    // A source reconstructed with equal values is another declared object.
    let rebuilt = Arc::new(Arrival::new(a.vertex(), a.waveform().to_vec()));
    assert_eq!(*rebuilt, *a);
    assert!(identity(passage.deposit(&pa, &rebuilt).unwrap_err()));
    assert!(identity(passage.recompared(&pa, &rebuilt).unwrap_err()));
    // An explicit Arc clone shares the one exterior object and passes every reader.
    let shared = Arc::clone(&a);
    let reissued = passage.recompared(&pa, &shared).unwrap();
    assert_eq!(reissued.score(), pa.score());
    assert_eq!(reissued.gradient(), pa.gradient());
    assert_eq!(passage.finite_return(&pa, &returned, &second, &shared).unwrap().closes, true);
    // The shared source is not refused as another source (the step itself may land or not).
    assert!(!matches!(
        passage.deposit(&pa, &shared),
        Err(FluidError::Holon(HolonError::ConformanceFailed { what }))
            if what.starts_with("the borrowed source is the object") || what.contains("no longer available")
    ));
}

/// **A dropped source refuses honestly.** The comparison holds the source's identity without
/// keeping it alive: once the last strong reference is gone, a comparison cannot be read against any
/// source, and the refusal names the source as no longer available (not as another source).
#[test]
fn a_dropped_source_is_named_unavailable_and_nothing_is_kept_alive() {
    let mut passage = one_branch(1);
    let (a, _) = jets(&passage);
    let weak = Arc::downgrade(&a);
    let perception = passage.receive(&a).unwrap();
    assert_eq!(Arc::strong_count(&a), 1, "the comparison keeps no strong reference to the waveform");
    let rebuilt = Arc::new(Arrival::new(a.vertex(), a.waveform().to_vec()));
    drop(a);
    assert!(weak.upgrade().is_none(), "the comparison did not keep the source alive");
    let before = passage.continuation();
    match passage.deposit(&perception, &rebuilt) {
        Err(FluidError::Holon(HolonError::ConformanceFailed { what })) => {
            assert_eq!(what, "the comparison's source is no longer available")
        }
        other => panic!("expected the unavailable source, found {other:?}"),
    }
    assert!(passage.recompared(&perception, &rebuilt).is_err());
    assert_eq!(passage.continuation(), before);
}

/// **An arrival off the torus is refused with a typed error, not a panic**, by every operation that
/// reaches it, at the one admission seam and before anything is indexed, probed or changed.
#[test]
fn an_out_of_range_arrival_is_refused_with_a_typed_error() {
    let mut passage = one_branch(1);
    let (a, _) = jets(&passage);
    let vertices = passage.medium().torus().vertices();
    let off = Arc::new(Arrival::new(vertices, vec![integer(1), rat(-1, 2)]));
    let perception = passage.receive(&a).unwrap();
    let returned = passage.returned(&perception).unwrap();
    let second = passage.receive(&a).unwrap();
    let before = passage.continuation();
    let typed = |error: FluidError| {
        matches!(error, FluidError::Shape { what: "an arrival's vertex", expected, found } if expected == vertices && found == vertices)
    };
    assert!(typed(passage.receive(&off).unwrap_err()));
    assert!(typed(passage.recompared(&perception, &off).unwrap_err()));
    assert!(typed(passage.deposit(&perception, &off).unwrap_err()));
    assert!(typed(passage.finite_return(&perception, &returned, &second, &off).unwrap_err()));
    assert_eq!(passage.continuation(), before, "a refused operation changes nothing");
}
