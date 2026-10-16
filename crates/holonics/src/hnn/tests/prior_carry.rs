//! The receiving prior carried beside its Gram and moved to the code's cell (the
//! [prior carry's design](../../../../../research/records/2026-10-04_THE_RECEIVING_PRIOR_IS_CARRIED_BESIDE_ITS_GRAM_AND_MOVES_TO_THE_CODES_CELL.md)
//! §6; Lean `HNN/PriorCarry`): the window's terms read through the map before its deposit, the
//! pair carried with no tape, the move to the Newton point's cell with its Gram, map, chart and
//! rebased pair, a sign inside `ln 2`'s enclosure holding `k`, the floor at `2^0`, a held prior
//! unchanged, and a saved state restoring across a move.

use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};

use super::learning::{chain_declaration, chain_reach};
use crate::hnn::HnnError;
use crate::hnn::constitution::{
    BudgetedCarry, ChartRule, Constitution, ContinuingState, Lattice, LinearLocus, LinearStep,
    LocatedPrior, Locus, NormalLaw, PriorHeld, Sample, prequential_terms,
};
use crate::hnn::field::Field;
use crate::hnn::port::Deposit;
use crate::hnn::tests::support::encoded;
use crate::ratio::linear::ExactRatMatrix;
use crate::ratio::{Rat, integer, rat};

/// The chain control with its receiver's prior declared `prior`.
fn chain_at(from: u32) -> Field {
    let mut declared = chain_declaration(1 << 16);
    declared.receivers[0].receiving_prior = from;
    Field::declare(declared.by_lattice_rule()).unwrap()
}

/// A receiving reading: weight one, feature `z`, and the descent covector `q − p̃` of the masses
/// `p̃` against the target class `target` on the class entries, its phase entries `phase`.
fn reading(feature: &[Rat], masses: &[Rat], target: usize, phase: &Rat) -> Sample {
    let covector = masses
        .iter()
        .enumerate()
        .flat_map(|(c, p)| {
            let q = if c == target { Rat::one() } else { Rat::zero() };
            [q - p, phase.clone()]
        })
        .collect();
    Sample {
        weight: Rat::one(),
        feature: feature.to_vec(),
        covector,
        masses: None,
    }
}

/// The window `t`'s receiving readings on a map of width `n` over `a` classes: dyadic features and
/// masses that turn with `t`.
fn window(t: usize, n: usize, a: usize) -> Vec<Sample> {
    (0..3)
        .map(|s| {
            let feature: Vec<Rat> = (0..n)
                .map(|j| rat(((t + 2 * s + 3 * j) % 5) as i64 - 2, 4))
                .collect();
            let lead = (t + s) % a;
            let masses: Vec<Rat> = (0..a)
                .map(|c| {
                    if c == lead {
                        rat(5, 8)
                    } else {
                        rat(3, 8 * (a as i64 - 1))
                    }
                })
                .collect();
            reading(&feature, &masses, (lead + 1 + s) % a, &rat(1, 16))
        })
        .collect()
}

/// One hand-built deposit of window `t` at the receiving map of ring `g` alone.
fn receiving_deposit(theta: &Constitution, g: usize, t: usize) -> Deposit {
    let map = theta.receiving_law(g).unwrap().map();
    let (rows, n) = (map.rows(), map.columns());
    Deposit::new(
        theta.commit(),
        vec![LinearStep {
            locus: LinearLocus::Receiving(g),
            samples: window(t, n, rows / 2),
        }],
        Vec::new(),
        vec![Locus::ReceivingMap(g)],
    )
    .with_reach(chain_reach())
}

/// `2^e` for a signed `e`.
fn power(e: i64) -> Rat {
    let p = BigInt::one() << e.unsigned_abs() as usize;
    if e >= 0 {
        Rat::from_integer(p)
    } else {
        Rat::new(BigInt::one(), p)
    }
}

/// A located run of `windows` hand-built receiving deposits on the chain from `2^from I`, with
/// each window's law before, its terms read independently at that law's map, and its prior read.
fn located_run(
    from: u32,
    windows: usize,
) -> Vec<(
    NormalLaw,
    (Rat, Rat),
    NormalLaw,
    crate::hnn::constitution::PriorMove,
)> {
    let field = chain_at(from);
    let mut theta = Constitution::initial(&field, 1 << 40).unwrap();
    (0..windows)
        .map(|t| {
            let deposit = receiving_deposit(&theta, 2, t);
            let before = theta.receiving_law(2).unwrap().clone();
            let terms = prequential_terms(&deposit.linear()[0].samples, before.map()).unwrap();
            let (next, reading) = theta.deposited(&deposit).unwrap();
            let [(locus, chart)] = reading.charts.as_slice() else {
                panic!("one chart reading, at the receiving map");
            };
            assert_eq!(*locus, Locus::ReceivingMap(2));
            let read = chart
                .prior
                .clone()
                .expect("a located prior is read at every deposit");
            theta = next;
            (before, terms, theta.receiving_law(2).unwrap().clone(), read)
        })
        .collect()
}

/// Each receiving proposal belongs to its predeposit map. A different ordinary successor
/// does not inherit that ray's scalar evidence; the current window alone selects the metric.
#[test]
fn each_receiving_window_selects_at_its_old_map_without_transporting_scalar_history() {
    use crate::hnn::constitution::receiving_window::ReceivingWindowRay;
    let run = located_run(6, 8);
    assert_eq!(run[0].1, (Rat::zero(), Rat::zero()));
    assert_eq!(run[0].3.held, Some(PriorHeld::NoCurvature));
    let mut moves = 0;
    for (t, (before, _terms, after, read)) in run.iter().enumerate() {
        assert_eq!(read.from, before.chart().scale());
        assert_eq!(read.to, after.chart().scale());
        let samples = window(t, before.map().columns(), before.map().rows() / 2);
        let ray = ReceivingWindowRay::read(&samples, before.map()).unwrap();
        let (j, _) = ray.member().unwrap();
        let j = j.min(i64::from(read.from));
        assert_eq!(i64::from(read.to), i64::from(read.from) - j);
        let (from, a0, a1, s) = after.located().unwrap().parts();
        assert_eq!(from, 6);
        assert!(
            a0.is_zero() && a1.is_zero() && s.is_zero(),
            "no scalar summary is relabeled as evidence at a changed map"
        );
        moves += usize::from(read.to != read.from);
    }
    assert!(moves >= 1, "current evidence still permits a prior move");
    // The old scalar rebase algebra remains valid for a genuinely fixed ray.
    let pair = LocatedPrior::from_parts(0, rat(3, 7), rat(-2, 5), rat(9, 4));
    assert_eq!(
        pair.rebased(&rat(1, 2)).rebased(&integer(8)),
        pair.rebased(&integer(4))
    );
}

/// **The founding member is an initial configuration, and the mount moves nothing** (§8): the
/// declared opening's receiving law is `2^k I` with its exact chart and a zero pair at `k`, and its
/// first window, read on the founding map `W₀ = 0`, adds no terms and holds `k` for want of
/// curvature, whatever `k` was declared.
#[test]
fn the_founding_carries_a_zero_pair_and_the_mount_moves_nothing() {
    for from in [0, 1, 6] {
        let theta = Constitution::initial(&chain_at(from), 1 << 40).unwrap();
        let law = theta.receiving_law(2).unwrap();
        assert_eq!(law.receiving_prior(), Some(from));
        let zero = Rat::zero();
        assert_eq!(law.located().unwrap().parts(), (from, &zero, &zero, &zero));
        assert_eq!(law.chart().scale(), from);
        assert_eq!(law.chart().certificate(), &Rat::zero());
        let unit = Rat::from_integer(BigInt::one() << from as usize);
        let gram = law.gram();
        let n = gram.rows();
        assert_eq!(gram, ExactRatMatrix::identity(n).unwrap().scaled(&unit));
        let (_, reading) = theta.deposited(&receiving_deposit(&theta, 2, 0)).unwrap();
        let [(_, chart)] = reading.charts.as_slice() else {
            panic!("one chart reading, at the receiving map");
        };
        let read = chart.prior.clone().unwrap();
        assert_eq!(
            (read.from, read.to, read.held),
            (from, from, Some(PriorHeld::NoCurvature))
        );
    }
}

/// A receiving law founded at `2^from I` on a 4 × 2 map, after one deposit (so its Gram has a
/// support), with the given pair, its chart rule and a budgeted carry for the move.
fn moving_law(from: u32, pair: (Rat, Rat, Rat)) -> (NormalLaw, ChartRule, BudgetedCarry) {
    let lattice = Lattice::new(4);
    let rule = ChartRule::new(lattice, 16);
    let map = ExactRatMatrix::shaped(
        4,
        2,
        vec![
            vec![rat(1, 2), rat(-1, 4)],
            vec![rat(1, 8), Rat::zero()],
            vec![rat(-3, 4), rat(1, 2)],
            vec![Rat::zero(), rat(1, 16)],
        ],
    )
    .unwrap();
    let law = NormalLaw::with_receiving_prior(map, from);
    let samples = window(1, 2, 2);
    let mut at = BudgetedCarry::new(lattice, 1);
    let (law, _) = law.deposited(&samples, &rat(1, 4), &rule, &mut at).unwrap();
    let (a0, a1, s) = pair;
    let law = law.with_located(Some(LocatedPrior::from_parts(from, a0, a1, s)));
    (law, rule, BudgetedCarry::new(lattice, 2))
}

/// The move's successor read against its law: the Gram's diagonal moved by exactly
/// `2^(k′) − 2^k` and nothing else, the map's value scaled with its carried remainder
/// (`W′ + r′ = x (W + r)`), the
/// chart at scale `k′` certified to its rule's target, and the pair rebased by `x`.
fn assert_moved(law: &NormalLaw, moved: &NormalLaw, to: u32, rule: &ChartRule) {
    let k = law.chart().scale();
    let x = power(i64::from(k) - i64::from(to));
    let shift = power(i64::from(to)) - power(i64::from(k));
    let (gram, moved_gram) = (law.gram(), moved.gram());
    for i in 0..gram.rows() {
        for j in 0..gram.columns() {
            let expected = if i == j {
                gram.get(i, j).unwrap() + &shift
            } else {
                gram.get(i, j).unwrap().clone()
            };
            assert_eq!(moved_gram.get(i, j).unwrap(), &expected);
        }
    }
    let (map, remainder) = (law.map(), law.map_remainder());
    assert!(
        remainder.entries().iter().any(|r| !r.is_zero()),
        "the fixture carries a remainder, so the move must scale it"
    );
    let (moved_map, moved_remainder) = (moved.map(), moved.map_remainder());
    for i in 0..map.rows() {
        for j in 0..map.columns() {
            assert_eq!(
                moved_map.get(i, j).unwrap() + moved_remainder.get(i, j).unwrap(),
                &x * (map.get(i, j).unwrap() + remainder.get(i, j).unwrap())
            );
        }
    }
    assert_eq!(moved.chart().scale(), to);
    assert!(moved.chart().certificate() <= &rule.target());
    assert_eq!(moved.located(), Some(&law.located().unwrap().rebased(&x)));
}

/// **The move** (§6, test 3): a pair whose Newton point `1 + a/V = 2` lies in the cell of
/// `x = 2` moves `k = 2` to `k′ = 1`, its Gram, map, chart and pair moved together, and the rebased
/// pair's Newton point lies in the unit's cell, so an immediate re-read holds (Lean
/// `HNN/PriorCarry.{newton_rebaseAt, rebase_into_cell}`). A pair whose code falls toward the zero
/// map (`V + a ≤ 0`) moves one member the other way, `k ↦ k + 1`, halving the map through its carry.
#[test]
fn the_prior_moves_to_the_newton_points_cell_with_its_gram_map_chart_and_pair() {
    let s = rat(5, 3);
    let (law, rule, mut at) = moving_law(2, (Rat::zero(), s.clone(), s));
    let (moved, read) = law.moved_prior(&rule, &mut at).unwrap().unwrap();
    assert_eq!((read.from, read.to, read.held), (2, 1, None));
    assert_eq!(read.certificate.as_ref(), Some(moved.chart().certificate()));
    assert_moved(&law, &moved, 1, &rule);
    assert_eq!(moved.located().unwrap().member(1).unwrap(), (0, None));
    let (law, rule, mut at) = moving_law(2, (integer(-10), Rat::zero(), Rat::one()));
    let (moved, read) = law.moved_prior(&rule, &mut at).unwrap().unwrap();
    assert_eq!((read.from, read.to, read.held), (2, 3, None));
    assert_moved(&law, &moved, 3, &rule);
}

/// **Where no member codes least, the prior rises until the carrier holds it** (record §7; Lean
/// `HNN/PriorMove.{rebaseAt_add, exit_down_iterate}`, #318): a pair with `V + a ≤ 0` moves one
/// member up, its rebase by `x = 1/2` keeps `V + a ≤ 0` (`V′ + a′ = x (V + a)`), so the next read
/// moves again;
/// the dynamically sized exact chart continues through the former fixed residual shift.
#[test]
fn where_no_member_codes_least_the_prior_crosses_the_old_fixed_carrier() {
    let pair = LocatedPrior::from_parts(5, integer(-10), Rat::zero(), Rat::one());
    assert_eq!(pair.member(5).unwrap(), (-1, None));
    let half = rat(1, 2);
    let mut climbed = pair.clone();
    for k in 5..12 {
        assert_eq!(climbed.member(k).unwrap(), (-1, None));
        climbed = climbed.rebased(&half);
    }
    assert_eq!(pair.member(125 - 1).unwrap(), (-1, None));
    assert_eq!(pair.member(125).unwrap(), (-1, None));
    let lattice = Lattice::new(4);
    let law = NormalLaw::with_receiving_prior(ExactRatMatrix::zero(4, 2).unwrap(), 125)
        .with_located(Some(LocatedPrior::from_parts(
            125,
            integer(-10),
            Rat::zero(),
            Rat::one(),
        )));
    let (held, read) = law
        .moved_prior(
            &ChartRule::new(lattice, 16),
            &mut BudgetedCarry::new(lattice, 1),
        )
        .unwrap()
        .unwrap();
    assert_ne!(held, law);
    assert_eq!((read.from, read.to, read.held), (125, 126, None));
    assert_eq!(held.chart().scale(), 126);
    assert!(read.certificate.is_some());
}

/// **A sign inside the enclosure holds `k`; no curvature holds `k`** (§6, test 5): with
/// `V + a = A₀ + ln 2` and `A₀` minus the midpoint of `ln 2`'s enclosure, the sign of `V + a` lies
/// inside it, so the law stands unmoved and its read says so, never rounded.
#[test]
fn a_sign_inside_ln_twos_enclosure_holds_the_prior() {
    let ln2 = crate::hnn::executed::ln_two().unwrap();
    let middle = (&ln2.lower + &ln2.upper) / integer(2);
    let (law, rule, mut at) = moving_law(2, (-middle, Rat::zero(), Rat::one()));
    let (moved, read) = law.moved_prior(&rule, &mut at).unwrap().unwrap();
    assert_eq!(
        (read.from, read.to, read.held),
        (2, 2, Some(PriorHeld::Undecided))
    );
    assert_eq!(moved, law);
    let (law, rule, mut at) = moving_law(2, (integer(3), integer(1), Rat::zero()));
    let (moved, read) = law.moved_prior(&rule, &mut at).unwrap().unwrap();
    assert_eq!(read.held, Some(PriorHeld::NoCurvature));
    assert_eq!(moved, law);
}

/// **The floor** (§6, test 6): a Newton point `1 + a/V = 100` locates the member `x = 2^6`,
/// below `2^0` from `k = 1`, so the prior moves to `k′ = 0` and the read says it was floored; at
/// `k = 0` it holds there.
#[test]
fn a_cell_below_the_unit_prior_moves_to_it() {
    let s = rat(7, 2);
    let (law, rule, mut at) = moving_law(1, (Rat::zero(), integer(99) * &s, s.clone()));
    let (moved, read) = law.moved_prior(&rule, &mut at).unwrap().unwrap();
    assert_eq!(
        (read.from, read.to, read.held),
        (1, 0, Some(PriorHeld::Floor))
    );
    assert_moved(&law, &moved, 0, &rule);
    let (law, rule, mut at) = moving_law(0, (Rat::zero(), integer(99) * &s, s));
    let (moved, read) = law.moved_prior(&rule, &mut at).unwrap().unwrap();
    assert_eq!(
        (read.from, read.to, read.held),
        (0, 0, Some(PriorHeld::Floor))
    );
    assert_eq!(moved, law);
}

/// **A saved state restores across a move** (§6, test 7; §4): the continuing state carries the
/// receiving law whole (its moved Gram, its chart at its scale, its remainders and its pair) and its
/// clock inside the check, its text reads back equal, the declared opening continued from it is the
/// moved constitution, and the next deposit from either is the same. The state is refused on an
/// opening founded at another member, whose material differs only in the declared founding.
#[test]
fn a_saved_state_restores_across_a_move() {
    let field = chain_at(6);
    let opening = Constitution::initial(&field, 1 << 40).unwrap();
    let mut theta = opening.clone();
    let mut moved = false;
    for t in 0..2 {
        let (next, reading) = theta.deposited(&receiving_deposit(&theta, 2, t)).unwrap();
        moved |= reading.charts.iter().any(|(_, chart)| {
            chart
                .prior
                .as_ref()
                .is_some_and(|read| read.to != read.from)
        });
        theta = next;
    }
    assert!(moved, "the second window moves the prior");
    assert_ne!(theta.receiving_law(2).unwrap().chart().scale(), 6);
    let state = theta.continuing_state(0).unwrap();
    let text = state.to_text();
    assert!(text.contains("\nlocated 6 "));
    let read = ContinuingState::from_text(&text).unwrap();
    assert_eq!(read, state);
    let restored = opening.clone().continued(&read).unwrap();
    assert_eq!(restored, theta);
    let (a, ra) = theta.deposited(&receiving_deposit(&theta, 2, 2)).unwrap();
    let (b, rb) = restored
        .deposited(&receiving_deposit(&restored, 2, 2))
        .unwrap();
    assert_eq!((a, ra), (b, rb));
    let other = Constitution::initial(&chain_at(5), 1 << 40).unwrap();
    assert!(matches!(
        other.continued(&read),
        Err(HnnError::ContinuingState { what }) if what.contains("another opening")
    ));
    // A chart's scale whose prior is not the Gram off its support is refused, even with its check
    // re-stamped over the changed bytes: the unmoved source law's Gram is `I`, so its scale is `0`.
    let line = text.find("\nchart ").unwrap() + 1;
    let end = line + text[line..].find('\n').unwrap();
    let mut words: Vec<&str> = text[line..end].split(' ').collect();
    let scale = format!("{}", words[3].parse::<u32>().unwrap() + 1);
    words[3] = &scale;
    let changed = format!("{}{}{}", &text[..line], words.join(" "), &text[end..]);
    let stamped = ContinuingState::stamped(&changed, &opening).unwrap();
    assert!(matches!(
        ContinuingState::from_text(&stamped),
        Err(HnnError::ContinuingState { what }) if what.contains("scale")
    ));
}

/// **A located chain exposed window by window through the reference port** at `reception`, from
/// its declared opening over `cells`: the published deposits, every read of the prior (each at the
/// receiving map), and the resident's last receiving law.
fn exposed(
    field: &Field,
    cells: &[usize],
    reception: crate::hnn::reference::Reception,
) -> (u64, Vec<crate::hnn::constitution::PriorMove>, NormalLaw) {
    use crate::hnn::field::Current;
    use crate::hnn::port::{ExecutionPort, Handle};
    use crate::hnn::reference::Reference;

    let reference = Reference::campaign_one().with_reception(reception);
    let mut resident = reference.mount(field, &Current::at_rest(field)).unwrap();
    let phases = resident.admitted()[0].clone();
    let family = resident.admitted().to_vec();
    let (moment, _) = reference
        .ingest(&mut resident, None, &encoded(&field, &[]))
        .unwrap();
    let (mut deposits, mut reads) = (0u64, Vec::new());
    for span in cells.chunks(phases.aperture()) {
        if span.len() == phases.aperture() {
            let (pending, _) = reference.refine(&mut resident, &moment, &phases).unwrap();
            let (staged, _) = reference
                .compare(&mut resident, pending, &encoded(&field, span))
                .unwrap();
            if resident.stopped().is_some() {
                reference
                    .discard(&mut resident, Handle::Staged(staged))
                    .unwrap();
            } else {
                let returned = reference.deposit(&mut resident, staged).unwrap();
                let reading = returned
                    .deposit
                    .into_present()
                    .expect("a published deposit");
                deposits += 1;
                for (locus, chart) in &reading.charts {
                    let Some(prior) = &chart.prior else {
                        assert_ne!(
                            *locus,
                            Locus::ReceivingMap(2),
                            "a stepped map reads its pair"
                        );
                        continue;
                    };
                    assert_eq!(*locus, Locus::ReceivingMap(2));
                    reads.push(prior.clone());
                }
            }
        }
        let mut fed = 0;
        while fed < span.len() {
            let (_, ingested) = reference
                .ingest(&mut resident, Some(&moment), &encoded(&field, &span[fed..]))
                .unwrap();
            let ingested = ingested.forward.into_present().expect("the ingest returns");
            fed += ingested.cells;
            if ingested.carry_out {
                reference.close_aeon(&mut resident, &family).unwrap();
            }
        }
    }
    let law = resident.constitution().receiving_law(2).unwrap().clone();
    (deposits, reads, law)
}

/// The chain located from `2^6`, at its capacity, its rings placed as `place` declares.
fn located_chain(place: impl Fn(&mut crate::hnn::field::RingDeclaration)) -> Field {
    let declared = |population: u64| {
        let mut declaration = super::learning::chain_two_declaration(population);
        declaration.receivers[0].receiving_prior = 6;
        declaration.rings.iter_mut().for_each(&place);
        Field::declare(declaration.by_lattice_rule()).unwrap()
    };
    declared(declared(1 << 20).capacity().n_star() as u64)
}

/// **The located prior on the port** (§6, the exposure): the chain at its capacity with its
/// receiver's prior located from `2^6`, exposed window by window through the reference port at the
/// production reception (the carry). Every deposit whose covector reached the receiving map reads
/// the pair once there (a deposit that stepped only the source port, or nothing, reads none: its
/// terms never reached the map), and the exposure moves `k` off its founding; the last receiving
/// law still says where its prior was founded.
#[test]
fn an_exposed_located_chain_reads_its_pair_where_the_map_is_stepped_and_moves_its_prior() {
    use super::support::Draw;

    let field = located_chain(|_| {});
    let mut draw = Draw::new(7);
    let cells: Vec<usize> = (0..field.population()).map(|_| draw.below(2)).collect();
    let reception = crate::hnn::reference::Reference::campaign_one().reception();
    let (deposits, reads, last) = exposed(&field, &cells, reception);
    let moves: Vec<_> = reads.iter().filter(|read| read.to != read.from).collect();
    println!(
        "{deposits} deposits, {} pair reads, moves {moves:?}",
        reads.len()
    );
    assert!(!reads.is_empty() && reads.len() as u64 <= deposits);
    assert!(!moves.is_empty(), "the exposure moves the located prior");
    assert_eq!(last.receiving_prior(), Some(6));
    assert_eq!(last.chart().scale(), moves.last().unwrap().to);
}

/// **At rest a map that never leaves zero locates nothing** (§3, step 1), on the two-class chain
/// (`super::learning::chain_two_declaration`, its rings placed on the quarter turns) and its cut
/// (the periodic source with one draw in eight, seed 3, read on its two classes). At rest the
/// deposits' moves of the receiving map stay below its lattice's grain at the prior `2^6` (each is
/// carried as the map's remainder), so the map in force reads zero at every window: the code along
/// `φ W` is the same at every member, `S = 0`, and every read holds `k` for want of curvature. That
/// is the law, not a stall: no member is distinguishable by the readings.
///
/// [agent-inferred, October 5; THE_MACHINE guard 9] Restated. Until October 5 the test also
/// asserted that the same cut moves the prior under the production reception, on the folded chain
/// (four classes read on a period-2 source ring through `c mod 2`): a fact of that fixture's
/// magnitudes, not a law. On the fold-free fixtures it does not separate: on the two-class chain the
/// carried motion does not take the map off zero either (19 reads under the carry, none moved), and
/// on the period-4 chain the map leaves zero at rest. The conditional law is what the test holds;
/// the card's moved prior is read on its own chain
/// (`holonics_cuda::hnn::port_tests::the_card_port_returns_the_reference_across_a_moved_receiving_prior`).
#[test]
fn at_rest_a_map_that_never_leaves_zero_holds_its_prior() {
    use super::support::Draw;
    use crate::hnn::field::FieldDeclaration;
    use crate::hnn::reference::Reception;

    let field = located_chain(|ring| {
        let period = ring.period;
        ring.placements = (0..period)
            .map(|node| FieldDeclaration::quarter_turn(node, period))
            .collect();
    });
    let mut draw = Draw::new(3);
    let cells: Vec<usize> = (0..field.population() as usize)
        .map(|k| {
            if draw.below(8) == 0 {
                draw.below(2)
            } else {
                [0, 1, 2, 1][k % 4] % 2
            }
        })
        .collect();
    let (_, at_rest, rest_law) = exposed(&field, &cells, Reception::Rest);
    assert!(!at_rest.is_empty());
    assert!(
        at_rest
            .iter()
            .all(|read| (read.from, read.to, read.held) == (6, 6, Some(PriorHeld::NoCurvature)))
    );
    assert!(rest_law.map().entries().iter().all(Zero::is_zero));
}

/// A zero executed map reads no scale information, even when its historical pair still points
/// toward zero. Its sub-lattice carry is preserved for subsequent normal-law accumulation.
#[test]
fn zero_read_windows_do_not_replay_historical_prior_shrinkage() {
    let (mut law, rule, _) = moving_law(2, (integer(-10), Rat::zero(), Rat::one()));
    let lattice = Lattice::new(4);
    // Reach the exact state encountered by the MNIST pilot: published zero, retained remainder.
    for clock in 1..16 {
        if law.map().entries().iter().all(Zero::is_zero) {
            break;
        }
        law = law
            .moved_prior(&rule, &mut BudgetedCarry::new(lattice, clock))
            .unwrap()
            .unwrap()
            .0;
    }
    assert!(law.map().entries().iter().all(Zero::is_zero));
    assert!(law.map_remainder().entries().iter().any(|x| !x.is_zero()));
    let samples = window(2, 2, 2);
    let terms = prequential_terms(&samples, law.map()).unwrap();
    assert_eq!(terms, (Rat::zero(), Rat::zero()));
    let original = law.clone();
    for clock in 16..48 {
        let (next, read) = law
            .prior_after_window(&terms, &rule, &mut BudgetedCarry::new(lattice, clock))
            .unwrap()
            .unwrap();
        assert_eq!(read.held, Some(PriorHeld::NoNewEvidence));
        assert_eq!(read.from, read.to);
        assert_eq!(
            next, original,
            "map, Gram, chart, historical pair and every carry remain exact"
        );
        law = next;
    }
}

#[test]
fn nonzero_contemporary_evidence_still_moves_the_historical_prior() {
    let (law, rule, mut at) = moving_law(2, (integer(-10), Rat::zero(), Rat::one()));
    let (held, read) = law
        .clone()
        .prior_after_window(&(Rat::zero(), Rat::zero()), &rule, &mut at)
        .unwrap()
        .unwrap();
    assert_eq!(held, law);
    assert_eq!(read.held, Some(PriorHeld::NoNewEvidence));
    let terms = prequential_terms(&window(2, 2, 2), held.map()).unwrap();
    assert!(!terms.1.is_zero());
    let (moved, read) = held
        .prior_after_window(&terms, &rule, &mut at)
        .unwrap()
        .unwrap();
    assert_ne!(read.from, read.to);
    assert_ne!(moved.prior_scale(), law.prior_scale());
}

#[test]
fn zero_prequential_window_does_not_suppress_ordinary_receiving_learning() {
    let run = located_run(1, 1);
    let (before, terms, after, prior) = &run[0];
    assert_eq!(terms, &(Rat::zero(), Rat::zero()));
    assert_eq!(prior.held, Some(PriorHeld::NoCurvature));
    assert_ne!(before.gram(), after.gram());
    assert_ne!(before.map(), after.map());
    assert_ne!(before.phase_statistics(), after.phase_statistics());
}

#[test]
fn nonzero_alignment_with_zero_curvature_is_still_new_prior_evidence() {
    let (law, rule, mut at) = moving_law(2, (integer(-10), Rat::zero(), Rat::one()));
    let sample = reading(
        &[Rat::one(), Rat::zero()],
        &[Rat::one(), Rat::zero()],
        1,
        &Rat::zero(),
    );
    let terms = prequential_terms(&[sample], law.map()).unwrap();
    assert!(!terms.0.is_zero());
    assert!(terms.1.is_zero());
    let (_, read) = law
        .prior_after_window(&terms, &rule, &mut at)
        .unwrap()
        .unwrap();
    assert_ne!(read.held, Some(PriorHeld::NoNewEvidence));
    assert_ne!(read.from, read.to);
}

#[test]
fn zero_current_window_preserves_alignment_only_history_with_explicit_reason() {
    let (law, rule, mut at) = moving_law(2, (integer(-1), Rat::zero(), Rat::zero()));
    let (held, read) = law
        .clone()
        .prior_after_window(&(Rat::zero(), Rat::zero()), &rule, &mut at)
        .unwrap()
        .unwrap();
    assert_eq!(held, law);
    assert_eq!(read.held, Some(PriorHeld::NoNewEvidence));
}

#[test]
fn receiving_rebase_conserves_map_gram_carries_and_recertifies_without_an_observation() {
    use std::collections::BTreeSet;
    let field = chain_at(1);
    let initial = Constitution::initial(&field, 1 << 40).unwrap();
    let (theta, _) = initial
        .deposited(&receiving_deposit(&initial, 2, 0))
        .unwrap();
    let locus = Locus::ReceivingMap(2);
    let retained = BTreeSet::from([locus]);
    assert_eq!(theta.rebased(locus, 0, &retained).unwrap(), theta);
    let old = theta.receiving_law(2).unwrap();
    let exponent = theta.lattice(locus).unwrap().exponent();
    let remainder = old.map_remainder();
    assert!(remainder.entries().iter().any(|x| !x.is_zero()));
    let mut levels = 1;
    while remainder
        .entries()
        .iter()
        .all(|x| Lattice::new(exponent + levels).div_rem(x).0.is_zero())
    {
        levels += 1;
    }
    let stale = receiving_deposit(&theta, 2, 1);
    let next = theta.rebased(locus, levels, &retained).unwrap();
    let new = next.receiving_law(2).unwrap();
    assert_eq!(next.clock(locus), theta.clock(locus));
    assert_eq!(next.commit(), theta.commit() + 1);
    assert_eq!(
        next.lattice(locus).unwrap().exponent(),
        theta.lattice(locus).unwrap().exponent() + levels
    );
    assert_eq!(old.prior_scale(), new.prior_scale());
    assert_eq!(old.located(), new.located());
    assert_eq!(old.phase_statistics(), new.phase_statistics());
    for ((a, b), (ar, br)) in old.map().entries().iter().zip(new.map().entries()).zip(
        old.map_remainder()
            .entries()
            .iter()
            .zip(new.map_remainder().entries()),
    ) {
        assert_eq!(a + ar, b + br);
    }
    for ((a, b), (ar, br)) in old.gram().entries().iter().zip(new.gram().entries()).zip(
        old.gram_remainder()
            .entries()
            .iter()
            .zip(new.gram_remainder().entries()),
    ) {
        assert_eq!(a + ar, b + br);
    }
    assert!(new.chart().certificate() <= &next.chart_rule(locus).unwrap().target());
    assert!(next.on_lattice());
    assert_ne!(
        old.map(),
        new.map(),
        "the retained remainder actually becomes executed material"
    );
    assert!(matches!(
        next.deposited(&stale),
        Err(HnnError::StaleDeposit { .. })
    ));
    let (continued, _) = next.deposited(&receiving_deposit(&next, 2, 1)).unwrap();
    assert_eq!(continued.clock(locus), next.clock(locus) + 1);
    assert_eq!(
        continued.lattice(locus).unwrap(),
        next.lattice(locus).unwrap()
    );
    let changed = old
        .map()
        .entries()
        .iter()
        .zip(new.map().entries())
        .position(|(a, b)| a != b)
        .unwrap();
    let column = changed % old.map().columns();
    let mut basis = vec![Rat::zero(); old.map().columns()];
    basis[column] = Rat::one();
    let feature = field.ring(2).rotate(&basis, &BigInt::from(-3));
    let rotated = field.ring(2).rotate(&feature, &BigInt::from(3));
    assert_eq!(rotated, basis);
    assert_ne!(
        old.map().apply(&rotated).unwrap(),
        new.map().apply(&rotated).unwrap()
    );
    // Exact output change and its row-sum bound on an actual test feature; not a claim that
    // publishing the carry leaves the formerly quantized receiver output unchanged.
    let feature = vec![rat(3, 7); old.map().columns()];
    for row in 0..old.map().rows() {
        let delta: Vec<Rat> = old
            .map()
            .row(row)
            .unwrap()
            .iter()
            .zip(new.map().row(row).unwrap())
            .map(|(a, b)| b - a)
            .collect();
        let effect: Rat = delta.iter().zip(&feature).map(|(d, z)| d * z).sum();
        let bound: Rat = delta
            .iter()
            .map(|d| if d < &Rat::zero() { -d } else { d.clone() })
            .sum::<Rat>()
            * rat(3, 7);
        assert!(effect >= -&bound && effect <= bound);
    }
}

/// Both operand blocks learn through one full comparison and survive a cold save.
#[test]
fn arrival_context_receiving_deposit_is_dyadically_covariant_and_restores() {
    use crate::hnn::constitution::ReceivingLayout;
    use crate::hnn::field::ConstitutionRead;
    let field = chain_at(1);
    let mut opening = Constitution::initial(&field, 1 << 40).unwrap();
    let width = opening.receiving_map(2).unwrap().columns();
    opening.bind_arrival_context_receiving(2).unwrap();
    assert_eq!(
        opening.receiving_layout(2),
        Some(ReceivingLayout::ArrivalContext {
            source_width: width
        })
    );
    assert!(opening.receiving_law(2).is_none());
    let classes = opening.receiving_map(2).unwrap().rows() / 2;
    let masses = vec![rat(1, classes as i64); classes];
    let sample = |source_scale: Rat, context_scale: Rat| {
        let feature = (0..2 * width)
            .map(|j| {
                if j < width {
                    &source_scale * rat((j % 3 + 1) as i64, 16)
                } else {
                    &context_scale * rat((j % 2 + 1) as i64, 64)
                }
            })
            .collect::<Vec<_>>();
        let mut sample = reading(&feature, &masses, 0, &rat(1, 16));
        // A categorical target has a phase covector only on its observed class.
        for class in 1..classes {
            sample.covector[2 * class + 1] = Rat::zero();
        }
        sample.masses = Some(masses.clone());
        sample
    };
    let update = |theta: &Constitution, sample: Sample| {
        let deposit = Deposit::new(
            theta.commit(),
            vec![LinearStep {
                locus: LinearLocus::Receiving(2),
                samples: vec![sample],
            }],
            Vec::new(),
            vec![Locus::ReceivingMap(2)],
        )
        .with_reach(chain_reach());
        theta.deposited(&deposit).unwrap()
    };
    let a = sample(integer(1), integer(1));
    let b = sample(integer(8), rat(1, 4));
    let (next, reading_a) = update(&opening, a.clone());
    let (scaled, reading_b) = update(&opening, b.clone());
    assert_eq!(reading_a.charts.len(), 2);
    assert_eq!(reading_b.charts.len(), 2);
    assert_eq!(
        next.receiving_map(2).unwrap().apply(&a.feature).unwrap(),
        scaled.receiving_map(2).unwrap().apply(&b.feature).unwrap()
    );
    for (left, right) in next
        .receiving_blocks(2)
        .unwrap()
        .iter()
        .zip(scaled.receiving_blocks(2).unwrap())
    {
        assert_eq!(left.law(), right.law());
        assert!(left.law().map().entries().iter().any(|x| !x.is_zero()));
    }
    let state = next.continuing_state(0).unwrap();
    let text = state.to_text();
    assert!(
        next.receiving_phase_statistics(2)
            .unwrap()
            .cells()
            .is_positive()
    );
    // A known synthetic old-chart fixture has a valid checksum; the semantic
    // version check must still refuse it. This is not migration of user history.
    let untagged = text.replace("receiving-chart passage-relative-read-and-target-v1\n", "");
    let old_chart = ContinuingState::stamped(&untagged, &opening).unwrap();
    assert!(matches!(
        ContinuingState::from_text(&old_chart),
        Err(HnnError::ContinuingState {
            what: "the receiving read and target phase chart (requires passage-relative-read-and-target-v1)"
        })
    ));
    let saved = ContinuingState::from_text(&text).unwrap();
    let restored = opening.clone().continued(&saved).unwrap();
    assert_eq!(restored, next);
    assert!(
        Constitution::initial(&field, 1 << 40)
            .unwrap()
            .continued(&saved)
            .is_err()
    );
    let (continued, read_a) = update(&next, a.clone());
    let (cold, read_b) = update(&restored, a);
    assert_eq!(continued, cold);
    assert_eq!(read_a, read_b);
    // The single-anchor medium certificate cannot certify a second response path.
    // Until the paired gain owner is integrated, refuse shared-material learning explicitly.
    let source = next.source_law(0).unwrap().map();
    let mixed = Deposit::new(
        next.commit(),
        vec![
            LinearStep {
                locus: LinearLocus::Receiving(2),
                samples: vec![b],
            },
            LinearStep {
                locus: LinearLocus::SourcePort(0),
                samples: vec![Sample {
                    weight: integer(1),
                    feature: vec![integer(1); source.columns()],
                    covector: vec![integer(1); source.rows()],
                    masses: None,
                }],
            },
        ],
        Vec::new(),
        vec![Locus::ReceivingMap(2), Locus::SourcePort(0)],
    )
    .with_reach(chain_reach());
    let staged = next
        .staged_comparison_candidate(&mixed, &next.held(), 0)
        .unwrap();
    assert_eq!(staged.producing(), &next);
    assert!(
        staged
            .reading()
            .steps
            .iter()
            .any(|(locus, _)| *locus == Locus::SourcePort(0))
    );
    assert!(
        staged
            .admit(
                &crate::ratio::algebraic::ExactInterval::point(integer(1)),
                &crate::ratio::algebraic::ExactInterval::point(integer(1)),
            )
            .is_none()
    );
    assert!(matches!(
        next.deposited(&mixed),
        Err(HnnError::Unadmitted {
            reason: "paired receiving shared-material steps require the joined source/context propagation gain certificate"
        })
    ));
}

#[test]
fn staged_comparison_candidate_requires_strict_finite_admission() {
    use crate::ratio::algebraic::ExactInterval;
    let field = chain_at(1);
    let opening = Constitution::initial(&field, 1 << 40).unwrap();
    let original = opening.clone();
    let deposit = receiving_deposit(&opening, 2, 0);
    let held = opening.held();
    let candidate = opening
        .staged_comparison_candidate(&deposit, &held, 0)
        .unwrap();
    assert_eq!(candidate.producing(), &opening);
    let changes = candidate.changes();
    assert!(!changes.full_material_unchanged);
    assert_eq!(changes.published_operand_loci, vec![Locus::ReceivingMap(2)]);
    assert!(changes.tree_rings.is_empty());
    assert!(changes.population_rings.is_empty());
    assert_eq!(changes.carry_entries_before, opening.carried_remainders().len());
    assert_eq!(changes.carry_entries_after, candidate.material().carried_remainders().len());
    assert_eq!(opening, original);
    assert_ne!(candidate.material(), &opening);
    let identical = ExactInterval::point(integer(2));
    assert!(candidate.admit(&identical, &identical).is_none());
    let candidate = opening
        .staged_comparison_candidate(&deposit, &held, 0)
        .unwrap();
    let expected = candidate.material().clone();
    let reading = candidate.reading().clone();
    // This unit test checks only the private numerical admission boundary.
    // The frozen comparison owner must supply the actual producing scores.
    let accepted = candidate
        .admit(&identical, &ExactInterval::point(integer(1)))
        .unwrap();
    assert_eq!(accepted, (expected, reading));
    let coarse = opening
        .staged_comparison_candidate(&deposit, &held, 0)
        .unwrap();
    let finer = opening
        .staged_comparison_candidate(&deposit, &held, 1)
        .unwrap();
    for ((_, a), (_, b)) in coarse.reading().steps.iter().zip(&finer.reading().steps) {
        assert_eq!(a.step.exponent - 1, b.step.exponent);
    }
    assert_eq!(opening, original);
}
