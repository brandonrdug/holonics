//! Focused consumer of the native comparison/contact return, reusing the existing tick field
//! and an uncoupled direct sum of its Floquet node material. No authored factor covector enters.
use crate::hnn::tests::support::encoded;
use super::*;
use crate::ratio::rat;
use crate::hnn::ring::{PumpDeclaration, PumpStep, ResonatorMaterial};
use crate::hnn::word::continuation::ContactCut;
use crate::holon::parametron::Carrier as ParametronCarrier;
use std::sync::Arc;
use crate::hnn::tests::learning;
use crate::hnn::tests::support;
// Existing tick-law field (support::small_field) and the direct sum of Floquet node materials
// (tests/floquet.rs::node). Period two is the smallest admitted ring. The contact meets one node;
// the two uncoupled pumped complex modes remove the cycle fixture's internal mixing.
fn boundary() -> Field {
    support::small_field(&[2, 2], vec![support::contact(0, 1, 1, 0)], 1)
}
fn resonant(field: &Field, theta: Constitution) -> Constitution {
    let width = field.ring(0).width();
    let identity = ExactRatMatrix::identity(width).unwrap();
    let pump = PumpDeclaration::new(
        rat(1, 16), ParametronCarrier::new(Rat::one(), Rat::zero()).unwrap(), PumpStep::Half,
    ).unwrap();
    theta.with_ring_resonator(field, 0, ResonatorMaterial::new(
        identity.clone(), identity, ExactRatMatrix::zero(width, width).unwrap(), Some(pump),
    ).unwrap()).unwrap()
}

// This finite control's channel grain is derived from its actual coarse comparison receipt.
// At unit 2^-6 and certified step 2^-6, the largest exact released factor displacement is
// 979302663067977851/11028940175733273133056; the lattice control's is 23937/268435456.
// Both lie strictly between 2^-14 and 2^-13, so seven rebase levels (unit 2^-13) sufficed while
// the storage family stepped alone. Since the reached C/K/D return (127cd1612) the joint
// certificate steps the three forms together and halves the storage step: the lattice control's
// largest storage displacement is half of the one above (23937/2^29 up to the h′ shift; the
// v116 receipt's C stayed in its cell while K and D moved), strictly between 2^-15 and 2^-14.
// Eight levels are therefore the least whose half-unit is below the response: unit 2^-14. The
// rule is unchanged: the least grain whose half-unit is below the actual response. No caller step,
// covector, target, certificate or pump changes, and the re-base is lossless
// (`BudgetedCarry::rebase`). Rebase publishes a new native commit before the actual comparison is
// recomputed.
fn resolved(field: &Field) -> Constitution {
    let every = crate::hnn::retention::loci(field).into_iter().collect();
    resonant(field, learning::generic(field, 81))
        .rebased(Locus::Channel(0), 8, &every).unwrap()
}

fn contact_comparison(
    field: &Field, theta: &Constitution, current: &Current,
    source: &Arc<SourceMoment>, charts: &mut Charts,
) -> (ContactCut, Deposit) {
    let started = std::time::Instant::now();
    let phases = learning::phases(field, theta, current);
    let mut word = Word::open_source(field, theta, current, source.clone(), charts).unwrap();
    word.run(phases.last_epoch() + 1).unwrap();
    eprintln!("unit forward elapsed_ms={}", started.elapsed().as_millis());
    let targets: Vec<_> = (0..phases.aperture()).map(|i| (i+1)%field.alphabet()).collect();
    let blind = word.contact_faces(0).unwrap();
    let (ratio, returned) = word.compare_contacts(
        0, &encoded(&field, &targets), &vec![true; targets.len()],
    ).unwrap();
    assert_eq!(ratio.faces(), &blind);
    assert_eq!(ratio.stations().len(), targets.len());
    let back = returned.pullback.present().unwrap();
    assert!(back.transits[0].iter().any(|tick| tick.solved.iter().any(|x| !x.is_zero())));
    let cut = returned.forward.into_present().unwrap();
    let deposit = returned.deposit.into_present().unwrap();
    assert_eq!(deposit.factors().len(), 3);
    eprintln!("unit comparison-deposit-binding elapsed_ms={}", started.elapsed().as_millis());
    (cut, deposit)
}

#[test]
fn exact_bound_comparison_storage_return_continues_one_actual_pump() {
    native_storage_continuation(true);
}

#[test]
fn lattice_bound_material_return_reports_unresolved_next_contact_response() {
    native_storage_continuation(false);
}

fn native_storage_continuation(exact: bool) {
    let started = std::time::Instant::now();
    {
        let field = if exact {
            boundary().with_exact_word()
        } else {
            boundary()
        };
        let theta = resolved(&field);
        let (current, source) = learning::moment(&field, 82, 9);
        let source = Arc::new(source);
        let mut charts = Charts::new();
        let (cut, deposit) = contact_comparison(&field, &theta, &current, &source, &mut charts);
        let change = cut.change().clone();
        let next_tick = cut.next_tick();
        let before_operands = if exact {
            Operands::exact_at_cut(&field, &theta, &current).unwrap()
        } else {
            Operands::at_cut_charted(&field, &theta, &current, &mut charts).unwrap()
        };
        let nothing: Vec<_> = change
            .storage
            .iter()
            .map(|s| vec![Rat::zero(); s.len()])
            .collect();
        let mut predecessor =
            Word::continuing(&field, before_operands, &change, &nothing, next_tick).unwrap();
        eprintln!("native storage before deposit elapsed_ms={}", started.elapsed().as_millis());
        let (successor, returned) = cut
            .continue_deposited(&field, &current, &source, &deposit, &mut charts)
            .unwrap();
        eprintln!("native storage continued-open elapsed_ms={}", started.elapsed().as_millis());
        assert_eq!(successor.commit(), theta.commit() + 1);
        let material = returned.deposit.present().unwrap();
        eprintln!("native material step={} stepped={} vanished={:?} unit={} statistic={} released={:?} carried={:?}",
            material.family_step(Locus::Channel(0), crate::hnn::constitution::Family::Factor(0)),
            material.stepped, material.vanished, theta.lattice(Locus::Channel(0)).unwrap().unit(),
            successor.contact_scales(0)[0], material.released, successor.carried_remainders());
        assert!(material.stepped > 0);
        let receipt = returned.receipt;
        assert_eq!(receipt.material.len(), 3);
        let movement = receipt.material.iter().find(|m|
            m.family == crate::hnn::constitution::Family::Factor(0)).unwrap();
        assert_eq!(movement.contact, 0);
        assert_eq!(movement.linear.add(&movement.quadratic).unwrap(), movement.form);
        assert_eq!(movement.factor, successor.contact_storage(0)
            .subtract(theta.contact_storage(0)).unwrap());
        assert_eq!(
            &receipt.committed - &receipt.before,
            receipt.deposition_work
        );
        assert!(!receipt.deposition_work.is_zero());
        assert_eq!(
            &receipt.opening - &receipt.committed,
            receipt.opening_difference
        );
        let mut next = returned.forward.into_present().unwrap();
        // The deposit holds each contact's canonical state `(u, π = C w)`: the opened rate, with
        // what its split left in the opening remainder, solves `C′ w′ = C w`; the displacement,
        // the waves and the storage open as the cut left them.
        let opened = next.change().unwrap();
        assert_eq!(opened.storage, change.storage);
        assert_eq!(opened.arrivals, change.arrivals);
        for (a, (state, held)) in change.states.iter().zip(&opened.states).enumerate() {
            let (storage, moved) = (
                predecessor.operands().contacts()[a].forms().0,
                next.operands().contacts()[a].forms().0,
            );
            let [displacement, rate] = &next.state_remainders()[a];
            assert!(displacement.iter().all(Rat::is_zero));
            assert_eq!(held[0], state[0]);
            let rate = crate::ratio::linear::vector::add(&held[1], rate);
            assert_eq!(moved.apply(&rate).unwrap(), storage.apply(&state[1]).unwrap());
            if exact {
                assert_ne!(held[1], state[1], "the deposit moved the contact's mass");
            }
        }
        assert_eq!(next.opened_at(), next_tick);
        assert_eq!(next.clock().ticks(), BigUint::from(next_tick));
        for (ring, state) in change.resonators.iter().enumerate() {
            if ring == 0 {
                assert!(state.is_some());
                assert_eq!(&next.resonances()[ring].as_ref().unwrap().state, state.as_ref().unwrap());
            } else {
                assert!(state.is_none());
                assert!(next.resonances()[ring].is_none());
            }
        }
        next.run(1).unwrap();
        predecessor.run(1).unwrap();
        eprintln!("native storage next tick elapsed_ms={}", started.elapsed().as_millis());
        assert_eq!(next.recorded().unwrap()[0].states, opened.states);
        assert_eq!(next.recorded().unwrap()[0].arrivals, change.arrivals);
        assert!(next.field_balances().unwrap()[0].closes());
        assert!(
            next.resonances()
                .iter()
                .flatten()
                .all(|r| r.steps.whole().unwrap()[0].closes())
        );
        if exact {
            assert_ne!(next.change().unwrap().states[0], predecessor.change().unwrap().states[0]);
        } else {
            // The material changes, but its next contact point has the same representative at
            // this declared word/chart grain. Read the chart and split terms and released
            // remainders explicitly; do not assert a resolved coordinate response here.
            assert_eq!(next.change().unwrap().states[0], predecessor.change().unwrap().states[0]);
            eprintln!("native unresolved next response transient_unit={} successor_transit_chart={} predecessor_transit_chart={} successor_transit_split={} predecessor_transit_split={} successor_remainders={:?} predecessor_remainders={:?}",
                field.word_lattice().unwrap().transient().unit(),
                next.field_balances().unwrap()[0].transit_chart, predecessor.field_balances().unwrap()[0].transit_chart,
                next.field_balances().unwrap()[0].transit_split, predecessor.field_balances().unwrap()[0].transit_split,
                next.released().unwrap().remainders, predecessor.released().unwrap().remainders);
        }
        eprintln!("native returned work={} opening_difference={} next_tick={} reached={:?} next={:?} predecessor_next={:?} field_balance_closes={}",
            receipt.deposition_work, receipt.opening_difference, next_tick,
            change.states[0], next.change().unwrap().states[0],
            predecessor.change().unwrap().states[0], next.field_balances().unwrap()[0].closes());
        if !exact {
            assert!(next.operands().contacts()[0].chart().is_some());
        }
    }
}

#[test]
fn native_contact_return_refuses_another_source_and_stale_deposit_without_cache_writes() {
    let field = boundary().with_exact_word();
    let theta = resolved(&field);
    let (current, source) = learning::moment(&field, 82, 9);
    let source = Arc::new(source);
    let mut charts = Charts::new();
    let (cut, deposit) = contact_comparison(&field, &theta, &current, &source, &mut charts);
    let before = charts.clone();
    let wrong = Arc::new((*source).clone());
    assert!(
        cut.continue_deposited(&field, &current, &wrong, &deposit, &mut charts)
            .is_err()
    );
    assert_eq!(charts, before);
    let (cut, deposit) = contact_comparison(&field, &theta, &current, &source, &mut charts);
    // The same steps computed on the next commit's material (G14: a deposit's commit is its
    // producing material's), so it is not this cut's actual return.
    let (successor, _) = theta.deposited(&deposit).unwrap();
    assert_eq!(successor.commit(), theta.commit() + 1);
    let stale = Deposit::new(
        &successor,
        vec![],
        deposit.factors().to_vec(),
        deposit.loci().to_vec(),
    )
    .with_reach(deposit.reach().unwrap().clone());
    let before = charts.clone();
    assert!(matches!(
        cut.continue_deposited(&field, &current, &source, &stale, &mut charts),
        Err(HnnError::Shape { what: "the deposited contact covector is this cut's actual comparison return", .. })
    ));
    assert_eq!(charts, before);
}

// [derivation] **At held momentum a contact deposit is felt through the motion itself, and the
// lattice word opens the held momentum in the rate's remainder.** The deposit holds the contact's
// canonical state `(u, π = C w)`, so the successor opens at `C′ w′ = C w`. The reached C/K/D return
// moves the three forms together, so the transit's right side `h(α_g − α_h) + 2C w − hKu` moves by
// `−hΔK u` alone and `m′ − m = (G/2h)(2ΔC + hΔD + (h²/2)ΔK)`: under the exact solve, with the
// midpoint rate `ω = (G/2h)ζ`, `w⁺ = 2ω − w` the predecessor's next rate and `u + ½hω` its midpoint
// displacement, `m′(ζ′ − ζ) = −ΔC(w + w⁺) − hΔD ω − hΔK(u + ½hω)`, the storage response joined by
// the stiffness and dissipation terms whose pulls `compose_contact` reads. Summed, the midpoint
// rates are the displacement's travel. On the lattice the successor's opening rate is the split of
// `w + δ`, `C′δ = −ΔC w`: while the representatives agree the solve reads them alone, so the
// per-tick response is the 2026-10-02 identity `ΔC(ŵ − ŵ⁺)` with the same stiffness and dissipation
// terms, the solve remainders differ by the accumulated image difference, and the rate remainders
// by the opening's `δ` plus the accumulated rate-image difference. Record
// `research/records/2026-10-02_A_STORAGE_DEPOSIT_IS_FELT_ONLY_THROUGH_THE_RATE_S_JUMP_AND_THE_WORD_HOLDS_IT_BELOW_ONE_UNIT.md`
// §9; Lean `HNN/StorageResolution` (§1–§4 at one rate), the held-momentum statements in #62.
#[test]
fn storage_deposit_at_held_momentum_is_felt_through_the_motion() {
    storage_response(true, 1);
    storage_response(false, 4096);
}

fn storage_response(exact: bool, ticks: usize) {
    use crate::ratio::linear::vector::{add, sub};
    let started = std::time::Instant::now();
    let two = Rat::from_integer(2.into());
    let scale = |c: &Rat, v: &[Rat]| v.iter().map(|x| c * x).collect::<Vec<_>>();
    let field = if exact { boundary().with_exact_word() } else { boundary() };
    let theta = resolved(&field);
    let (current, source) = learning::moment(&field, 82, 9);
    let source = Arc::new(source);
    let mut charts = Charts::new();
    let (cut, deposit) = contact_comparison(&field, &theta, &current, &source, &mut charts);
    let change = cut.change().clone();
    let next_tick = cut.next_tick();
    let before_operands = if exact {
        Operands::exact_at_cut(&field, &theta, &current).unwrap()
    } else {
        Operands::at_cut_charted(&field, &theta, &current, &mut charts).unwrap()
    };
    let nothing: Vec<_> = change.storage.iter().map(|s| vec![Rat::zero(); s.len()]).collect();
    let mut predecessor =
        Word::continuing(&field, before_operands, &change, &nothing, next_tick).unwrap();
    let (_, returned) = cut
        .continue_deposited(&field, &current, &source, &deposit, &mut charts)
        .unwrap();
    let mut successor = returned.forward.into_present().unwrap();
    let (before, after) = (&predecessor.operands().contacts()[0], &successor.operands().contacts()[0]);
    let h = predecessor.operands().step().clone();
    assert_eq!(&h, successor.operands().step());
    let g = before.conductance().clone();
    assert_eq!(&g, after.conductance());
    let storage = before.forms().0.clone();
    let delta = after.forms().0.subtract(&storage).unwrap();
    let delta_k = after.forms().1.subtract(before.forms().1).unwrap();
    let delta_d = after.forms().2.subtract(before.forms().2).unwrap();
    let operator = after.operator().clone();
    let inverse = operator.inverse().unwrap();
    let unit = if exact { Rat::zero() } else { field.word_lattice().unwrap().transient().unit() };
    eprintln!("storage response exact={exact} h={h} G={g} G/h={} unit={unit} dC={:?} dK={:?} dD={:?} m'={:?}",
        &g / &h, delta.to_rows(), delta_k.to_rows(), delta_d.to_rows(), operator.to_rows());
    // The stiffness and dissipation terms of one tick's response at its midpoint rate `ω` and
    // midpoint displacement `u + ½hω`: `hΔD ω + hΔK(u + ½hω)`.
    let joined = |omega: &[Rat], displacement: &[Rat]| {
        let midpoint = add(displacement, &scale(&(&h / &two), omega));
        add(&scale(&h, &delta_d.apply(omega).unwrap()), &scale(&h, &delta_k.apply(&midpoint).unwrap()))
    };
    assert_eq!(predecessor.solve_remainders(), successor.solve_remainders());
    // The opening holds the momentum: `C′(ŵ′ + ρ′) = C w`, and the jump `δ = ŵ′ + ρ′ − w`.
    let rate0 = predecessor.change().unwrap().states[0][1].clone();
    let opened = successor.change().unwrap().states[0][1].clone();
    let opening_remainder = successor.state_remainders()[0][1].clone();
    assert!(predecessor.state_remainders()[0][1].iter().all(Rat::is_zero));
    let held = add(&opened, &opening_remainder);
    assert_eq!(after.forms().0.apply(&held).unwrap(), storage.apply(&rate0).unwrap());
    let jump = sub(&held, &rate0);
    assert!(jump.iter().any(|x| !x.is_zero()), "the deposit moved the contact's mass");
    eprintln!("storage opening exact={exact} w={rate0:?} jump={jump:?} representative_moved={} remainder={opening_remainder:?}",
        opened != rate0);
    let (mut accumulated, mut material, mut rate_images, mut parted) = (
        vec![Rat::zero(); rate0.len()], vec![Rat::zero(); rate0.len()],
        vec![Rat::zero(); rate0.len()], None,
    );
    for tick in 0..ticks {
        let (pc, sc) = (predecessor.change().unwrap(), successor.change().unwrap());
        if !exact && pc != sc {
            parted = Some(tick);
            break;
        }
        assert_eq!(pc.states[0][0], sc.states[0][0], "one displacement");
        let r_before = predecessor.solve_remainders()[0].clone();
        let r_after = successor.solve_remainders()[0].clone();
        predecessor.run(1).unwrap();
        successor.run(1).unwrap();
        let (p, s) = (predecessor.recorded().unwrap().last().unwrap(), successor.recorded().unwrap().last().unwrap());
        let rate = &p.states[0][1];
        // ζ = ζ̂ + r_(t+1) − r_t, ζ̂ = (2h/G) ω.
        let image = |omega: &[Rat], r0: &[Rat], r1: &[Rat]| {
            add(&scale(&(&(&h * &two) / &g), omega), &sub(r1, r0))
        };
        let zeta = image(&p.rates[0], &r_before, &predecessor.solve_remainders()[0]);
        let zeta_after = image(&s.rates[0], &r_after, &successor.solve_remainders()[0]);
        let difference = sub(&zeta_after, &zeta);
        accumulated = add(&accumulated, &difference);
        // The predecessor's midpoint rate `ω = (G/2h)ζ`, at the tick's opening displacement.
        let omega = scale(&(&g / &(&two * &h)), &zeta);
        let terms = joined(&omega, &p.states[0][0]);
        if exact {
            // At held momentum the right side moves by `−hΔK u` alone; the deposit acts on the motion.
            let motion = scale(&(&g / &h), &zeta);
            assert_eq!(
                operator.apply(&difference).unwrap(),
                scale(&-Rat::one(), &add(&delta.apply(&motion).unwrap(), &terms)),
                "m'(ζ' − ζ) = −ΔC(w + w⁺) − hΔD ω − hΔK(u + ½hω) under the exact solve at held momentum"
            );
            eprintln!("storage tick={} w={rate:?} w'={:?} difference={difference:?} motion={motion:?} joined={terms:?}",
                tick + 1, s.states[0][1]);
            continue;
        }
        // On the lattice the solve reads the representatives alone: the 2026-10-02 response, joined
        // by the stiffness and dissipation terms.
        let jump = sub(&scale(&two, rate), &scale(&(&g / &h), &zeta));
        let response = sub(&delta.apply(&jump).unwrap(), &terms);
        material = add(&material, &inverse.apply(&response).unwrap());
        rate_images = add(&rate_images, &scale(&two, &sub(&s.rates[0], &p.rates[0])));
        let (pc, sc) = (predecessor.change().unwrap(), successor.change().unwrap());
        let equal = pc == sc;
        if equal {
            let remainders =
                sub(&successor.solve_remainders()[0], &predecessor.solve_remainders()[0]);
            assert_eq!(remainders, accumulated, "equal representatives carry the image difference");
            let rates = sub(&successor.state_remainders()[0][1], &predecessor.state_remainders()[0][1]);
            assert_eq!(rates, add(&opening_remainder, &rate_images),
                "the rate remainders carry the opening's held momentum and the rate images");
        }
        if tick < 4 || (tick + 1).is_power_of_two() || !equal {
            eprintln!("storage tick={} w={:?} accumulated={:?} material={:?} chart={:?} equal={} elapsed_ms={}",
                tick + 1, rate, accumulated, material, sub(&accumulated, &material), equal,
                started.elapsed().as_millis());
        }
        if !equal {
            parted = Some(tick + 1);
            break;
        }
    }
    eprintln!("storage response exact={exact} parted={parted:?} rate_excursion={:?} travel={:?}",
        sub(&rate0, &predecessor.change().unwrap().states[0][1]),
        sub(&predecessor.change().unwrap().states[0][0], &change.states[0][0]));
}

// [proved-derived] At an opening receiving map `R = 0` (`Constitution::initial`) the face is the
// tree's and every covector the comparison sends into the passage is `Rᵀ g = 0`: no adjoint solve
// moves, and the contact storage's pull `Σ 2 r̄ (w − ω)ᵀ` is zero, while the face's own covector
// `g` and the feature `f` that `R`'s step reads are not (Lean
// `HNN/ReceivingReach.{zero_map_reads_nothing, storage_covector_dual}`). The first comparison on
// an opening constitution can move `R` alone; `C` is reached from the second on.
#[test]
fn a_zero_receiving_map_returns_no_covector_to_the_contact() {
    let field = boundary().with_exact_word();
    let theta = resolved(&field);
    let ring = field.receivers()[0].ring;
    let map = theta.receiving_map(ring).unwrap();
    let zero = ExactRatMatrix::zero(map.rows(), map.columns()).unwrap();
    let theta = theta.with_ports(ring, None, None, Some(zero)).unwrap();
    let (current, source) = learning::moment(&field, 82, 9);
    let source = Arc::new(source);
    let mut charts = Charts::new();
    let phases = learning::phases(&field, &theta, &current);
    let mut word = Word::open_source(&field, &theta, &current, source, &mut charts).unwrap();
    word.run(phases.last_epoch() + 1).unwrap();
    let targets: Vec<_> = (0..phases.aperture()).map(|i| (i + 1) % field.alphabet()).collect();
    let (_, returned) = word.compare_contacts(
        0, &encoded(&field, &targets), &vec![true; targets.len()],
    ).unwrap();
    let back = returned.pullback.present().unwrap();
    // The face's covector and the feature it pairs with are present: `R`'s step has its samples.
    assert!(back.reads.iter().any(|(f, _)| f.iter().any(|x| !x.is_zero())));
    assert!(back.reads.iter().any(|(_, g)| g.iter().any(|x| !x.is_zero())));
    // Nothing enters the passage: every adjoint solve and every opening covector is zero.
    assert!(back.transits.iter().flatten().all(|tick| tick.solved.iter().all(Rat::is_zero)));
    assert!(back.opening.iter().flatten().all(Rat::is_zero));
    // So the contact storage's pull is zero.
    let deposit = returned.deposit.present().unwrap();
    assert_eq!(deposit.factors().len(), 3);
    for step in deposit.factors() {
        let (FactorGradient::Storage { gradient, .. }
            | FactorGradient::Stiffness { gradient, .. }
            | FactorGradient::Dissipation { gradient, .. }) = &step.gradient else {
            panic!("the contact return composes C/K/D alone");
        };
        assert!(gradient.entries().iter().all(Rat::is_zero));
    }
}

// Two contacts meet at ring 1. This is a causal/material regression, not a generated answer
// task, a population sample or an acceptance criterion for useful artifacts.
#[test]
fn reached_contact_storage_reacts_together_and_reenters_on_actual_support() {
    let field = support::small_field(
        &[2, 2, 2], vec![support::contact(0, 1, 1, 0), support::contact(1, 2, 1, 0)], 2,
    ).with_exact_word();
    let theta = resolved(&field);
    let (current, source) = learning::moment(&field, 82, 9);
    let source = Arc::new(source);
    let mut charts = Charts::new();
    let phases = learning::phases(&field, &theta, &current);
    let mut word = Word::open_source(&field, &theta, &current, source.clone(), &mut charts).unwrap();
    word.run(phases.junction_steps()).unwrap();
    let blind = word.contact_faces(0).unwrap();
    eprintln!("native coupled blind current_lift={:?} periods={:?} hop_clock={:?} change={:?} faces={blind:?}",
        current.lift(), field.rings().iter().map(|ring| ring.period()).collect::<Vec<_>>(),
        word.clock(), word.change().unwrap());
    let targets = encoded(&field, &[1]);
    let (ratio, returned) = word.compare_contacts(0, &targets, &[true]).unwrap();
    assert_eq!(ratio.faces(), &blind);
    let deposit = returned.deposit.into_present().unwrap();
    assert_eq!(deposit.loci(), vec![Locus::Channel(0), Locus::Channel(1)]);
    assert_eq!(deposit.factors().len(), 6);
    let cut = returned.forward.into_present().unwrap();
    let reached = cut.change().clone();
    let tick = cut.next_tick();
    let mut predecessor = cut.continue_free(&field, &current, &source).unwrap();
    let (successor, returned) = cut.continue_deposited(
        &field, &current, &source, &deposit, &mut charts,
    ).unwrap();
    assert_eq!(returned.receipt.material.len(), 6);
    let reading = returned.deposit.present().unwrap();
    assert!(reading.stepped > 0);
    // [definition; the library endgame record §6, L1] Both contacts react together, below the
    // contact lattice's unit: every certified family's move is smaller than one lattice coordinate.
    // Measured before the refinement (b47ce6ed9): contact 0 carried
    // 97132042929219927060527/200719543408750753126117539840000 against its unit 1/16384, contact 1
    // 546336630934628431198391/11592121841198414735553331200000 against 1/64, so at that grain a
    // coordinate would land only after the order of 10^5 like deposits, and a carried remainder moves
    // no motion meanwhile: frozen in practice. On this exact word the deposit re-bases each frozen
    // channel within its commit by the least levels at which its largest carried move takes a
    // coordinate (`Constitution::refined_below_grain`), losslessly, and certifies the refined
    // successor as it certifies the deposit. Both contacts refine and land. Contact 1's rank-one
    // stiffness grows on the predecessor's null direction, which the uniform bound refuses for every
    // state (the endgame record's frozen point F9); it is certified on the displacement the commit
    // actually holds (`certify_held_growth`).
    use crate::hnn::constitution::{Carrier, Family};
    // F9 (the endgame record's frozen point; Lean `Holon/Deposition.held_committed_energy_bound`):
    // contact 1's stiffness Gram is rank one, and its landed move grows it on the predecessor's null
    // direction, so no uniform `ε` certifies `K′ ⪯ (1 + ε) K`. The commit holds contact 1's
    // displacement `u` exactly, and `uᵀ K u > 0`, so the growth is certified on the held state.
    {
        use crate::hnn::constitution::certify_storage_growth;
        let gram = |factor: &ExactRatMatrix| factor.multiply(&factor.transpose().unwrap()).unwrap();
        let (before, after) = (gram(theta.contact_stiffness(1)), gram(successor.contact_stiffness(1)));
        assert!(before.rank().unwrap() < before.rows(), "contact 1's stiffness Gram is rank deficient");
        assert_eq!(certify_storage_growth(&[before.clone()], &[after.clone()]).unwrap(), None,
            "no uniform ε certifies contact 1's stiffness growth");
        let u = &reached.states[1][0];
        let energy = |form: &ExactRatMatrix| -> Rat {
            u.iter().zip(form.apply(u).unwrap()).map(|(a, b)| a * &b).sum()
        };
        let (was, now) = (energy(&before), energy(&after));
        assert!(was > Rat::zero(), "the held displacement stores energy in contact 1's stiffness");
        eprintln!("F9 contact 1 held displacement {u:?}: energy before {was}, after {now}, ratio {}",
            &now / &was);
        assert_eq!(reading.held_certified, vec![Locus::Channel(1)], "contact 1 is certified on its held state");
    }
    assert_eq!(reading.refined.iter().map(|r| r.locus).collect::<Vec<_>>(),
        vec![Locus::Channel(0), Locus::Channel(1)], "both channels refine");
    for refinement in &reading.refined {
        eprintln!("L1-refine reading {:?}: families {:?}, levels {}, largest {}, withheld {:?}, landed {}",
            refinement.locus, refinement.families, refinement.levels, refinement.largest,
            refinement.withheld, refinement.landed.len());
    }
    for refinement in &reading.refined {
        assert_eq!(refinement.families, (0..3).map(Family::Factor).collect::<Vec<_>>(),
            "every factor family moves below the deposit's grain");
        if refinement.withheld.is_some() {
            let Locus::Channel(contact) = refinement.locus else { unreachable!() };
            let gram = |factor: &ExactRatMatrix| factor.multiply(&factor.transpose().unwrap()).unwrap();
            let (storage, stiffness) = (gram(theta.contact_storage(contact)), gram(theta.contact_stiffness(contact)));
            eprintln!("L1-refine withheld contact {contact}: storage Gram {:?}; stiffness Gram {:?}",
                storage.entries(), stiffness.entries());
            // F9: the withheld channel's stiffness Gram is rank deficient, so a landed move that turns
            // its range grows it on the predecessor's null direction.
            assert_eq!(refinement.withheld, Some(crate::hnn::constitution::RefinementWithheld::UncertifiedStorage));
            assert!(stiffness.rank().unwrap() < stiffness.rows(), "the withheld stiffness form is rank deficient");
            assert_eq!(storage.rank().unwrap(), storage.rows(), "its storage form is full rank");
            assert!(refinement.landed.is_empty());
            assert_eq!(successor.lattice(refinement.locus).unwrap(), theta.lattice(refinement.locus).unwrap(),
                "a withheld channel keeps its grain");
            for family in &refinement.families {
                assert!(reading.vanished.contains(&(refinement.locus, *family)));
            }
            continue;
        }
        for family in &refinement.families {
            let landed = refinement.landed.iter().any(|(carrier, ..)| *carrier == Carrier::Factor(match family {
                Family::Factor(k) => *k, _ => unreachable!() }));
            assert_eq!(reading.vanished.contains(&(refinement.locus, *family)), !landed,
                "a family vanishes exactly when nothing of it landed at the refined grain");
        }
        let Locus::Channel(contact) = refinement.locus else { unreachable!() };
        let coarse = theta.lattice(refinement.locus).unwrap();
        assert_eq!(refinement.lattice.exponent(), coarse.exponent() + refinement.levels);
        let finer = refinement.lattice.unit();
        assert!(&finer * rat(1, 2) < refinement.largest, "the largest carried move takes a coordinate");
        assert!(finer < coarse.unit() && finer >= refinement.largest,
            "the levels are the least that land it: one level fewer leaves it below the half-unit");
        assert!(!refinement.landed.is_empty(), "contact {contact}'s largest carried move takes a coordinate");
        // Each factor moves by exactly what it landed, and a factor that landed nothing is unchanged.
        let factor = |theta: &Constitution, k: usize| -> ExactRatMatrix { match k {
            0 => theta.contact_storage(contact).clone(),
            1 => theta.contact_stiffness(contact).clone(),
            _ => theta.contact_dissipation(contact).clone(),
        } };
        for k in 0..3 {
            let (after, before) = (factor(&successor, k), factor(&theta, k));
            for (entry, (a, b)) in after.entries().iter().zip(before.entries()).enumerate() {
                let took = refinement.landed.iter()
                    .find(|(carrier, e, _)| *carrier == Carrier::Factor(k) && *e == entry)
                    .map(|(.., t)| t.clone()).unwrap_or_else(Rat::zero);
                assert_eq!(a - b, took, "factor {k} entry {entry} moves by exactly what it landed");
            }
        }
        for (locus, carrier, _, r) in successor.carried_remainders().iter() {
            if *locus == refinement.locus && matches!(carrier, Carrier::Factor(_)) {
                assert!(r.abs() <= &finer * rat(1, 2), "what stays carried lies below the finer half-unit");
            }
        }
        eprintln!("L1-refine contact {contact}: levels {} from 2^-{} to 2^-{}; largest carried move {}; landed {:?}",
            refinement.levels, coarse.exponent(), refinement.lattice.exponent(), refinement.largest,
            refinement.landed);
    }
    assert!(returned.receipt.material.iter().any(|movement| movement.form.entries().iter().any(|x| !x.is_zero())),
        "the reached material reacts");
    for movement in &returned.receipt.material {
        eprintln!("L1-refine applied: contact {} family {:?} form {:?}", movement.contact, movement.family,
            movement.form.entries());
    }
    assert_eq!(&returned.receipt.committed - &returned.receipt.before,
        returned.receipt.deposition_work);
    let mut next = returned.forward.into_present().unwrap();
    let opened = next.change().unwrap();
    assert_eq!(opened.storage, reached.storage);
    assert_eq!(opened.arrivals, reached.arrivals);
    assert_eq!(next.opened_at(), tick);
    for contact in 0..2 {
        let before_factor = theta.contact_storage(contact);
        let before = before_factor.multiply(&before_factor.transpose().unwrap()).unwrap();
        let after = next.operands().contacts()[contact].forms().0;
        assert_eq!(after.apply(&opened.states[contact][1]).unwrap(),
            before.apply(&reached.states[contact][1]).unwrap());
        assert_eq!(opened.states[contact][0], reached.states[contact][0]);
        let movement = returned.receipt.material.iter().find(|m|
            m.contact == contact && m.family == crate::hnn::constitution::Family::Factor(0)).unwrap();
        assert_eq!(movement.form, after.subtract(&before).unwrap());
        assert_eq!(movement.linear.add(&movement.quadratic).unwrap(), movement.form);
    }
    let support = opened.support(&field);
    assert!(support.contains(&2), "actual reached motion opens at the receiving ring");
    let phases = learning::phases(&field, &successor, &current);
    next.run(phases.junction_steps()).unwrap();
    assert!(next.field_balances().unwrap().iter().all(|balance| balance.closes()));
    let reentry = next.contact_faces(0).unwrap();
    eprintln!("native coupled blind={blind:?} applied={:?} work={} held_growth={:?} reentry={reentry:?} opened_at={tick}",
        returned.receipt.material, returned.receipt.deposition_work, returned.receipt.held_momentum_growth);
    // [definition; agent-inferred, October 11] The later consequence on the same comparison family.
    // The free continuation (`ContactCut::continue_free`) opens from the same reached change at the
    // same tick on the producing constitution, runs the same junction steps and meets the same
    // declared comparison (receiver 0, the same targets and mask, the same field and receiving grain):
    // the published material is the only difference between the two readings.
    predecessor.run(phases.junction_steps()).unwrap();
    assert!(predecessor.field_balances().unwrap().iter().all(|balance| balance.closes()));
    let unmoved = predecessor.contact_faces(0).unwrap();
    assert_ne!(next.change().unwrap().states, predecessor.change().unwrap().states,
        "the landed storage changes the later contact motion");
    let (before_ratio, _) = predecessor.compare_contacts(0, &targets, &[true]).unwrap();
    eprintln!("L1-refine later faces: after {reentry:?}; predecessor {unmoved:?}; faces differ {}",
        reentry != unmoved);
    let (after_ratio, returned) = next.compare_contacts(0, &targets, &[true]).unwrap();
    eprintln!("L1-refine later comparison: after {after_ratio:?}; predecessor {before_ratio:?}; differ {}",
        after_ratio != before_ratio);
    let back = returned.pullback.present().unwrap();
    let cut = returned.forward.present().unwrap();
    assert_eq!(cut.opening_support(), support);
    let opened = crate::hnn::retention::Diamond::opened(&field, &phases, &support);
    let rest = crate::hnn::retention::Diamond::of(&field, &phases);
    assert_eq!(opened.reach(2), Some(0));
    assert_eq!(rest.reach(2), Some(2));
    // The carried early slip contributes to the statistic; a source-only diamond omits it.
    let energy = |diamond: &crate::hnn::retention::Diamond| -> Rat {
        back.transits[1].iter().filter(|t| diamond.channel_window(&field, 1, t.tick))
            .map(|t| t.rate.iter().zip(&t.midpoint).map(|(w, omega)| {
                let slip = w - omega;
                &slip * &slip
            }).sum::<Rat>()).sum()
    };
    let deposit = returned.deposit.present().unwrap();
    let storage = deposit.factors().iter().find(|step|
        matches!(step.gradient, FactorGradient::Storage { contact: 1, .. })).unwrap();
    assert_eq!(storage.energy, energy(&opened));
    assert!(energy(&opened) > energy(&rest));
    assert_ne!(after_ratio, before_ratio,
        "the same declared comparison reads the landed material at the receiver");
}

#[test]
fn an_uncompared_contact_read_changes_no_material_statistic() {
    let field = boundary().with_exact_word();
    let theta = resolved(&field);
    let (current, source) = learning::moment(&field, 82, 9);
    let source = Arc::new(source);
    let mut charts = Charts::new();
    let phases = learning::phases(&field, &theta, &current);
    let mut word = Word::open_source(&field, &theta, &current, source.clone(), &mut charts).unwrap();
    word.run(phases.junction_steps()).unwrap();
    let blind = word.contact_faces(0).unwrap();
    let (ratio, returned) = word.compare_contacts(0, &encoded(&field, &[1]), &[false]).unwrap();
    assert_eq!(ratio.faces(), &blind);
    assert!(ratio.stations().is_empty());
    assert!(returned.pullback.present().unwrap().transits.iter().flatten()
        .all(|tick| tick.solved.iter().all(Rat::is_zero)));
    let deposit = returned.deposit.into_present().unwrap();
    assert!(deposit.factors().is_empty());
    assert!(deposit.reach().unwrap().stations.is_empty());
    let cut = returned.forward.into_present().unwrap();
    let (successor, returned) = cut.continue_deposited(
        &field, &current, &source, &deposit, &mut charts,
    ).unwrap();
    assert_eq!(successor.contact_storage(0), theta.contact_storage(0));
    assert_eq!(successor.contact_scales(0), theta.contact_scales(0));
    assert_eq!(returned.deposit.present().unwrap().stepped, 0);
    assert!(returned.receipt.material.is_empty());
    assert!(returned.receipt.deposition_work.is_zero());
}

#[test]
fn contact_constraint_partition_keeps_blind_free_faces() {
    let field = learning::chain().with_exact_word();
    let theta = learning::generic(&field, 81);
    let (current, source) = learning::moment(&field, 82, 9);
    let source = Arc::new(source);
    let mut charts = Charts::new();
    let phases = learning::phases(&field, &theta, &current);
    assert_eq!(phases.aperture(), 2);
    let mut word = Word::open_source(&field, &theta, &current, source, &mut charts).unwrap();
    word.run(phases.junction_steps()).unwrap();
    let blind = word.contact_faces(0).unwrap();
    let (ratio, returned) = word.compare_contacts(
        0, &encoded(&field, &[1, 2]), &[true, false],
    ).unwrap();
    assert_eq!(ratio.faces(), &blind);
    assert_eq!(ratio.stations(), &[0]);
    assert_eq!(ratio.covector().unwrap().logits()[1], vec![Rat::zero(); 2 * field.alphabet()]);
    assert_eq!(returned.deposit.present().unwrap().reach().unwrap().stations,
        vec![phases.first_epoch() as u64]);
    assert_eq!(ratio.faces().faces.len(), 2);
}
