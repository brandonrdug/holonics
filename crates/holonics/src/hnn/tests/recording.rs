//! A recording's matched pressure at a loaded source ring (`hnn::word::recording`, the LibriSpeech
//! record §9): the circulator's books close every tick, the recorded ring runs the standalone
//! `WavePort`'s trajectory exactly, across Words, and every mismatch is refused before any change.

use num_traits::{One, Zero};

use super::learning::chain;
use super::physics::{Declared, cycle};
use super::support::Medium;
use crate::hnn::HnnError;
use crate::hnn::constitution::Lattice;
use crate::hnn::field::{Current, Field};
use crate::hnn::propagation::Operands;
use crate::hnn::ring::ResonatorMaterial;
use crate::hnn::wave::{MatchedWave, WavePort};
use crate::hnn::word::{EndChange, Word};
use crate::ratio::{Rat, integer, rat};

/// The chain with an unpumped, linear, passive resonator declared at its first source ring.
fn recorded(field: &Field) -> (Declared, usize) {
    let source = field.sources()[0];
    let d = field.ring(source).period() as usize;
    let mut declared = Declared::of(field, Medium::encoding(field, 41));
    declared.resonators[source] = Some(
        ResonatorMaterial::of_parametron(
            &cycle(d, vec![Rat::one(); d], vec![integer(2); d]),
            &rat(1, 8),
            None,
        )
        .unwrap(),
    );
    (declared, source)
}

/// A pressure-only Word: opened at rest, with no source moment and no `Encoded` passage.
fn at_rest<'c>(field: &'c Field, declared: &Declared) -> Word<'c> {
    let storage = field
        .rings()
        .iter()
        .map(|ring| vec![Rat::zero(); ring.width()])
        .collect();
    Word::open_on(field, declared, &Current::at_rest(field), storage).unwrap()
}

/// The port lattices a recording is declared on: the Word's transients' lattice (or the exact law)
/// and the port's own `2^(−32)`, independent of the field's.
fn port_lattices(word: &Word<'_>) -> [Option<Lattice>; 2] {
    [word.operands().lattice().map(|lattice| lattice.transient()), Some(Lattice::new(32))]
}

/// The standalone port on the recorded ring's own operands and the declared port lattice.
fn standalone(word: &Word<'_>, ring: usize, coordinate: usize, lattice: Option<Lattice>) -> WavePort {
    let operands = word.operands().resonators()[ring].clone().unwrap();
    match lattice {
        Some(lattice) => WavePort::on_lattice(operands, coordinate, lattice).unwrap(),
        None => WavePort::at_rest(operands, coordinate).unwrap(),
    }
}

/// Exact amplitudes on the 16-bit PCM grain `2^(−15)`: a mechanical drive, not a sound.
fn pressures(ticks: usize) -> Vec<Rat> {
    (0..ticks as i64)
        .map(|n| rat((n * 7919 % 4001) - 2000, 1 << 15))
        .collect()
}

/// **The recorded ring is the standalone port, and the circulation closes every tick** (module
/// header): on the exact law and on the chain's lattice, each tick's ring state, remainders and
/// reflected wave are the `WavePort`'s, `W_ring_port` is the port's booked work, `W_boundary` is
/// `hY(‖a‖² − ‖e‖²)/4` in both balances, and both balances close.
#[test]
fn a_recorded_ring_runs_the_standalone_port_and_its_circulation_closes() {
    for field in [chain(), chain().with_exact_word()] {
      for at in 0..2 {
        let (declared, ring) = recorded(&field);
        let mut word = at_rest(&field, &declared);
        let port_lattice = port_lattices(&word)[at];
        word.admit_recording(ring, 0, port_lattice).unwrap();
        let mut port = standalone(&word, ring, 0, port_lattice);
        let operands = port.operands().clone();
        let wave =
            MatchedWave::new(operands.admittance().clone(), operands.hop().clone(), pressures(48))
                .unwrap();
        let mut receiving = port.receive(&wave).unwrap();
        let mut absorbed_any = false;
        for n in 0..wave.len() {
            let balance = word.receive_recorded(&wave, n).unwrap();
            let tick = receiving.next().unwrap().unwrap();
            assert!(balance.closes(), "{balance:?}");
            let field_balance = word.field_balances().last().unwrap();
            assert!(field_balance.closes(), "{field_balance:?}");
            assert!(field_balance.interconnection.is_zero());
            let circulated = word.recorded_ticks().last().unwrap();
            assert!(circulated.closes());
            assert_eq!(circulated.tick, n);
            assert_eq!(circulated.reflected, tick.reflected);
            assert_eq!(circulated.port, tick.boundary_work);
            assert_eq!(balance.boundary, circulated.work);
            assert_eq!(field_balance.boundary, circulated.work);
            absorbed_any |= circulated.absorbed.iter().any(|x| !x.is_zero());
            let resonance = word.resonances()[ring].as_ref().unwrap();
            assert_eq!(resonance.state, tick.step.state);
            assert_eq!(&resonance.remainders, tick.step.remainders());
        }
        // The field heard the ring and returned motion that the termination absorbed.
        assert!(absorbed_any);
        assert_eq!(word.recorded_ticks().len(), wave.len());
      }
    }
}

/// **A stream chunked into Words runs the one continuous law** (module header, "The continuation"):
/// the carry keeps the ring's state, rate and state remainders and clock, so every chunk boundary
/// leaves the recorded ring on the standalone port's trajectory.
#[test]
fn a_recording_continues_across_words_on_the_standalone_trajectory() {
    for field in [chain(), chain().with_exact_word()] {
      for at in 0..2 {
        let (declared, ring) = recorded(&field);
        let mut word = at_rest(&field, &declared);
        let port_lattice = port_lattices(&word)[at];
        word.admit_recording(ring, 0, port_lattice).unwrap();
        let mut port = standalone(&word, ring, 0, port_lattice);
        let operands = port.operands().clone();
        let wave =
            MatchedWave::new(operands.admittance().clone(), operands.hop().clone(), pressures(60))
                .unwrap();
        let mut receiving = port.receive(&wave).unwrap();
        let current = Current::at_rest(&field);
        let mut at_tick = 0;
        for chunk in [7usize, 1, 19, 33] {
            if at_tick > 0 {
                let carry = word.recording_carry().unwrap();
                assert_eq!(carry.ticks(), at_tick);
                let change = word.change().unwrap();
                let injection: Vec<Vec<Rat>> = change
                    .storage
                    .iter()
                    .map(|wave| vec![Rat::zero(); wave.len()])
                    .collect();
                let cut = Operands::at_cut(&field, &declared, &current).unwrap();
                word = Word::continuing_recorded(&field, cut, &change, &injection, &carry).unwrap();
            }
            for n in at_tick..at_tick + chunk {
                word.receive_recorded(&wave, n).unwrap();
                let tick = receiving.next().unwrap().unwrap();
                let resonance = word.resonances()[ring].as_ref().unwrap();
                assert_eq!(resonance.state, tick.step.state, "tick {n}");
                assert_eq!(&resonance.remainders, tick.step.remainders(), "tick {n}");
                assert_eq!(word.recorded_ticks().last().unwrap().tick, n);
                assert!(word.balances().last().unwrap().closes());
            }
            at_tick += chunk;
        }
        assert_eq!(at_tick, wave.len());
      }
    }
}

/// **Every mismatch is refused before any change** (module header): a recorded Word does not tick
/// without a pressure; an unmatched wave, a missing amplitude, a ring with no resonator or not a
/// source, a second recording and a recording after a crossing are refused; a continuation on another
/// clock or state is refused; and the loaded return the circulator disconnects is refused.
#[test]
fn a_recording_refuses_every_mismatch_before_any_change() {
    let field = chain();
    let (declared, ring) = recorded(&field);
    let mut word = at_rest(&field, &declared);
    assert!(word.admit_recording(ring + 1, 0, None).is_err());
    word.admit_recording(ring, 0, None).unwrap();
    assert!(word.admit_recording(ring, 0, None).is_err());
    let operands = word.operands().resonators()[ring].clone().unwrap();
    let wave =
        MatchedWave::new(operands.admittance().clone(), operands.hop().clone(), pressures(4)).unwrap();
    let unmatched =
        MatchedWave::new(operands.admittance() + integer(1), operands.hop().clone(), pressures(4))
            .unwrap();
    assert!(matches!(word.tick(), Err(HnnError::Unadmitted { .. })));
    assert!(matches!(word.receive_recorded(&unmatched, 0), Err(HnnError::Wave { .. })));
    assert!(matches!(word.receive_recorded(&wave, 4), Err(HnnError::Wave { .. })));
    assert!(word.balances().is_empty() && word.anchor(0, ring).is_none());
    word.receive_recorded(&wave, 0).unwrap();
    word.receive_recorded(&wave, 1).unwrap();
    assert_eq!(word.balances().len(), 2);
    // A tick after a pressure was consumed does not reuse it.
    assert!(matches!(word.tick(), Err(HnnError::Unadmitted { .. })));
    assert_eq!(word.balances().len(), 2);

    // A recording binds only before the first crossing.
    let mut late = at_rest(&field, &declared);
    late.run(1).unwrap();
    assert!(late.admit_recording(ring, 0, None).is_err());
    // A ring with no declared resonator.
    let plain = Declared::of(&field, Medium::encoding(&field, 41));
    assert!(at_rest(&field, &plain).admit_recording(ring, 0, None).is_err());

    // A continuation on another clock or state is refused.
    let carry = word.recording_carry().unwrap();
    let change = word.change().unwrap();
    let injection: Vec<Vec<Rat>> =
        change.storage.iter().map(|wave| vec![Rat::zero(); wave.len()]).collect();
    let current = Current::at_rest(&field);
    let cut = || Operands::at_cut(&field, &declared, &current).unwrap();
    let mut moved = change.clone();
    moved.resonators[ring] = Some([
        vec![Rat::zero(); operands.width()],
        vec![Rat::zero(); operands.width()],
    ]);
    assert!(Word::continuing_recorded(&field, cut(), &moved, &injection, &carry).is_err());
    let rest = EndChange::rest(&field, &cut());
    assert!(Word::continuing_recorded(&field, cut(), &rest, &injection, &carry).is_err());

    // The loaded return into the element output is disconnected by the circulator.
    let anchors = vec![vec![None; field.rings().len()]; 2];
    assert!(matches!(
        word.pull_back_joined(anchors),
        Err(HnnError::Unadmitted { .. })
    ));
}
