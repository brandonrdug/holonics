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
            let field_balance = word.field_balances().unwrap().last().unwrap();
            assert!(field_balance.closes(), "{field_balance:?}");
            assert!(field_balance.interconnection.is_zero());
            let circulated = word.recorded_ticks().unwrap().last().unwrap();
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
        assert_eq!(word.recorded_ticks().unwrap().len(), wave.len());
      }
    }
}

/// **A stream chunked into Words runs the one continuous law** (module header, "The continuation"):
/// the carry keeps the ring's state, rate and state remainders and clock, so every chunk boundary
/// leaves the recorded ring on the standalone port's trajectory, and each Word's release read closes the
/// recorded ring's aggregate balance from the restored state's opening energy, on a port lattice that is
/// not the field's.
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
                // The release read's aggregate balance of the recorded ring closes at every chunk,
                // its opening energy the restored port state's (Codex's review, 14df71fe).
                let released = word.released().unwrap();
                assert!(released.resonators.iter().all(|r| r.closes()), "{:?}", released.resonators);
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
                assert_eq!(word.recorded_ticks().unwrap().last().unwrap().tick, n);
                assert!(word.balances().unwrap().last().unwrap().closes());
            }
            at_tick += chunk;
        }
        assert_eq!(at_tick, wave.len());
        let released = word.released().unwrap();
        assert!(released.resonators.iter().all(|r| r.closes()), "{:?}", released.resonators);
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
    assert!(word.balances().unwrap().is_empty() && word.anchor(0, ring).is_none());
    word.receive_recorded(&wave, 0).unwrap();
    word.receive_recorded(&wave, 1).unwrap();
    assert_eq!(word.balances().unwrap().len(), 2);
    // A tick after a pressure was consumed does not reuse it.
    assert!(matches!(word.tick(), Err(HnnError::Unadmitted { .. })));
    assert_eq!(word.balances().unwrap().len(), 2);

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

// -------------------------------------------------------------------------------------------
// the boundary-driven pending producer (layer 2)

use crate::hnn::constitution::Constitution;
use crate::hnn::port::{ExecutionPort, Handle, PendingId};
use crate::hnn::BoundCarrier;
use crate::hnn::receiving::ReceivingPhases;
use crate::hnn::reference::{Reception, RecordingDeclaration, Reference, Resident};
use crate::hnn::wave::{ModalReader, PhysicalCarrier, PhysicalReceiving};
use crate::hnn::word::Absorption;

/// A resident of the chain whose first source ring carries the unpumped resonator, under a reception
/// that carries its motion, with the receiver's phases and a matched wave of `ticks` pressures.
fn recorded_resident(ticks: usize) -> (Reference, Resident, ReceivingPhases, usize, MatchedWave) {
    let field = chain();
    let (declared, ring) = recorded(&field);
    let theta = Constitution::initial(&field, 1 << 40)
        .unwrap()
        .with_ring_resonator(&field, ring, declared.resonators[ring].clone().unwrap())
        .unwrap();
    let current = Current::at_rest(&field);
    let phases = ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
    let reference = Reference::new(64, u64::MAX).with_reception(Reception::Carry(Absorption::Nothing));
    let resident = reference.mount_with(&field, &current, theta).unwrap();
    let operands = Operands::at_cut(&field, resident.constitution(), &current).unwrap();
    let resonator = operands.resonators()[ring].clone().unwrap();
    let wave =
        MatchedWave::new(resonator.admittance().clone(), resonator.hop().clone(), pressures(ticks))
            .unwrap();
    (reference, resident, phases, ring, wave)
}

/// **The pending producer's chronology and its one learner** (the LibriSpeech record §9, (a), (b),
/// (d)): on pressure alone (no moment ingested, no `Encoded`), each recorded refine runs `e_max − 1`
/// recorded ticks and freezes its carrier with its commit; the carrier is unchanged after the next
/// arrival; the next slot's ring state is read as the observation, and `W_phys` alone takes its
/// certified step on the earlier slot's frozen carrier, decreasing its own sample's `Φ`, with no
/// constitution moved. The ring stays the standalone port's across slots.
#[test]
fn a_recorded_refine_freezes_its_carrier_and_only_w_phys_learns() {
    let (reference, mut resident, phases, ring, wave) = recorded_resident(64);
    let per_slot = phases.junction_steps() - 1;
    assert!(per_slot >= 1);
    let commit = resident.constitution().commit();
    let bind = RecordingDeclaration { ring, coordinate: 0, lattice: Some(Lattice::new(32)) };
    let operands = carry_operands(&resident, ring);
    let mut port = WavePort::on_lattice(operands.clone(), 0, Lattice::new(32)).unwrap();
    let reader = ModalReader::identity(&port, integer(1), integer(1), integer(1)).unwrap();
    let mut learner: Option<PhysicalReceiving> = None;
    let mut previous: Option<(PendingId, BoundCarrier)> = None;
    let (mut steps, mut from) = (0, 0);
    assert!(resident.moments().next().is_none());
    while from + per_slot <= wave.len() {
        let (id, _) = reference
            .refine_recorded(&mut resident, &phases, &wave, from, (from == 0).then_some(bind))
            .unwrap();
        // The standalone port takes the same amplitudes; the ring is its, after every slot.
        let slice = MatchedWave::new(
            operands.admittance().clone(),
            operands.hop().clone(),
            wave.samples()[from..from + per_slot].to_vec(),
        )
        .unwrap();
        for tick in port.receive(&slice).unwrap() {
            assert!(tick.unwrap().closes());
        }
        from += per_slot;
        let carry = resident.recording().unwrap().clone();
        assert_eq!(carry.ticks(), from);
        assert_eq!(carry.state(), port.state());
        assert_eq!(carry.remainders(), port.remainders());
        let observed = reader.read(carry.state()).unwrap();
        if let Some((held, frozen)) = previous.take() {
            // The earlier slot's carrier is unchanged after the next arrival.
            assert_eq!(reference.receiving_carrier(&resident, &held).unwrap(), frozen);
            let relation = learner.get_or_insert_with(|| {
                PhysicalReceiving::at_rest(reader.width(), frozen.carriers[0].len())
            });
            let step = reference
                .step_physical_receiving(
                    &resident,
                    &held,
                    frozen.epochs[0],
                    PhysicalCarrier::Anchor,
                    relation,
                    &reader,
                    &observed,
                )
                .unwrap();
            assert!(step.phi_after <= step.before.phi);
            steps += 1;
            reference.discard(&mut resident, Handle::Pending(held)).unwrap();
        }
        previous = Some((id, reference.receiving_carrier(&resident, &id).unwrap()));
        assert_eq!(resident.constitution().commit(), commit);
        assert!(resident.moments().next().is_none());
    }
    assert!(steps >= 2);
    assert!(learner.unwrap().map().iter().flatten().any(|x| !x.is_zero()));
}

/// The recorded ring's operands, re-cut exact as the recording binds them.
fn carry_operands(resident: &Resident, ring: usize) -> crate::hnn::ring::ResonatorOperands {
    let field = resident.field();
    let mut operands = Operands::at_cut(field, resident.constitution(), resident.current()).unwrap();
    operands.exact_resonator(ring).unwrap().clone()
}

/// **Every consumer without the recording's transport refuses while it is held** (the LibriSpeech
/// record §9): the plain refine, the state's save and a second binding; a recorded refine that does
/// not bind first, or under a reception that absorbs, is refused before any change.
#[test]
fn a_held_recording_refuses_the_consumers_without_its_transport() {
    let (reference, mut resident, phases, ring, wave) = recorded_resident(8);
    let bind = RecordingDeclaration { ring, coordinate: 0, lattice: Some(Lattice::new(32)) };
    // A first recorded refine must bind; a reception at rest is refused.
    assert!(reference.refine_recorded(&mut resident, &phases, &wave, 0, None).is_err());
    for reception in [Reception::Rest, Reception::Carry(Absorption::Complete)] {
        let other = Reference::new(64, u64::MAX).with_reception(reception);
        assert!(other.refine_recorded(&mut resident, &phases, &wave, 0, Some(bind)).is_err());
    }
    assert!(resident.recording().is_none());
    let (id, _) = reference.refine_recorded(&mut resident, &phases, &wave, 0, Some(bind)).unwrap();
    assert!(resident.recording().is_some());
    // A second binding, the plain refine and the save are refused while it is held.
    assert!(reference.refine_recorded(&mut resident, &phases, &wave, 1, Some(bind)).is_err());
    // A moment of another resident (G14: no handle is built from a number); the held recording's
    // refusal comes before any handle is admitted.
    let field = resident.field().clone();
    let mut other = crate::hnn::port::ExecutionPort::mount(&reference, &field, resident.current()).unwrap();
    let (moment, _) = crate::hnn::port::ExecutionPort::ingest(
        &reference,
        &mut other,
        None,
        &crate::hnn::tests::support::encoded(&field, &[]),
    )
    .unwrap();
    assert!(matches!(reference.refine(&mut resident, &moment, &phases), Err(HnnError::Unadmitted { .. })));
    // Save at the ACTUAL source port, keeping the complete recording/pending current.
    let saved=resident.continuing_state(field.sources()[0]).unwrap();
    let mut cold=reference.mount_continued(&field,&Current::at_rest(&field),resident.constitution().clone(),&saved).unwrap();
    assert_eq!(cold.recording(),resident.recording());
    let cold_id=reference.read(&cold).unwrap().2.into_iter().find_map(|(handle,_)|match handle {
        crate::hnn::port::Handle::Pending(id)=>Some(id),_=>None,
    }).unwrap();
    assert!(reference.receiving_carrier(&cold,&id).is_err(),"old pending authority is not restored");
    // Kept execution caches follow the existing fork law: a cold compare reads again.
    // The live W_phys diagnostic remains available until that comparison consumes it.
    assert!(reference.receiving_carrier(&resident,&id).is_ok());
    let classes=(0..phases.aperture()).map(|k|k%field.alphabet()).collect::<Vec<_>>();
    let actual=crate::hnn::tests::support::encoded(&field,&classes);
    let (_,warm)=reference.compare(&mut resident,id,&actual).unwrap();
    let (_,restored)=reference.compare(&mut cold,cold_id,&actual).unwrap();
    assert_eq!(restored.forward,warm.forward);
    assert_eq!(restored.deposit.linear(),warm.deposit.linear());
    assert_eq!(restored.deposit.factors(),warm.deposit.factors());
}

/// **A recorded tick whose joined direction fails exposes no future**: a large pressure
/// is now admitted by the lossless host carrier. A malformed direction in the actual
/// producing ring's solve fails inside the joined hook after a native tick; the Word is
/// broken and no receiving/carry/release/retry can advertise it as a valid future.
#[test]
fn a_recorded_tick_that_fails_partway_publishes_no_carry_receipt_or_release() {
    let field = chain();
    let (declared, ring) = recorded(&field);
    let mut word = at_rest(&field, &declared);
    word.admit_recording(ring, 0, Some(Lattice::new(32))).unwrap();
    let operands = word.operands().resonators()[ring].clone().unwrap();
    let huge = Rat::from_integer(num_bigint::BigInt::from(1) << 200usize);
    let wave = MatchedWave::new(operands.admittance().clone(), operands.hop().clone(),
        vec![huge.clone(),huge.clone(),huge.clone(),huge]).unwrap();
    word.receive_recorded(&wave,0).unwrap();
    assert_eq!(word.recording_carry().unwrap().ticks(),1);
    let mut reached=false;
    let mut refused=|tick:&crate::hnn::word::ExecutedTick<'_>| {
        reached=true;
        assert_eq!(tick.index,1);
        // Deliberately malformed joined direction, through the actual producing solve.
        // No primal operand, pressure, coefficient or native tick is replaced.
        tick.operands.rings()[ring].solve()?.apply(&[]).map(|_|()).map_err(HnnError::from)
    };
    assert!(matches!(word.receive_recorded_with(&wave,1,Some(&mut refused)),
        Err(HnnError::Linear(crate::ratio::linear::ExactLinearError::ShapeMismatch))));
    assert!(reached,"the failure is inside the actual second tick, not a pressure preflight");
    assert!(word.recording_carry().is_err());
    assert!(word.change().is_err());
    assert!(word.reception_end().is_err());
    assert!(word.released().is_err());
    assert!(word.receive_recorded(&wave,2).is_err());
}

/// **A recorded refine that refuses publishes nothing**: after one successful section,
/// the next declared section lacks exactly one amplitude. The exact missing-section
/// refusal leaves recording, point/material/current/charts and the earlier pending slot.
#[test]
fn a_failed_recorded_refine_leaves_the_recording_carry_and_slots_unchanged() {
    let (reference, mut resident, phases, ring, wave) = recorded_resident(4);
    let per_slot = phases.junction_steps() - 1;
    assert!(per_slot>0);
    let bind = RecordingDeclaration { ring, coordinate: 0, lattice: Some(Lattice::new(32)) };
    let samples=pressures(2*per_slot-1);
    let wave=MatchedWave::new(wave.admittance().clone(),wave.hop().clone(),samples).unwrap();
    let (first,_)=reference.refine_recorded(&mut resident,&phases,&wave,0,Some(bind)).unwrap();
    let recording=resident.recording().cloned();let carried=resident.carried().cloned();
    let material=resident.constitution().clone();let current=resident.current().clone();
    let charts=resident.charts().clone();
    assert!(matches!(reference.refine_recorded(&mut resident,&phases,&wave,per_slot,None),
        Err(HnnError::Wave { what:"the amplitudes a recorded forward word consumes" })));
    assert_eq!(resident.recording().cloned(),recording);
    assert_eq!(resident.carried().cloned(),carried);
    assert_eq!(resident.constitution(),&material);
    assert_eq!(resident.current(),&current);
    assert_eq!(resident.charts(),&charts);
    assert!(reference.receiving_carrier(&resident,&first).is_ok());
}

/// **A recorded Word's comparison deposits its ring families through the forward return** (the ring
/// columns record §5f; R6's M2b). On the recorded resident (the chain field's lattice Words, the port on
/// its own `2^(−32)` lattice), a recorded refine lets the ring population ride with the recorded ring's
/// material excluded. Its compare builds the return forward:
/// - the rings' element families from the population;
/// - the contacts from the population's transit ticks and conductance covectors (record §5m);
/// - the receiving reads from the Word's own stations.
/// The deposit publishes through the library's own chain. No step reaches the recorded ring's element, its
/// resonator or its source port, so the recording's continuing point stays valid: the next recorded refine
/// continues the standalone port's trajectory exactly.
#[test]
fn a_recorded_compare_deposits_its_ring_families_through_the_forward_return() {
    use crate::hnn::constitution::{LinearLocus, Locus};
    let (reference, mut resident, phases, ring, wave) = recorded_resident(64);
    let per_slot = phases.junction_steps() - 1;
    let bind = RecordingDeclaration { ring, coordinate: 0, lattice: Some(Lattice::new(32)) };
    let operands = carry_operands(&resident, ring);
    let mut port = WavePort::on_lattice(operands.clone(), 0, Lattice::new(32)).unwrap();
    let field = resident.field().clone();
    let (id, _) = reference
        .refine_recorded(&mut resident, &phases, &wave, 0, Some(bind))
        .unwrap();
    let classes: Vec<usize> = (0..phases.aperture()).map(|k| k % 2).collect();
    let target = super::support::encoded(&field, &classes);
    let (staged, compared) = reference.compare(&mut resident, id, &target).unwrap();
    assert_eq!(compared.pullback.contacts.len(), field.contacts().len(), "every contact returns");
    // Only the recorded ring is loaded here, and its resonator is excluded: no gain returns.
    assert!(compared.pullback.resonators.is_empty(), "the recorded ring's gains return nothing");
    let loci = compared.deposit.loci();
    assert!(loci.iter().any(|locus| matches!(locus, Locus::Channel(_))), "a contact's channel is reached");
    assert!(!loci.contains(&Locus::SourcePort(ring)), "the recorded ring's source port is excluded");
    assert!(!loci.contains(&Locus::Element(ring)), "the recorded ring's element is excluded");
    assert!(!loci.contains(&Locus::Resonator(ring)), "the recorded ring's resonator is excluded");
    let contrast_steps = compared
        .deposit
        .linear()
        .iter()
        .filter(|step| matches!(step.locus, LinearLocus::Contrast(g) if g != ring))
        .count();
    assert!(contrast_steps > 0, "a free ring's contrast port receives the comparison");
    let resonator_before = crate::hnn::field::FieldMaterial::ring_resonator(resident.constitution(), ring).cloned();
    let predecessor = resident.constitution().clone();
    let receiver = phases.ring();
    let map_before = crate::hnn::field::FieldMaterial::receiving_map(&predecessor, receiver).cloned();
    crate::hnn::reference::recorded_reread::take();
    let deposited = reference.deposit(&mut resident, staged).unwrap();
    let successor = resident.constitution().clone();
    // The deposit moved the receiving map, and its successor re-read is the recorded passage at the
    // successor: the faces a fresh recorded refine reads on the same opening, recording and pressure
    // there, and not the ordinary read's, which the empty moment leaves undriven.
    assert_ne!(
        crate::hnn::field::FieldMaterial::receiving_map(&successor, receiver).cloned(),
        map_before,
        "the deposit moved the receiving map"
    );
    let rereads = crate::hnn::reference::recorded_reread::take();
    let (_, recorded_faces, ordinary_faces) = rereads
        .iter()
        .find(|(commit, _, _)| *commit == successor.commit())
        .expect("the published successor was re-read on its recorded passage");
    let mut fresh = reference.mount_with(&field, &Current::at_rest(&field), successor.clone()).unwrap();
    let (_, read) = reference
        .refine_recorded(&mut fresh, &phases, &wave, 0, Some(bind))
        .unwrap();
    assert_eq!(read.forward.present(), Some(recorded_faces), "the successor re-reads the recorded passage");
    assert_ne!(recorded_faces, ordinary_faces, "the ordinary zero-drive read is a different read");
    assert!(
        wave.samples()[..per_slot].iter().any(|x| !x.is_zero()),
        "the recorded passage carries nonzero pressure"
    );
    let landed: Vec<String> = deposited
        .deposit
        .steps
        .iter()
        .filter(|(locus, step)| !deposited.deposit.vanished.contains(&(*locus, step.family)))
        .map(|(locus, step)| format!("{locus:?}/{:?} η={}", step.family, step.step.step))
        .collect();
    println!("recorded compare: landed {landed:?}; vanished {:?}", deposited.deposit.vanished);
    assert_eq!(crate::hnn::field::FieldMaterial::ring_resonator(resident.constitution(), ring).cloned(), resonator_before);
    // The recording continues on the standalone port's trajectory after the deposit.
    let slice = MatchedWave::new(
        operands.admittance().clone(),
        operands.hop().clone(),
        wave.samples()[..2 * per_slot].to_vec(),
    )
    .unwrap();
    for tick in port.receive(&slice).unwrap() {
        assert!(tick.unwrap().closes());
    }
    let (_, later) = reference
        .refine_recorded(&mut resident, &phases, &wave, per_slot, None)
        .unwrap();
    let carry = resident.recording().unwrap().clone();
    assert_eq!(carry.ticks(), 2 * per_slot);
    assert_eq!(carry.state(), port.state());
    assert_eq!(carry.remainders(), port.remainders());
    // The later recorded reading reflects the deposit: the same two recorded slots read on the
    // predecessor, without the deposit, reach the same recording point and a different later face.
    let mut held = reference.mount_with(&field, &Current::at_rest(&field), predecessor).unwrap();
    reference.refine_recorded(&mut held, &phases, &wave, 0, Some(bind)).unwrap();
    let (_, held_later) = reference
        .refine_recorded(&mut held, &phases, &wave, per_slot, None)
        .unwrap();
    assert_eq!(held.recording(), Some(&carry), "the recording point is the deposit's own");
    assert_ne!(later.forward.present(), held_later.forward.present(), "the later recorded face reflects the deposit");
}

/// **A recorded compare after a deposit reads its own passage again** (the ring columns record §5f): the
/// deposit drops every other slot's kept read, so the next recorded compare reads its slot's recorded
/// passage at the published constitution, reaching the recording's end carry, instead of refusing; its own
/// deposit then publishes, and the recording's continuing point is the resident's own throughout.
#[test]
fn a_recorded_compare_after_a_deposit_reads_its_own_passage_again() {
    let (reference, mut resident, phases, ring, wave) = recorded_resident(64);
    let per_slot = phases.junction_steps() - 1;
    let bind = RecordingDeclaration { ring, coordinate: 0, lattice: Some(Lattice::new(32)) };
    let field = resident.field().clone();
    let (first, _) = reference
        .refine_recorded(&mut resident, &phases, &wave, 0, Some(bind))
        .unwrap();
    let (second, _) = reference
        .refine_recorded(&mut resident, &phases, &wave, per_slot, None)
        .unwrap();
    let carry = resident.recording().unwrap().clone();
    let classes: Vec<usize> = (0..phases.aperture()).map(|k| k % 2).collect();
    let target = super::support::encoded(&field, &classes);
    let (staged, _) = reference.compare(&mut resident, first, &target).unwrap();
    let commit = resident.constitution().commit();
    reference.deposit(&mut resident, staged).unwrap();
    assert_ne!(resident.constitution().commit(), commit, "the deposit published");
    let (staged, _) = reference.compare(&mut resident, second, &target).unwrap();
    assert_eq!(resident.recording(), Some(&carry), "a compare never moves the recording's point");
    reference.deposit(&mut resident, staged).unwrap();
    assert_eq!(resident.recording(), Some(&carry));
}

/// **A recorded compare reads a free loaded ring's gains as zero exactly where its receiver cannot see
/// them** (the ring columns record §5h): on the chain with its receiving ring loaded, the receiving map
/// does not read the modes the ring's storage, stiffness and dissipation gains move. A finite change of
/// each gain leaves both recorded slots' faces unchanged, and the forward return reads each gain's
/// gradient as exactly zero while its window features are nonzero. The recorded ring's resonator returns
/// nothing.
#[test]
fn a_recorded_compare_reads_zero_gains_where_its_receiver_cannot_see_them() {
    let field = chain();
    let (declared, ring) = recorded(&field);
    let free = field.receivers()[0].ring;
    assert_ne!(free, ring);
    let d = field.ring(free).period() as usize;
    let loaded = ResonatorMaterial::of_parametron(
        &cycle(d, vec![Rat::one(); d], vec![integer(2); d]),
        &rat(1, 8),
        None,
    )
    .unwrap();
    let theta = Constitution::initial(&field, 1 << 40)
        .unwrap()
        .with_ring_resonator(&field, ring, declared.resonators[ring].clone().unwrap())
        .unwrap()
        .with_ring_resonator(&field, free, loaded.clone())
        .unwrap();
    let current = Current::at_rest(&field);
    let phases = ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
    let reference = Reference::new(64, u64::MAX).with_reception(Reception::Carry(Absorption::Nothing));
    let per_slot = phases.junction_steps() - 1;
    let bind = RecordingDeclaration { ring, coordinate: 0, lattice: Some(Lattice::new(32)) };
    // Two recorded slots on `theta`: the second opens on the carried motion.
    let slots = |theta: Constitution| {
        let mut resident = reference.mount_with(&field, &current, theta).unwrap();
        let resonator = carry_operands(&resident, ring);
        let wave =
            MatchedWave::new(resonator.admittance().clone(), resonator.hop().clone(), pressures(64)).unwrap();
        let (first, a) = reference.refine_recorded(&mut resident, &phases, &wave, 0, Some(bind)).unwrap();
        let (second, b) = reference.refine_recorded(&mut resident, &phases, &wave, per_slot, None).unwrap();
        (resident, [first, second], [a.forward.present().cloned(), b.forward.present().cloned()])
    };
    let (mut resident, [_, second], faces) = slots(theta.clone());
    for k in 0..3 {
        let mut gains = loaded.gains().clone();
        gains[k] += rat(1, 4);
        let bumped = theta.clone().with_ring_resonator(&field, free, loaded.with_gains(gains).unwrap()).unwrap();
        assert_eq!(slots(bumped).2, faces, "gain {k} moves no recorded face");
    }
    let classes: Vec<usize> = (0..phases.aperture()).map(|k| k % 2).collect();
    let target = super::support::encoded(&field, &classes);
    let (_, compared) = reference.compare(&mut resident, second, &target).unwrap();
    let pulls = &compared.pullback.resonators;
    assert!(pulls.iter().all(|pull| pull.ring != ring), "the recorded ring's resonator returns nothing");
    let pull = pulls.iter().find(|pull| pull.ring == free).expect("the free loaded ring's gains return");
    assert!(pull.gains.iter().all(Zero::is_zero), "an unseen gain's gradient is exactly zero");
    assert!(pull.energy.iter().take(3).all(|energy| !energy.is_zero()), "its window features are nonzero");
}

/// **A recorded resident restores cold and continues its recording exactly** (the ring columns record §5i,
/// M7): saved after a recorded compare and deposit, its passage carries the recording's continuing point and
/// the arrival's recorded passage. Mounted from the saved text on a fresh occurrence, it holds the same
/// recording point and exact state bits, and its next recorded slot reads the same faces, continues to the
/// same recording point, and compares and deposits to the same constitution as the uninterrupted resident.
#[test]
fn a_recorded_resident_restores_cold_and_continues_its_recording_exactly() {
    use crate::hnn::constitution::ContinuingState;
    let field = chain();
    let (declared, ring) = recorded(&field);
    let theta = Constitution::initial(&field, 1 << 40)
        .unwrap()
        .with_ring_resonator(&field, ring, declared.resonators[ring].clone().unwrap())
        .unwrap();
    let current = Current::at_rest(&field);
    let phases = ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
    let reference = Reference::new(64, u64::MAX).with_reception(Reception::Carry(Absorption::Nothing));
    let mut resident = reference.mount_with(&field, &current, theta.clone()).unwrap();
    let resonator = carry_operands(&resident, ring);
    let wave = MatchedWave::new(resonator.admittance().clone(), resonator.hop().clone(), pressures(64)).unwrap();
    let bind = RecordingDeclaration { ring, coordinate: 0, lattice: Some(Lattice::new(32)) };
    let per_slot = phases.junction_steps() - 1;
    let classes: Vec<usize> = (0..phases.aperture()).map(|k| k % 2).collect();
    let target = super::support::encoded(&field, &classes);
    let (id, _) = reference.refine_recorded(&mut resident, &phases, &wave, 0, Some(bind)).unwrap();
    let (staged, _) = reference.compare(&mut resident, id, &target).unwrap();
    reference.deposit(&mut resident, staged).unwrap();
    let text = resident.continuing_state(field.sources()[0]).unwrap().to_text();
    let state = ContinuingState::from_text(&text).unwrap();
    let mut restored = reference.mount_continued(&field, &current, theta, &state).unwrap();
    assert_ne!(restored.occurrence(), resident.occurrence());
    assert_eq!(restored.recording(), resident.recording(), "the recording's continuing point is restored");
    assert_eq!(restored.state_bits(), resident.state_bits(), "the restored state's exact bits");
    assert_eq!(restored.constitution().commit(), resident.constitution().commit());
    // Both continue the recording: the same faces and the same recording point.
    let (next, read) = reference.refine_recorded(&mut resident, &phases, &wave, per_slot, None).unwrap();
    let (restored_next, restored_read) =
        reference.refine_recorded(&mut restored, &phases, &wave, per_slot, None).unwrap();
    assert_eq!(read.forward.present(), restored_read.forward.present(), "the next recorded slot's faces");
    assert_eq!(restored.recording(), resident.recording());
    // And the comparison and deposit continue alike.
    let (staged, _) = reference.compare(&mut resident, next, &target).unwrap();
    reference.deposit(&mut resident, staged).unwrap();
    let (staged, _) = reference.compare(&mut restored, restored_next, &target).unwrap();
    reference.deposit(&mut restored, staged).unwrap();
    assert_eq!(
        crate::hnn::field::FieldMaterial::receiving_map(restored.constitution(), phases.ring()),
        crate::hnn::field::FieldMaterial::receiving_map(resident.constitution(), phases.ring()),
        "the same published receiving map"
    );
    assert_eq!(restored.recording(), resident.recording());
    // A second save: its arrival continued a carry (the `continue` opening), and the restore keeps it.
    let state = ContinuingState::from_text(&restored.continuing_state(field.sources()[0]).unwrap().to_text()).unwrap();
    let opening = Constitution::initial(&field, 1 << 40)
        .unwrap()
        .with_ring_resonator(&field, ring, declared.resonators[ring].clone().unwrap())
        .unwrap();
    let again = reference.mount_continued(&field, &current, opening, &state).unwrap();
    assert_eq!(again.recording(), restored.recording());
    assert_eq!(again.state_bits(), restored.state_bits());
}

/// A receiving ring joined to two sources: the recorded audio ring (period 2) and a transcript ring (period 5, its
/// strand's classes `{1, …, 4}`), each through its own contact.
fn joined_recording_field() -> Field {
    joined_recording_field_with(Vec::new())
}

/// [`joined_recording_field`] with the declared pair-port offsets `offsets` (the transition moments `C_δ`).
fn joined_recording_field_with(offsets: Vec<usize>) -> Field {
    use crate::compression::landmark::context::{BaseMeasure, StopPrior};
    use crate::geometry::{RatVec3, screw::ScrewGenerator};
    use crate::hnn::field::{CribDeclaration, ReceiverDeclaration};
    use crate::hnn::{FieldDeclaration, RingDeclaration};
    let ring = |period: u64, lock: Vec<u64>| RingDeclaration {
        period,
        screw: ScrewGenerator::new(RatVec3::from_i64(0, 0, 1), RatVec3::zero()),
        placements: (0..period).map(|node| FieldDeclaration::quarter_turn(node, period)).collect(),
        lock,
        reflector: (0..period).map(|p| ((period - p) % period) as usize).collect(),
        admittance: integer(2),
        initial: 0,
    };
    Field::declare(
        FieldDeclaration {
            rings: vec![ring(2, vec![0]), ring(2, vec![0]), ring(5, vec![1, 2, 3, 4])],
            contacts: vec![super::support::contact(0, 1, 2, 2), super::support::contact(0, 2, 2, 0)],
            loops: Vec::new(),
            sources: vec![1, 2],
            offsets,
            alphabet: 5,
            step: integer(1),
            exponent_grain: 1,
            receivers: vec![ReceiverDeclaration {
                ring: 0,
                aperture: 1,
                tolerance: rat(1, 16),
                depth: 2,
                prior: StopPrior::half(),
                mass: 1,
                base: BaseMeasure::Even,
                receiving_prior: 0,
            }],
            crib: CribDeclaration { window: 16, offset: 1 },
            population: 1 << 24,
            lattice: Default::default(),
        }
        .by_lattice_rule(),
    )
    .unwrap()
}

/// **A recorded refine joins a transcript strand and keeps the standalone port** (the R6 contract's J1, the
/// source-role join): on one field the recording drives the audio ring by pressure alone while a transcript strand
/// enters its own source ring. The recorded port's trajectory is the standalone `WavePort`'s and the pressure-only
/// resident's; the receiver hears both sources (the joined read differs from the pressure-only read); the joined
/// slot compares against the strand's next label and deposits through the recorded successor re-read, which reads
/// the same pressure with the same strand, and the port's point is unmoved.
#[test]
fn a_recorded_refine_joins_a_transcript_strand_and_keeps_the_standalone_port() {
    use crate::hnn::encoding::{BoundaryIncidence, DrivenEntrance};
    let field = joined_recording_field();
    let (audio, text) = (1, 2);
    let d = field.ring(audio).period() as usize;
    let resonator =
        ResonatorMaterial::of_parametron(&cycle(d, vec![Rat::one(); d], vec![integer(2); d]), &rat(1, 8), None).unwrap();
    let theta = Constitution::initial(&field, 1 << 40).unwrap().with_ring_resonator(&field, audio, resonator).unwrap();
    let current = Current::at_rest(&field);
    let phases = ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
    let reference = Reference::new(64, u64::MAX).with_reception(Reception::Carry(Absorption::Nothing));
    let mut joined = reference.mount_with(&field, &current, theta.clone()).unwrap();
    let mut pressure_only = reference.mount_with(&field, &current, theta).unwrap();
    let entrance = DrivenEntrance::found(&field, text, BoundaryIncidence::declared(vec![1, 2, 3, 4]).unwrap()).unwrap();
    let mut admitted = entrance.admit(&field, &[vec![0, 2, 1, 3], vec![1]]).unwrap();
    let target = admitted.pop().unwrap();
    let strand = admitted.pop().unwrap();
    let (moment, _) = reference.ingest(&mut joined, None, &strand).unwrap();
    let storage = joined.moment(&moment).unwrap().open_storage(&field, joined.constitution(), joined.current()).unwrap();
    assert!(storage[text].iter().any(|x| !x.is_zero()), "the strand drives its own source ring");
    assert!(storage[audio].iter().all(Zero::is_zero), "no moment imposes on the recorded port");
    let operands = carry_operands(&joined, audio);
    let wave = MatchedWave::new(operands.admittance().clone(), operands.hop().clone(), pressures(64)).unwrap();
    let bind = RecordingDeclaration { ring: audio, coordinate: 0, lattice: Some(Lattice::new(32)) };
    let per_slot = phases.junction_steps() - 1;
    let (id, _) = reference.refine_recorded_with(&mut joined, &moment, &phases, &wave, 0, Some(bind)).unwrap();
    let (plain_id, _) = reference.refine_recorded(&mut pressure_only, &phases, &wave, 0, Some(bind)).unwrap();
    let mut port = WavePort::on_lattice(operands.clone(), 0, Lattice::new(32)).unwrap();
    let slice =
        MatchedWave::new(operands.admittance().clone(), operands.hop().clone(), wave.samples()[..per_slot].to_vec()).unwrap();
    for tick in port.receive(&slice).unwrap() {
        assert!(tick.unwrap().closes());
    }
    assert_eq!(joined.recording().unwrap().state(), port.state(), "the strand does not reach the recorded port");
    assert_eq!(joined.recording(), pressure_only.recording());
    // The receiving ring's carrier at its station (what the receiving map reads; the map starts at zero, so its
    // faces read alike): the joined Word's carries the strand through the field's contact.
    let joined_carrier = reference.receiving_carrier(&joined, &id).unwrap().carriers;
    let plain_carrier = reference.receiving_carrier(&pressure_only, &plain_id).unwrap().carriers;
    assert_ne!(joined_carrier, plain_carrier, "the receiver hears both sources");
    let (staged, _) = reference.compare(&mut joined, id, &target).unwrap();
    reference.deposit(&mut joined, staged).unwrap();
    assert_eq!(joined.recording().unwrap().state(), port.state());
}

/// **A transcript continues to enter while the recording is held** (the R6 contract's J1, continuing input):
/// after the recording binds, a second transcript passage is ingested whole into the strand, crossing the aeon's
/// boundary (its close keeps the recording, whose ring's material the collapse does not release), and the next
/// recorded slot reads it beside the pressure. The recording continues on the standalone port's trajectory across the
/// ingest and the close, the recorded ring's lift is unmoved, the receiving ring's carrier differs from a resident
/// whose strand did not continue, and the fed slot compares and deposits; a passage that would enter the recorded
/// ring is refused with nothing moved.
#[test]
fn a_transcript_continues_to_enter_while_the_recording_is_held() {
    use crate::hnn::encoding::{BoundaryIncidence, DrivenEntrance};
    let field = joined_recording_field();
    let (audio, text) = (1, 2);
    let d = field.ring(audio).period() as usize;
    let resonator =
        ResonatorMaterial::of_parametron(&cycle(d, vec![Rat::one(); d], vec![integer(2); d]), &rat(1, 8), None).unwrap();
    let theta = Constitution::initial(&field, 1 << 40).unwrap().with_ring_resonator(&field, audio, resonator).unwrap();
    let current = Current::at_rest(&field);
    let phases = ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
    let reference = Reference::new(64, u64::MAX).with_reception(Reception::Carry(Absorption::Nothing));
    let entrance = DrivenEntrance::found(&field, text, BoundaryIncidence::declared(vec![1, 2, 3, 4]).unwrap()).unwrap();
    let mut admitted = entrance.admit(&field, &[vec![0, 2, 1, 3], vec![2, 0, 3]]).unwrap();
    let continued = admitted.pop().unwrap();
    let opening = admitted.pop().unwrap();
    let per_slot = phases.junction_steps() - 1;
    let bind = RecordingDeclaration { ring: audio, coordinate: 0, lattice: Some(Lattice::new(32)) };
    // Two residents with the same opening strand and recording; only `fed` takes the continuing passage.
    let run = |feed: bool| {
        let mut resident = reference.mount_with(&field, &current, theta.clone()).unwrap();
        let (moment, _) = reference.ingest(&mut resident, None, &opening).unwrap();
        let operands = carry_operands(&resident, audio);
        let wave = MatchedWave::new(operands.admittance().clone(), operands.hop().clone(), pressures(64)).unwrap();
        reference.refine_recorded_with(&mut resident, &moment, &phases, &wave, 0, Some(bind)).unwrap();
        let lift = resident.current().lift()[audio].clone();
        if feed {
            // The whole continuing passage enters, crossing the aeon's boundary where the joint clock carries out:
            // the close keeps the recording (its collapse releases none of the recorded ring's material).
            let (mut taken, mut entries) = (0, Vec::new());
            while taken < continued.len() {
                let (_, ingested) = reference
                    .ingest(&mut resident, Some(&moment), &continued.part(taken..continued.len()).unwrap())
                    .unwrap();
                taken += ingested.forward.cells;
                entries.push((ingested.forward.cells, ingested.forward.carry_out));
                if ingested.forward.carry_out {
                    let admitted = resident.admitted().to_vec();
                    let carried = resident.recording().cloned();
                    // A close whose admitted family keeps nothing would release the recorded ring's material: it is
                    // refused before anything moves, and the lawful close then proceeds on the unchanged resident.
                    let current = resident.current().clone();
                    assert!(matches!(
                        reference.close_aeon(&mut resident, &[]),
                        Err(HnnError::Unadmitted { reason }) if reason.contains("recorded ring's material")
                    ));
                    assert_eq!(resident.current(), &current);
                    assert_eq!(resident.recording().cloned(), carried);
                    reference.close_aeon(&mut resident, &admitted).unwrap();
                    assert_eq!(resident.recording().cloned(), carried, "the close keeps the recording");
                }
            }
            // The first label carries the text ring's clock out (lift 4 → 5 on its period 5): one cell enters, the
            // aeon closes, and the remaining two labels enter after the close.
            assert_eq!(entries, vec![(1, true), (2, false)], "one label, the close, then the suffix of two");
            assert_eq!(resident.current().lift()[audio], lift, "the recorded ring's lift is unmoved");
        }
        let (id, _) = reference.refine_recorded_with(&mut resident, &moment, &phases, &wave, per_slot, None).unwrap();
        let carrier = reference.receiving_carrier(&resident, &id).unwrap().carriers;
        (resident, operands, wave, carrier, id)
    };
    let (mut fed, operands, wave, fed_carrier, fed_slot) = run(true);
    let (held, _, _, held_carrier, _) = run(false);
    let mut port = WavePort::on_lattice(operands.clone(), 0, Lattice::new(32)).unwrap();
    let slice =
        MatchedWave::new(operands.admittance().clone(), operands.hop().clone(), wave.samples()[..2 * per_slot].to_vec()).unwrap();
    for tick in port.receive(&slice).unwrap() {
        assert!(tick.unwrap().closes());
    }
    assert_eq!(fed.recording().unwrap().state(), port.state(), "the recording continues across the ingest");
    assert_eq!(fed.recording(), held.recording());
    assert_ne!(fed_carrier, held_carrier, "the continuing transcript reaches the receiver");
    // The fed slot compares against the strand's next label and deposits through its recorded successor re-read.
    let target = entrance.admit(&field, &[vec![1]]).unwrap().remove(0);
    let (staged, _) = reference.compare(&mut fed, fed_slot, &target).unwrap();
    reference.deposit(&mut fed, staged).unwrap();
    assert_eq!(fed.recording().unwrap().state(), port.state(), "the deposit leaves the recording's point");
    // A passage into the recorded ring is refused before anything moves.
    let into_audio = DrivenEntrance::found(&field, audio, BoundaryIncidence::declared(vec![0]).unwrap()).unwrap();
    let audio_passage = into_audio.admit(&field, &[vec![0]]).unwrap().remove(0);
    let lift = fed.current().lift().to_vec();
    assert!(matches!(reference.ingest(&mut fed, None, &audio_passage), Err(HnnError::Unadmitted { .. })));
    assert_eq!(fed.current().lift(), lift.as_slice());
}

/// **The first loop: the recording, then its transcript, a release before each character, and learning from it**
/// (the M2 brief's first loop, E5; R6's M3 release reading; Refs #73). On the joined field (an audio ring recorded, a
/// text ring entered by the transcript, the receiver on ring 0), the declared correspondence is the pair's own order,
/// `α(k) = N + k`: `N` recorded regions on pressure alone, then one region per transcript character, its pressure
/// zero. Each audio region's read has no target and is discarded. Before each character arrives, the region's
/// pre-arrival face publishes its class release (the leaders at the grain, Released or Hold); the slot then compares
/// against the actual character, deposits, and the character enters the strand. Asserted:
/// - every transcript region publishes its release before its arrival, Released with one leader or Hold with a tie;
/// - the audio's influence persists into the transcript phase: a resident that heard a different recording carries a
///   different receiving carrier (the receiving ring's read before its map) at every transcript region. An untaught
///   face cannot show it: the receiving map is founded at zero, so every untaught face is uniform until a deposit
///   moves it;
/// - the deposits change the field's later reading: the taught resident's pre-arrival faces differ from an untaught
///   twin's (same recording, same arrivals, no deposit) at a later region;
/// - a cold remount between two transcript regions reproduces the next release exactly.
#[test]
fn the_first_loop_releases_before_each_character_and_learns_from_it() {
    use crate::hnn::constitution::{ContinuingState, Locus};
    use crate::hnn::encoding::{BoundaryIncidence, DrivenEntrance, Encoded};
    use crate::hnn::prediction::ClassRelease;
    use crate::hnn::ratio::Face;
    let field = joined_recording_field();
    let (audio, text) = (1, 2);
    let d = field.ring(audio).period() as usize;
    let resonator =
        ResonatorMaterial::of_parametron(&cycle(d, vec![Rat::one(); d], vec![integer(2); d]), &rat(1, 8), None).unwrap();
    let theta = Constitution::initial(&field, 1 << 40).unwrap().with_ring_resonator(&field, audio, resonator).unwrap();
    let current = Current::at_rest(&field);
    let phases = ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
    let reference = Reference::new(64, u64::MAX).with_reception(Reception::Carry(Absorption::Nothing));
    let entrance = DrivenEntrance::found(&field, text, BoundaryIncidence::declared(vec![1, 2, 3, 4]).unwrap()).unwrap();
    let per_slot = phases.junction_steps() - 1;
    let bind = RecordingDeclaration { ring: audio, coordinate: 0, lattice: Some(Lattice::new(32)) };
    // N recorded regions, then the transcript's K characters (labels of the declared incidence).
    let (regions, transcript) = (6usize, [0usize, 2, 1, 3, 2, 0, 1]);
    let characters: Vec<Encoded> = transcript.iter().map(|&label| entrance.admit(&field, &[vec![label]]).unwrap().remove(0)).collect();
    // The recording: its amplitudes over the audio regions, then silence over the transcript's.
    let recording = |seed: i64| -> Vec<Rat> {
        let mut samples: Vec<Rat> = (0..(regions * per_slot) as i64)
            .map(|n| rat(((n + seed) * 7919 % 4001) - 2000, 1 << 15))
            .collect();
        samples.extend(std::iter::repeat_n(Rat::zero(), (transcript.len() + 1) * per_slot));
        samples
    };
    // One region of the transcript phase: the pre-arrival read and its release, then (taught) the comparison and
    // deposit, then the character's arrival. Returns the face, the release, the loci the deposit landed and the
    // receiving carrier the face was read from.
    type Region = (Face, ClassRelease, Vec<Locus>, Vec<Vec<Rat>>);
    let region = |resident: &mut Resident, moment: &mut Option<crate::hnn::port::MomentId>, wave: &MatchedWave, k: usize, taught: bool| -> Region {
        let from = (regions + k) * per_slot;
        let (id, read) = match moment {
            None => reference.refine_recorded(resident, &phases, wave, from, None).unwrap(),
            Some(m) => reference.refine_recorded_with(resident, m, &phases, wave, from, None).unwrap(),
        };
        let _ = read;
        let face = reference.release_faces(resident, &id).unwrap().faces[0].clone();
        let release = ClassRelease::of_face(&face).unwrap();
        let carrier = reference.receiving_carrier(resident, &id).unwrap().carriers;
        let mut landed = Vec::new();
        if taught {
            let (staged, _) = reference.compare(resident, id, &characters[k]).unwrap();
            let deposited = reference.deposit(resident, staged).unwrap();
            landed = deposited
                .deposit
                .steps
                .iter()
                .filter(|(locus, step)| !deposited.deposit.vanished.contains(&(*locus, step.family)))
                .map(|(locus, _)| *locus)
                .collect();
        } else {
            reference.discard(resident, Handle::Pending(id)).unwrap();
        }
        // The character arrives: it founds the strand, or continues it across any aeon's close.
        match moment {
            None => *moment = Some(reference.ingest(resident, None, &characters[k]).unwrap().0),
            Some(m) => {
                let (_, ingested) = reference.ingest(resident, Some(m), &characters[k]).unwrap();
                if ingested.forward.carry_out {
                    let admitted = resident.admitted().to_vec();
                    reference.close_aeon(resident, &admitted).unwrap();
                }
                assert_eq!(ingested.forward.cells, 1, "one character enters per region");
            }
        }
        (face, release, landed, carrier)
    };
    // The recording phase: every audio region's read is discarded (it has no target).
    let hear = |seed: i64| -> (Resident, MatchedWave) {
        let mut resident = reference.mount_with(&field, &current, theta.clone()).unwrap();
        let operands = carry_operands(&resident, audio);
        let wave = MatchedWave::new(operands.admittance().clone(), operands.hop().clone(), recording(seed)).unwrap();
        for n in 0..regions {
            let (id, _) = reference
                .refine_recorded(&mut resident, &phases, &wave, n * per_slot, (n == 0).then_some(bind))
                .unwrap();
            reference.discard(&mut resident, Handle::Pending(id)).unwrap();
        }
        (resident, wave)
    };
    let run = |seed: i64, taught: bool| -> Vec<Region> {
        let (mut resident, wave) = hear(seed);
        let mut moment = None;
        (0..transcript.len()).map(|k| region(&mut resident, &mut moment, &wave, k, taught)).collect()
    };
    let taught = run(0, true);
    for (k, (_, release, landed, _)) in taught.iter().enumerate() {
        println!(
            "first loop, region N+{k}: leaders {:?}, {}; arrived {}; landed {landed:?}",
            release.leaders,
            release.emitted.map_or("Hold".to_string(), |c| format!("Released {c}")),
            transcript[k]
        );
        match release.emitted {
            Some(class) => assert_eq!(release.leaders, vec![class], "a release is its lone leader"),
            None => assert!(release.leaders.len() > 1, "a hold keeps its plural leaders"),
        }
    }
    // The return reaches the join: the transcript's own source port and a contact land.
    assert!(taught.iter().any(|r| r.2.contains(&Locus::SourcePort(text))), "the text ring's source port lands");
    assert!(taught.iter().any(|r| r.2.iter().any(|l| matches!(l, Locus::Channel(_)))), "a contact lands");
    // The audio persists into the transcript phase: in the receiving carrier at every region, untaught; and, taught,
    // in the faces and releases once the receiving map has moved.
    let other = run(1, false);
    let untaught = run(0, false);
    let persisting = other.iter().zip(&untaught).filter(|(a, b)| a.3 != b.3).count();
    assert_eq!(persisting, transcript.len(), "a different recording carries a different receiving carrier at every region");
    let other_taught = run(1, true);
    let faces_apart = other_taught.iter().zip(&taught).filter(|(a, b)| a.0 != b.0).count();
    let releases_apart = other_taught.iter().zip(&taught).filter(|(a, b)| a.1 != b.1).count();
    println!(
        "first loop: the recording's influence reads in the carrier at {persisting} of {} regions; taught, in {faces_apart} faces and {releases_apart} releases",
        transcript.len()
    );
    // The deposits change a later reading.
    assert_eq!(taught[0].0, untaught[0].0, "before any deposit the taught and untaught faces agree");
    let changed = taught.iter().zip(&untaught).filter(|(a, b)| a.0 != b.0).count();
    assert!(changed > 0, "a deposit changes a later pre-arrival face");
    let releases_changed = taught.iter().zip(&untaught).filter(|(a, b)| a.1 != b.1).count();
    println!("first loop: deposits changed {changed} faces and {releases_changed} releases of {}", transcript.len());
    // A cold remount between regions 2 and 3 reproduces the next release.
    let (mut resident, wave) = hear(0);
    let mut moment = None;
    for k in 0..3 {
        region(&mut resident, &mut moment, &wave, k, true);
    }
    let state = ContinuingState::from_text(&resident.continuing_state(text).unwrap().to_text()).unwrap();
    let mut restored = reference.mount_continued(&field, &current, theta.clone(), &state).unwrap();
    let mut restored_moment = restored.moments().next();
    assert!(restored_moment.is_some(), "the strand's moment is restored");
    let next = region(&mut resident, &mut moment, &wave, 3, true);
    let restored_next = region(&mut restored, &mut restored_moment, &wave, 3, true);
    assert_eq!((&restored_next.0, &restored_next.1), (&next.0, &next.1), "the remount reproduces the next release");
}

/// **A measurement, not an acceptance: does the first loop learn the next character or echo the last?** (record
/// §5n's echo). The hypothesis, fixed before the read: under repeated passes of one recording followed by a
/// transcript whose characters follow a deterministic cycle (`0 → 1 → 2 → 3 → 0`), the released class at a
/// transcript region comes to equal the arriving character's class (the next) rather than the class that arrived the
/// region before (the last). Per pass it prints the released regions, the next-hits and the last-hits.
#[test]
#[ignore = "a measurement read of the first loop's echo, run explicitly"]
fn the_first_loop_echo_under_repeated_passes() {
    use crate::hnn::encoding::{BoundaryIncidence, DrivenEntrance, Encoded};
    use crate::hnn::prediction::ClassRelease;
    let field = joined_recording_field();
    let (audio, text) = (1, 2);
    let d = field.ring(audio).period() as usize;
    let resonator =
        ResonatorMaterial::of_parametron(&cycle(d, vec![Rat::one(); d], vec![integer(2); d]), &rat(1, 8), None).unwrap();
    let theta = Constitution::initial(&field, 1 << 40).unwrap().with_ring_resonator(&field, audio, resonator).unwrap();
    let current = Current::at_rest(&field);
    let phases = ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
    let reference = Reference::new(64, u64::MAX).with_reception(Reception::Carry(Absorption::Nothing));
    let entrance = DrivenEntrance::found(&field, text, BoundaryIncidence::declared(vec![1, 2, 3, 4]).unwrap()).unwrap();
    let per_slot = phases.junction_steps() - 1;
    let bind = RecordingDeclaration { ring: audio, coordinate: 0, lattice: Some(Lattice::new(32)) };
    let (regions, transcript, passes) = (4usize, [0usize, 1, 2, 3, 0, 1, 2, 3], 16usize);
    let characters: Vec<Encoded> = transcript.iter().map(|&label| entrance.admit(&field, &[vec![label]]).unwrap().remove(0)).collect();
    let pass_ticks = (regions + transcript.len()) * per_slot;
    let mut samples = Vec::new();
    for _ in 0..passes {
        samples.extend((0..(regions * per_slot) as i64).map(|n| rat((n * 7919 % 4001) - 2000, 1 << 15)));
        samples.extend(std::iter::repeat_n(Rat::zero(), transcript.len() * per_slot));
    }
    samples.extend(std::iter::repeat_n(Rat::zero(), per_slot));
    let mut resident = reference.mount_with(&field, &current, theta).unwrap();
    let operands = carry_operands(&resident, audio);
    let wave = MatchedWave::new(operands.admittance().clone(), operands.hop().clone(), samples).unwrap();
    let mut moment: Option<crate::hnn::port::MomentId> = None;
    let mut bound = false;
    for pass in 0..passes {
        let start = pass * pass_ticks;
        for n in 0..regions {
            let (id, _) = match &moment {
                None => reference.refine_recorded(&mut resident, &phases, &wave, start + n * per_slot, (!bound).then_some(bind)),
                Some(m) => reference.refine_recorded_with(&mut resident, m, &phases, &wave, start + n * per_slot, (!bound).then_some(bind)),
            }
            .unwrap();
            bound = true;
            reference.discard(&mut resident, Handle::Pending(id)).unwrap();
        }
        let (mut released, mut next_hits, mut last_hits) = (0, 0, 0);
        let mut emitted = Vec::new();
        let mut spreads = Vec::new();
        let (mut wave_released, mut wave_next_hits) = (0, 0);
        for (k, character) in characters.iter().enumerate() {
            let from = start + (regions + k) * per_slot;
            let (id, read) = match &moment {
                None => reference.refine_recorded(&mut resident, &phases, &wave, from, None),
                Some(m) => reference.refine_recorded_with(&mut resident, m, &phases, &wave, from, None),
            }
            .unwrap();
            // The same slot, address and clock read two ways: the wave face alone, and the blind combined face (with
            // the landmark tree, no target known) a release reads.
            let wave_release = ClassRelease::of_face(&read.forward.present().unwrap().faces[0]).unwrap();
            if wave_release.emitted == Some(transcript[k] + 1) {
                wave_next_hits += 1;
            }
            wave_released += usize::from(wave_release.emitted.is_some());
            let face = reference.release_faces(&resident, &id).unwrap().faces[0].clone();
            let release = ClassRelease::of_face(&face).unwrap();
            let cell = |c: &crate::receiver::face::GrainCell| &c.carry * num_bigint::BigInt::from(face.grain()) + num_bigint::BigInt::from(c.phase);
            let top = face.cells().iter().map(cell).max().unwrap();
            let bottom = face.cells().iter().map(cell).min().unwrap();
            spreads.push(top - bottom);
            if k < 4 && [0, 7].contains(&pass) {
                let cells: Vec<String> = face.cells().iter().map(|c| format!("{}:{}", c.carry, c.phase)).collect();
                let carrier = reference.receiving_carrier(&resident, &id).unwrap().carriers;
                println!("echo read, pass {pass} region {k}: cells [carry:phase] {cells:?}; carrier {carrier:?}");
            }
            let next = transcript[k] + 1;
            let last = transcript[(k + transcript.len() - 1) % transcript.len()] + 1;
            if let Some(class) = release.emitted {
                released += 1;
                next_hits += usize::from(class == next);
                last_hits += usize::from(class == last);
            }
            emitted.push(release.emitted);
            let (staged, _) = reference.compare(&mut resident, id, character).unwrap();
            reference.deposit(&mut resident, staged).unwrap();
            match &moment {
                None => moment = Some(reference.ingest(&mut resident, None, character).unwrap().0),
                Some(m) => {
                    let (_, ingested) = reference.ingest(&mut resident, Some(m), character).unwrap();
                    if ingested.forward.carry_out {
                        let admitted = resident.admitted().to_vec();
                        reference.close_aeon(&mut resident, &admitted).unwrap();
                    }
                }
            }
        }
        // The receiving map's largest entry and the faces' spread (in grain cells): slow learning grows them,
        // saturation holds them.
        let map = crate::hnn::field::FieldMaterial::receiving_map(resident.constitution(), phases.ring()).unwrap();
        let largest = (0..map.rows())
            .flat_map(|i| (0..map.columns()).map(move |j| (i, j)))
            .map(|(i, j)| num_traits::Signed::abs(map.get(i, j).unwrap()))
            .max()
            .unwrap();
        println!(
            "echo read, pass {pass}: combined face released {released} of {}, next-hits {next_hits}, last-hits {last_hits}, emitted {emitted:?}, spreads {spreads:?}; wave face alone released {wave_released}, next-hits {wave_next_hits}; largest |R| {largest}",
            transcript.len()
        );
    }
}

/// **The first loop generates: each region's release is committed as the strand's next arrival, and the emitted
/// strand is read against the transcript** (R6's M3 and M8's exterior evaluation; Refs #73). On J1's joined field a
/// resident is taught the first loop (a recording, then the transcript's characters), then hears a second recording
/// and generates one region per transcript character: each region's pre-arrival read is released by the class-release
/// law and committed (`Reference::commit_release`). A released, declared class enters the strand as its next arrival;
/// a hold emits nothing. The emitted labels are read against the transcript by the exact edit fibre, an exterior
/// count. The pressure is one contiguous schedule per run, each region reading its own segment once. Asserted:
/// - every generated region commits its release (an arrival, an undeclared class or a hold), and every arrival
///   enters exactly one cell;
/// - the recording's cursor equals the regions read;
/// - the edit fibre's splits satisfy their identities against the emitted and transcript lengths.
/// The whole emitted strand is printed as it is. The refusals and the guard are
/// `a_committed_release_refuses_before_anything_moves_and_guards_by_slot`'s.
#[test]
fn the_first_loop_generates_its_releases_and_reads_their_edit_fibre() {
    use crate::hnn::encoding::{BoundaryIncidence, DrivenEntrance, Encoded};
    use crate::hnn::reference::CommittedArrival;
    use crate::receiver::correspondence::edit_fibre;
    let field = joined_recording_field();
    let (audio, text) = (1, 2);
    let d = field.ring(audio).period() as usize;
    let resonator =
        ResonatorMaterial::of_parametron(&cycle(d, vec![Rat::one(); d], vec![integer(2); d]), &rat(1, 8), None).unwrap();
    let theta = Constitution::initial(&field, 1 << 40).unwrap().with_ring_resonator(&field, audio, resonator).unwrap();
    let current = Current::at_rest(&field);
    let phases = ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
    let reference = Reference::new(64, u64::MAX).with_reception(Reception::Carry(Absorption::Nothing));
    let entrance = DrivenEntrance::found(&field, text, BoundaryIncidence::declared(vec![1, 2, 3, 4]).unwrap()).unwrap();
    let per_slot = phases.junction_steps() - 1;
    let bind = RecordingDeclaration { ring: audio, coordinate: 0, lattice: Some(Lattice::new(32)) };
    let (regions, transcript) = (6usize, [0usize, 2, 1, 3, 2, 0, 1]);
    let characters: Vec<Encoded> = transcript.iter().map(|&label| entrance.admit(&field, &[vec![label]]).unwrap().remove(0)).collect();
    // One run's pressure, contiguous: the taught recording, silence over its taught characters, the held recording,
    // then silence over the generation regions (and one more region's read).
    let audio_samples = |seed: i64| (0..(regions * per_slot) as i64).map(move |n| rat(((n + seed) * 7919 % 4001) - 2000, 1 << 15));
    let schedule = |taught: usize, generate: usize| -> Vec<Rat> {
        let mut samples: Vec<Rat> = audio_samples(0).collect();
        samples.extend(std::iter::repeat_n(Rat::zero(), taught * per_slot));
        samples.extend(audio_samples(1));
        samples.extend(std::iter::repeat_n(Rat::zero(), (generate + 1) * per_slot));
        samples
    };
    // One run: the first loop taught over the transcript's first `taught` characters, the held recording, then
    // `generate` regions of generation. Returns the commits, the emitted labels and the resident.
    let run = |taught: usize, generate: usize| {
        let mut resident = reference.mount_with(&field, &current, theta.clone()).unwrap();
        let operands = carry_operands(&resident, audio);
        let wave = MatchedWave::new(operands.admittance().clone(), operands.hop().clone(), schedule(taught, generate)).unwrap();
        let clock = std::cell::Cell::new(0usize);
        let mut moment: Option<crate::hnn::port::MomentId> = None;
        let refine = |resident: &mut Resident, moment: &Option<crate::hnn::port::MomentId>, bind: Option<RecordingDeclaration>| {
            let from = clock.get() * per_slot;
            clock.set(clock.get() + 1);
            match moment {
                None => reference.refine_recorded(resident, &phases, &wave, from, bind).unwrap(),
                Some(m) => reference.refine_recorded_with(resident, m, &phases, &wave, from, bind).unwrap(),
            }
        };
        let close = |resident: &mut Resident, carry_out: bool| {
            if carry_out {
                let admitted = resident.admitted().to_vec();
                reference.close_aeon(resident, &admitted).unwrap();
            }
        };
        for n in 0..regions {
            let (id, _) = refine(&mut resident, &moment, (n == 0).then_some(bind));
            reference.discard(&mut resident, Handle::Pending(id)).unwrap();
        }
        for character in characters.iter().take(taught) {
            let (id, _) = refine(&mut resident, &moment, None);
            let (staged, _) = reference.compare(&mut resident, id, character).unwrap();
            reference.deposit(&mut resident, staged).unwrap();
            let (m, ingested) = reference.ingest(&mut resident, moment.as_ref(), character).unwrap();
            close(&mut resident, ingested.forward.carry_out);
            moment = Some(m);
        }
        // The held recording, then generation, each region one contiguous segment of the pressure.
        for _ in 0..regions {
            let (id, _) = refine(&mut resident, &moment, None);
            reference.discard(&mut resident, Handle::Pending(id)).unwrap();
        }
        let (mut emitted, mut commits, mut closes) = (Vec::new(), Vec::new(), Vec::new());
        for g in 0..generate {
            let (id, _) = refine(&mut resident, &moment, None);
            let committed = reference.commit_release(&mut resident, id, &entrance, moment.as_ref()).unwrap();
            match &committed.arrival {
                CommittedArrival::Entered { label, moment: m, ingested } => {
                    assert_eq!(ingested.forward.cells, 1, "one emission enters one cell");
                    assert_eq!(committed.release.emitted.and_then(|c| entrance.incidence().label(c)), Some(*label));
                    emitted.push(*label);
                    moment = Some(*m);
                    if ingested.forward.carry_out {
                        closes.push(g);
                    }
                    close(&mut resident, ingested.forward.carry_out);
                }
                CommittedArrival::Undeclared => assert!(committed.release.emitted.is_some()),
                CommittedArrival::Held => assert!(committed.release.emitted.is_none()),
            }
            commits.push(committed);
            // The committed slot stays open for a returned consequence; this evaluation awaits none.
            reference.discard(&mut resident, Handle::Pending(id)).unwrap();
        }
        // The recording's clock read every segment once: the cursor equals the regions read, and the recorded ring is
        // the standalone port driven by the same contiguous pressure for as many ticks.
        assert_eq!(clock.get(), 2 * regions + taught + generate);
        let ticks = clock.get() * per_slot;
        let mut port = WavePort::on_lattice(operands.clone(), 0, Lattice::new(32)).unwrap();
        let read = MatchedWave::new(operands.admittance().clone(), operands.hop().clone(), wave.samples()[..ticks].to_vec())
            .unwrap();
        for tick in port.receive(&read).unwrap() {
            assert!(tick.unwrap().closes());
        }
        let carry = resident.recording().unwrap();
        assert_eq!(carry.ticks(), ticks, "the recording's ticks are the pressure's");
        assert_eq!((carry.state(), carry.remainders()), (port.state(), port.remainders()), "the standalone port's point");
        (commits, emitted, closes)
    };
    let shown = |commits: &[crate::hnn::reference::ReleaseCommit]| -> Vec<String> {
        commits.iter().map(|c| c.release.emitted.map_or("Hold".to_string(), |class| format!("{class}"))).collect()
    };
    // The whole taught transcript, then generation over as many regions: the actual output, as it is.
    let (commits, emitted, closes) = run(transcript.len(), transcript.len());
    // The text ring (period 5) carries out once an emitted label crosses lift 10: a generated arrival closes the aeon.
    println!("generation after the whole transcript: emitted arrivals carried out at generation regions {closes:?}");
    assert_eq!(closes, vec![2], "the third emitted label crosses lift 10 and the aeon closes");
    println!("generation after the whole transcript: releases {:?}; emitted labels {emitted:?}; transcript {transcript:?}", shown(&commits));
    let fibre = edit_fibre(&emitted, &transcript);
    println!("generation after the whole transcript: edit fibre least {} with splits {:?}", fibre.least, fibre.splits);
    for split in &fibre.splits {
        assert_eq!(split.defects(), fibre.least);
        assert_eq!(split.matches + split.substitutions + split.insertions, emitted.len());
        assert_eq!(split.matches + split.substitutions + split.deletions, transcript.len());
    }
    // Generation after the first two taught characters.
    let (commits, emitted, closes) = run(2, 3);
    println!("generation after two characters: releases {:?}; emitted labels {emitted:?}; carried out at {closes:?}", shown(&commits));
    assert_eq!(closes, vec![2], "the third emitted label crosses lift 5 and the aeon closes");
}

/// **A committed release refuses before anything moves, and its guard is by the target's provenance** (R6's M3; Epime a28fa916,
/// 2a04e277). On J1's joined field:
/// - a strand whose source incidence is not the entrance's is refused before the release is read: the strand and the
///   slot are kept, and nothing is generated;
/// - a read kept from before a deposit is stale: its release is refused, and the slot stays open;
/// - once a release has entered, no slot compares against a caller's label, an earlier one included; a consequence
///   returned to a slot enters its strand and is the one target it compares against and deposits from, returned
///   once;
/// - at a boundary with nothing open or staged, a generating resident saves the same
///   consequence guard; a cold remount may not turn it into an unguarded learner.
#[test]
fn a_committed_release_refuses_before_anything_moves_and_guards_by_provenance() {
    use crate::hnn::encoding::{BoundaryIncidence, DrivenEntrance, Encoded};
    use crate::hnn::reference::CommittedArrival;
    let field = joined_recording_field();
    let (audio, text) = (1, 2);
    let current = Current::at_rest(&field);
    let entrance = DrivenEntrance::found(&field, text, BoundaryIncidence::declared(vec![1, 2, 3, 4]).unwrap()).unwrap();
    // A strand of another incidence: both sources, on a resident with no recording.
    let theta = Constitution::initial(&field, 1 << 40).unwrap();
    let phases = ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
    let reference = Reference::new(64, u64::MAX).with_reception(Reception::Carry(Absorption::Nothing));
    let mut resident = reference.mount_with(&field, &current, theta).unwrap();
    let (other, _) = reference.ingest(&mut resident, None, &super::support::encoded(&field, &[1])).unwrap();
    assert_ne!(resident.moment(&other).unwrap().incidence(), &[text][..]);
    let (slot, _) = reference.refine(&mut resident, &other, &phases).unwrap();
    assert!(matches!(
        reference.commit_release(&mut resident, slot, &entrance, Some(&other)),
        Err(HnnError::Unadmitted { reason }) if reason.contains("own source incidence")
    ));
    assert!(resident.moments().any(|m| m == other), "the strand is kept");
    reference.discard(&mut resident, Handle::Pending(slot)).expect("the slot is kept open");
    // The guard by slot, on a recorded resident: teach two characters, read one slot before generating, generate
    // until a release enters, then compare the earlier slot and a later one.
    let d = field.ring(audio).period() as usize;
    let resonator =
        ResonatorMaterial::of_parametron(&cycle(d, vec![Rat::one(); d], vec![integer(2); d]), &rat(1, 8), None).unwrap();
    let theta = Constitution::initial(&field, 1 << 40).unwrap().with_ring_resonator(&field, audio, resonator).unwrap();
    let phases = ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
    let per_slot = phases.junction_steps() - 1;
    let bind = RecordingDeclaration { ring: audio, coordinate: 0, lattice: Some(Lattice::new(32)) };
    let characters: Vec<Encoded> = [0usize, 2].iter().map(|&label| entrance.admit(&field, &[vec![label]]).unwrap().remove(0)).collect();
    let mut samples: Vec<Rat> = (0..(6 * per_slot) as i64).map(|n| rat((n * 7919 % 4001) - 2000, 1 << 15)).collect();
    samples.extend(std::iter::repeat_n(Rat::zero(), 20 * per_slot));
    let declared_opening = theta.clone();
    let mut resident = reference.mount_with(&field, &current, theta).unwrap();
    let operands = carry_operands(&resident, audio);
    let wave = MatchedWave::new(operands.admittance().clone(), operands.hop().clone(), samples).unwrap();
    let mut from = 0;
    for n in 0..6 {
        let (id, _) = reference.refine_recorded(&mut resident, &phases, &wave, from, (n == 0).then_some(bind)).unwrap();
        from += per_slot;
        reference.discard(&mut resident, Handle::Pending(id)).unwrap();
    }
    let mut moment: Option<crate::hnn::port::MomentId> = None;
    for character in &characters {
        let (id, _) = match &moment {
            None => reference.refine_recorded(&mut resident, &phases, &wave, from, None).unwrap(),
            Some(m) => reference.refine_recorded_with(&mut resident, m, &phases, &wave, from, None).unwrap(),
        };
        from += per_slot;
        let (staged, _) = reference.compare(&mut resident, id, character).unwrap();
        reference.deposit(&mut resident, staged).unwrap();
        moment = Some(reference.ingest(&mut resident, moment.as_ref(), character).unwrap().0);
    }
    let strand = moment.unwrap();
    // At this boundary (no open slot or staged deposit) a resident that has not generated saves.
    assert!(resident.continuing_state(text).is_ok(), "a resident that has not generated saves");
    // A read kept from before a deposit is stale: its release is refused, and the slot stays open.
    let (stale, _) = reference.refine_recorded_with(&mut resident, &strand, &phases, &wave, from, None).unwrap();
    from += per_slot;
    let (teaching, _) = reference.refine_recorded_with(&mut resident, &strand, &phases, &wave, from, None).unwrap();
    from += per_slot;
    let (staged, _) = reference.compare(&mut resident, teaching, &characters[0]).unwrap();
    reference.deposit(&mut resident, staged).unwrap();
    assert!(matches!(
        reference.commit_release(&mut resident, stale, &entrance, Some(&strand)),
        Err(HnnError::Unadmitted { reason }) if reason.contains("contemporary constitution")
    ));
    reference.discard(&mut resident, Handle::Pending(stale)).expect("the stale slot stays open");
    let (earlier, _) = reference.refine_recorded_with(&mut resident, &strand, &phases, &wave, from, None).unwrap();
    from += per_slot;
    let mut entered = false;
    let mut committed = Vec::new();
    for _ in 0..8 {
        let (id, _) = reference.refine_recorded_with(&mut resident, &strand, &phases, &wave, from, None).unwrap();
        from += per_slot;
        let arrival = reference.commit_release(&mut resident, id, &entrance, Some(&strand)).unwrap().arrival;
        committed.push(id);
        if let CommittedArrival::Entered { .. } = arrival {
            entered = true;
            break;
        }
    }
    assert!(entered, "a release enters within eight regions");
    let (later, _) = reference.refine_recorded_with(&mut resident, &strand, &phases, &wave, from, None).unwrap();
    // A generating resident compares no slot against a caller's label, an earlier slot included.
    for slot in [later, earlier] {
        assert!(matches!(
            reference.compare(&mut resident, slot, &characters[0]),
            Err(HnnError::Unadmitted { reason }) if reason.contains("returned to it")
        ));
    }
    // A consequence returned to the earlier slot enters its strand and is the one target it compares against.
    let returned = reference.return_consequence(&mut resident, earlier, &characters[1]).unwrap();
    if returned.forward.carry_out {
        let admitted = resident.admitted().to_vec();
        reference.close_aeon(&mut resident, &admitted).unwrap();
    }
    assert!(matches!(
        reference.compare(&mut resident, earlier, &characters[0]),
        Err(HnnError::Unadmitted { reason }) if reason.contains("returned to it")
    ));
    let (staged, _) = reference.compare(&mut resident, earlier, &characters[1]).expect("the returned consequence compares");
    reference.deposit(&mut resident, staged).expect("and deposits");
    let returned = reference.return_consequence(&mut resident, later, &characters[0]).unwrap();
    if returned.forward.carry_out {
        let admitted = resident.admitted().to_vec();
        reference.close_aeon(&mut resident, &admitted).unwrap();
    }
    assert!(matches!(
        reference.return_consequence(&mut resident, later, &characters[1]),
        Err(HnnError::Unadmitted { reason }) if reason.contains("returned once")
    ));
    // At a completed boundary the actual generating guard is retained, not reset.
    reference.discard(&mut resident, Handle::Pending(later)).unwrap();
    for id in committed {
        reference.discard(&mut resident, Handle::Pending(id)).unwrap();
    }
    let saved = resident.continuing_state(text).expect("the completed generating boundary saves its guard");
    assert!(saved.passage().unwrap().contains("generated-arrivals 1\n"));
    let restored = reference.mount_continued(&field, &current, declared_opening, &saved).unwrap();
    assert_eq!(saved, restored.continuing_state(text).unwrap());
}

/// **A measurement, not an acceptance: the wave path's amplitude against its context separation** (root's priority,
/// Epime 740639ae). On the echo read's cycle (`0 → 1 → 2 → 3 → 0`, 8 characters per pass, every region taught), at the
/// first and the last pass it reads, at each transcript region before its comparison and on the resident's own paired
/// history: the strand's moment (cells, the text ring's lift and phase), the text ring's opening storage from the
/// moment (`SourceMoment::open_storage`, the source port's injection), the receiving carrier `f`, the wave path's
/// pre-grain logits `R f` (the real parts by class), their leader against the required next class, and the wave face's
/// grain leaders. Then the separation: regions `k` and `k + 4` share their context (the same last character and the
/// same required next), so it reads the exact squared differences of their carriers against those of neighbouring
/// contexts, the rank of the four contexts' carriers, and the receiving map's image of each context contrast.
#[test]
#[ignore = "a measurement read of the wave path's separation, run explicitly"]
fn the_first_loop_wave_path_separation() {
    // The strand at the lossless boundary (modulus one), then founded off it (`Constitution::founding_transport`),
    // then founded with the declared transition moment (the pair port at offset 1).
    separation_read(false, Vec::new(), Reception::Carry(Absorption::Nothing));
    separation_read(true, Vec::new(), Reception::Carry(Absorption::Nothing));
    separation_read(true, vec![1], Reception::Carry(Absorption::Nothing));
}

fn separation_read(founded: bool, offsets: Vec<usize>, reception: Reception) {
    use crate::hnn::encoding::{BoundaryIncidence, DrivenEntrance, Encoded};
    use crate::hnn::prediction::ClassRelease;
    println!("separation: offsets {offsets:?}, reception {reception:?}");
    let field = joined_recording_field_with(offsets);
    let (audio, text) = (1, 2);
    let d = field.ring(audio).period() as usize;
    let resonator =
        ResonatorMaterial::of_parametron(&cycle(d, vec![Rat::one(); d], vec![integer(2); d]), &rat(1, 8), None).unwrap();
    let theta = Constitution::initial(&field, 1 << 40).unwrap().with_ring_resonator(&field, audio, resonator).unwrap();
    let theta = if founded {
        let modulus = theta.founding_transport(&field, text).unwrap();
        println!("separation: the text ring's transport founded at {modulus}");
        theta.with_transport(text, modulus).unwrap()
    } else {
        println!("separation: the text ring's transport at the lossless boundary 1");
        theta
    };
    let current = Current::at_rest(&field);
    let phases = ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
    let reference = Reference::new(64, u64::MAX).with_reception(reception);
    let entrance = DrivenEntrance::found(&field, text, BoundaryIncidence::declared(vec![1, 2, 3, 4]).unwrap()).unwrap();
    let per_slot = phases.junction_steps() - 1;
    let bind = RecordingDeclaration { ring: audio, coordinate: 0, lattice: Some(Lattice::new(32)) };
    let (regions, transcript, passes) = (4usize, [0usize, 1, 2, 3, 0, 1, 2, 3], 8usize);
    let characters: Vec<Encoded> = transcript.iter().map(|&label| entrance.admit(&field, &[vec![label]]).unwrap().remove(0)).collect();
    let mut samples = Vec::new();
    for _ in 0..passes {
        samples.extend((0..(regions * per_slot) as i64).map(|n| rat((n * 7919 % 4001) - 2000, 1 << 15)));
        samples.extend(std::iter::repeat_n(Rat::zero(), transcript.len() * per_slot));
    }
    samples.extend(std::iter::repeat_n(Rat::zero(), per_slot));
    let pass_ticks = (regions + transcript.len()) * per_slot;
    let mut resident = reference.mount_with(&field, &current, theta).unwrap();
    let operands = carry_operands(&resident, audio);
    let wave = MatchedWave::new(operands.admittance().clone(), operands.hop().clone(), samples).unwrap();
    let mut moment: Option<crate::hnn::port::MomentId> = None;
    let mut bound = false;
    let sq = |v: &[Rat]| -> Rat { v.iter().map(|x| x * x).sum() };
    for pass in 0..passes {
        let start = pass * pass_ticks;
        for n in 0..regions {
            let (id, _) = match &moment {
                None => reference.refine_recorded(&mut resident, &phases, &wave, start + n * per_slot, (!bound).then_some(bind)),
                Some(m) => reference.refine_recorded_with(&mut resident, m, &phases, &wave, start + n * per_slot, (!bound).then_some(bind)),
            }
            .unwrap();
            bound = true;
            reference.discard(&mut resident, Handle::Pending(id)).unwrap();
        }
        let read_now = pass == 0 || pass == passes - 1;
        let (mut wave_hits, mut combined_hits) = (0usize, 0usize);
        let mut carriers: Vec<Vec<Rat>> = Vec::new();
        let (mut interiors, mut recordings): (Vec<Vec<Rat>>, Vec<Vec<Rat>>) = (Vec::new(), Vec::new());
        let mut map_now = None;
        for (k, character) in characters.iter().enumerate() {
            let from = start + (regions + k) * per_slot;
            let (id, read) = match &moment {
                None => reference.refine_recorded(&mut resident, &phases, &wave, from, None),
                Some(m) => reference.refine_recorded_with(&mut resident, m, &phases, &wave, from, None),
            }
            .unwrap();
            {
                let required = transcript[k] + 1;
                let wave_hit = ClassRelease::of_face(&read.forward.present().unwrap().faces[0]).unwrap().emitted == Some(required);
                let combined_hit = ClassRelease::of_face(&reference.release_faces(&resident, &id).unwrap().faces[0]).unwrap().emitted == Some(required);
                wave_hits += usize::from(wave_hit);
                combined_hits += usize::from(combined_hit);
            }
            if read_now {
                let required = transcript[k] + 1;
                let bound_carrier = reference.receiving_carrier(&resident, &id).unwrap();
                let carrier = bound_carrier.carriers[0].clone();
                let map = crate::hnn::field::FieldMaterial::receiving_map(resident.constitution(), phases.ring()).unwrap().clone();
                let logits = map.apply(&carrier).unwrap();
                let real: Vec<Rat> = (0..field.alphabet()).map(|c| logits[2 * c].clone()).collect();
                let leader = (0..real.len()).max_by(|a, b| real[*a].cmp(&real[*b])).unwrap();
                let wave_release = ClassRelease::of_face(&read.forward.present().unwrap().faces[0]).unwrap();
                let (cells, storage) = match &moment {
                    Some(m) => {
                        let source = resident.moment(m).unwrap();
                        (source.cells(), source.open_storage(&field, resident.constitution(), resident.current()).unwrap()[text].clone())
                    }
                    None => (0, vec![Rat::zero(); field.ring(text).width()]),
                };
                println!(
                    "separation, pass {pass} region {k}: required {required}; moment cells {cells}, text lift {}, phases {:?}; opening storage (text) {storage:?}; carrier {carrier:?} (|f|² {}); wave logits (real) {real:?}; pre-grain leader {leader}; wave face leaders {:?}",
                    resident.current().lift()[text],
                    bound_carrier.phase,
                    sq(&carrier),
                    wave_release.leaders
                );
                carriers.push(carrier);
                map_now = Some(map);
                let interior = resident.carried().map(|carry| carry.interior(&field).storage[phases.ring()].clone()).unwrap_or_default();
                let recording = resident.recording().map(|carry| { let [u, w] = carry.state(); u.iter().chain(w).cloned().collect::<Vec<Rat>>() }).unwrap_or_default();
                interiors.push(interior);
                recordings.push(recording);
            }
            let (staged, _) = reference.compare(&mut resident, id, character).unwrap();
            reference.deposit(&mut resident, staged).unwrap();
            match &moment {
                None => moment = Some(reference.ingest(&mut resident, None, character).unwrap().0),
                Some(m) => {
                    let (_, ingested) = reference.ingest(&mut resident, Some(m), character).unwrap();
                    if ingested.forward.carry_out {
                        let admitted = resident.admitted().to_vec();
                        reference.close_aeon(&mut resident, &admitted).unwrap();
                    }
                }
            }
        }
        println!("separation, pass {pass}: next-hits, wave face {wave_hits} of 8, combined face {combined_hits} of 8");
        if read_now {
            let diff = |a: &[Rat], b: &[Rat]| -> Vec<Rat> { a.iter().zip(b).map(|(x, y)| x - y).collect() };
            for k in 0..4 {
                let same = sq(&diff(&carriers[k], &carriers[k + 4]));
                let next = sq(&diff(&carriers[k], &carriers[(k + 1) % 4]));
                println!("separation, pass {pass}: context {k}: |f_k − f_(k+4)|² {same}; |f_k − f_(k+1)|² {next}");
                // The two history carriers downstream of the open, at the same regions: the receiver ring's carried
                // interior and the recording's state.
                let interior = sq(&diff(&interiors[k], &interiors[k + 4]));
                let recording = sq(&diff(&recordings[k], &recordings[k + 4]));
                println!(
                    "separation, pass {pass}: context {k}: carried interior (receiver ring) |Δ|² {interior} of |·|² {}; recording state |Δ|² {recording} of |·|² {}",
                    sq(&interiors[k]),
                    sq(&recordings[k])
                );
            }
            let contexts: Vec<Vec<Rat>> = (0..4).map(|k| carriers[k].iter().zip(&carriers[k + 4]).map(|(a, b)| (a + b) / integer(2)).collect()).collect();
            let matrix = crate::ratio::linear::ExactRatMatrix::shaped(4, contexts[0].len(), contexts.clone()).unwrap();
            println!("separation, pass {pass}: rank of the four contexts' mean carriers {}", matrix.rank().unwrap());
            let map = map_now.as_ref().unwrap();
            for k in 0..4 {
                let contrast = diff(&contexts[k], &contexts[(k + 1) % 4]);
                let image = map.apply(&contrast).unwrap();
                println!("separation, pass {pass}: context contrast {k}−{}: |Δf|² {}, |R Δf|² {}", (k + 1) % 4, sq(&contrast), sq(&image));
            }
        }
    }
}

/// **A failed action is learned from through its returned consequence** (R6's M3, "a teaching comparison then uses
/// only an actually returned receiver consequence at its own section"). On J1's joined field a resident is taught two
/// characters, then generates one region: its release is committed and the slot stays open. The world returns the
/// actual next character, which enters the strand, and the slot that decided the emission compares against it and
/// deposits. Compared against its own emission instead, the slot is refused.
#[test]
fn a_failed_action_is_learned_from_through_its_returned_consequence() {
    use crate::hnn::encoding::{BoundaryIncidence, DrivenEntrance, Encoded};
    use crate::hnn::reference::CommittedArrival;
    let field = joined_recording_field();
    let (audio, text) = (1, 2);
    let d = field.ring(audio).period() as usize;
    let resonator =
        ResonatorMaterial::of_parametron(&cycle(d, vec![Rat::one(); d], vec![integer(2); d]), &rat(1, 8), None).unwrap();
    let theta = Constitution::initial(&field, 1 << 40).unwrap().with_ring_resonator(&field, audio, resonator).unwrap();
    let current = Current::at_rest(&field);
    let phases = ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
    let reference = Reference::new(64, u64::MAX).with_reception(Reception::Carry(Absorption::Nothing));
    let entrance = DrivenEntrance::found(&field, text, BoundaryIncidence::declared(vec![1, 2, 3, 4]).unwrap()).unwrap();
    let per_slot = phases.junction_steps() - 1;
    let bind = RecordingDeclaration { ring: audio, coordinate: 0, lattice: Some(Lattice::new(32)) };
    let label = |l: usize| -> Encoded { entrance.admit(&field, &[vec![l]]).unwrap().remove(0) };
    let mut samples: Vec<Rat> = (0..(6 * per_slot) as i64).map(|n| rat((n * 7919 % 4001) - 2000, 1 << 15)).collect();
    samples.extend(std::iter::repeat_n(Rat::zero(), 8 * per_slot));
    let mut resident = reference.mount_with(&field, &current, theta).unwrap();
    let operands = carry_operands(&resident, audio);
    let wave = MatchedWave::new(operands.admittance().clone(), operands.hop().clone(), samples).unwrap();
    let mut from = 0;
    for n in 0..6 {
        let (id, _) = reference.refine_recorded(&mut resident, &phases, &wave, from, (n == 0).then_some(bind)).unwrap();
        from += per_slot;
        reference.discard(&mut resident, Handle::Pending(id)).unwrap();
    }
    let mut moment: Option<crate::hnn::port::MomentId> = None;
    for l in [0usize, 2] {
        let (id, _) = match &moment {
            None => reference.refine_recorded(&mut resident, &phases, &wave, from, None).unwrap(),
            Some(m) => reference.refine_recorded_with(&mut resident, m, &phases, &wave, from, None).unwrap(),
        };
        from += per_slot;
        let (staged, _) = reference.compare(&mut resident, id, &label(l)).unwrap();
        reference.deposit(&mut resident, staged).unwrap();
        moment = Some(reference.ingest(&mut resident, moment.as_ref(), &label(l)).unwrap().0);
    }
    let strand = moment.unwrap();
    // Two actions, each returned: the text ring (period 5) carries out on the way, and the aeon closes.
    let mut closes = 0;
    let mut close = |resident: &mut Resident, carry_out: bool| {
        if carry_out {
            let admitted = resident.admitted().to_vec();
            reference.close_aeon(resident, &admitted).unwrap();
            closes += 1;
        }
    };
    for _ in 0..2 {
        // The action: one generated region, its release committed, the slot kept open.
        let (action, _) = reference.refine_recorded_with(&mut resident, &strand, &phases, &wave, from, None).unwrap();
        from += per_slot;
        let committed = reference.commit_release(&mut resident, action, &entrance, Some(&strand)).unwrap();
        let emitted = match &committed.arrival {
            CommittedArrival::Entered { label, ingested, .. } => {
                close(&mut resident, ingested.forward.carry_out);
                Some(*label)
            }
            _ => None,
        };
        // The world returns the actual next character, different from the emission.
        let actual = (0..4).find(|l| Some(*l) != emitted).unwrap();
        println!("failed action: emitted {emitted:?}, the world returned {actual}");
        if let Some(e) = emitted {
            assert!(matches!(
                reference.compare(&mut resident, action, &label(e)),
                Err(HnnError::Unadmitted { reason }) if reason.contains("returned to it")
            ), "the slot is not graded against its own emission");
        }
        let commit = resident.constitution().commit();
        let returned = reference.return_consequence(&mut resident, action, &label(actual)).unwrap();
        close(&mut resident, returned.forward.carry_out);
        let (staged, compared) = reference.compare(&mut resident, action, &label(actual)).unwrap();
        assert!(!compared.deposit.loci().is_empty(), "the returned consequence reaches the material");
        let map = crate::hnn::field::FieldMaterial::receiving_map(resident.constitution(), phases.ring()).cloned();
        let deposited = reference.deposit(&mut resident, staged).unwrap();
        assert_ne!(resident.constitution().commit(), commit, "the failed action's comparison is published");
        let landed: Vec<String> = deposited
            .deposit
            .steps
            .iter()
            .filter(|(locus, step)| !deposited.deposit.vanished.contains(&(*locus, step.family)))
            .map(|(locus, step)| format!("{locus:?}/{:?}", step.family))
            .collect();
        println!("failed action: landed {landed:?}");
        assert!(!landed.is_empty(), "a step lands");
        assert_ne!(
            crate::hnn::field::FieldMaterial::receiving_map(resident.constitution(), phases.ring()).cloned(),
            map,
            "the receiving map moves"
        );
    }
    // Lift 2 + four arrivals crosses the text ring's period once; the deposit after the close is the successor's.
    assert_eq!(closes, 1, "one aeon closed between the actions and their returns");
}

/// **A held or undeclared first response is corrected by its returned consequence** (R6's M3; root's physics finding
/// f2827e43, Epime 51a05d13). On J1's joined field, pressure-only reads (no strand) are committed through an exterior
/// codec that declares a label for class 1 only, until one releases nothing (a hold) or a class with no declared label
/// (on this fixture the strandless reads lead at class 4 from the first); that committed action enters nothing and
/// moves neither the strands nor the recording point. It compares against no caller label. The world's return then founds its strand,
/// a target of another class is refused, and the bound target compares and deposits, moving the receiving map. No
/// answer is required before the correction.
#[test]
fn a_held_first_response_is_corrected_by_its_returned_consequence() {
    use crate::hnn::encoding::{BoundaryIncidence, DrivenEntrance, Encoded};
    use crate::hnn::reference::CommittedArrival;
    let field = joined_recording_field();
    let (audio, text) = (1, 2);
    let d = field.ring(audio).period() as usize;
    let resonator =
        ResonatorMaterial::of_parametron(&cycle(d, vec![Rat::one(); d], vec![integer(2); d]), &rat(1, 8), None).unwrap();
    let theta = Constitution::initial(&field, 1 << 40).unwrap().with_ring_resonator(&field, audio, resonator).unwrap();
    let current = Current::at_rest(&field);
    let phases = ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
    let reference = Reference::new(64, u64::MAX).with_reception(Reception::Carry(Absorption::Nothing));
    let entrance = DrivenEntrance::found(&field, text, BoundaryIncidence::declared(vec![1, 2, 3, 4]).unwrap()).unwrap();
    // The acting codec declares a label for class 1 only: a release of any other class is undeclared.
    let narrow = DrivenEntrance::found(&field, text, BoundaryIncidence::declared(vec![1]).unwrap()).unwrap();
    let per_slot = phases.junction_steps() - 1;
    let bind = RecordingDeclaration { ring: audio, coordinate: 0, lattice: Some(Lattice::new(32)) };
    let label = |l: usize| -> Encoded { entrance.admit(&field, &[vec![l]]).unwrap().remove(0) };
    let close = |resident: &mut Resident, carry_out: bool| {
        if carry_out {
            let admitted = resident.admitted().to_vec();
            reference.close_aeon(resident, &admitted).unwrap();
        }
    };
    let mut samples: Vec<Rat> = (0..(6 * per_slot) as i64).map(|n| rat((n * 7919 % 4001) - 2000, 1 << 15)).collect();
    samples.extend(std::iter::repeat_n(Rat::zero(), 40 * per_slot));
    let mut resident = reference.mount_with(&field, &current, theta).unwrap();
    let operands = carry_operands(&resident, audio);
    let wave = MatchedWave::new(operands.admittance().clone(), operands.hop().clone(), samples).unwrap();
    let mut from = 0;
    for n in 0..6 {
        let (id, _) = reference.refine_recorded(&mut resident, &phases, &wave, from, (n == 0).then_some(bind)).unwrap();
        from += per_slot;
        reference.discard(&mut resident, Handle::Pending(id)).unwrap();
    }
    // Strandless reads, each committed, until one enters nothing.
    let mut held = None;
    for _ in 0..32 {
        let (slot, _) = reference.refine_recorded(&mut resident, &phases, &wave, from, None).unwrap();
        from += per_slot;
        let strands = resident.moments().count();
        let point = resident.recording().cloned();
        let committed = reference.commit_release(&mut resident, slot, &narrow, None).unwrap();
        match committed.arrival {
            CommittedArrival::Entered { ingested, .. } => {
                close(&mut resident, ingested.forward.carry_out);
                reference.discard(&mut resident, Handle::Pending(slot)).unwrap();
            }
            arrival => {
                assert_eq!(resident.moments().count(), strands, "a held or undeclared response founds no strand");
                assert_eq!(resident.recording().cloned(), point, "and moves no recording point");
                println!("held control: a strandless commit released {arrival:?}");
                held = Some(slot);
                break;
            }
        }
    }
    let slot = held.expect("a strandless commit holds or releases an undeclared class within thirty-two regions");
    // Committed, with nothing returned: no caller label is compared.
    assert!(matches!(
        reference.compare(&mut resident, slot, &label(2)),
        Err(HnnError::Unadmitted { reason }) if reason.contains("returned to it")
    ));
    // The world's return founds the slot's strand; a target of another class is refused; the bound one compares.
    let strands = resident.moments().count();
    let returned = reference.return_consequence(&mut resident, slot, &label(2)).expect("the return founds the strand");
    assert_eq!(resident.moments().count(), strands + 1, "one strand founded by the return");
    close(&mut resident, returned.forward.carry_out);
    assert!(matches!(
        reference.compare(&mut resident, slot, &label(1)),
        Err(HnnError::Unadmitted { reason }) if reason.contains("returned to it")
    ));
    let (staged, _) = reference.compare(&mut resident, slot, &label(2)).expect("the bound target compares");
    let map = crate::hnn::field::FieldMaterial::receiving_map(resident.constitution(), phases.ring()).cloned();
    reference.deposit(&mut resident, staged).unwrap();
    assert_ne!(
        crate::hnn::field::FieldMaterial::receiving_map(resident.constitution(), phases.ring()).cloned(),
        map,
        "the held response's correction moves the receiving map"
    );
}

/// **A release is one action on its slot's own strand, and a returned consequence is its slot's window** (R6's M3; Epime
/// c7b9d5f5, e81144b6). On J1's joined field:
/// - a slot's release commits once: a second commit is refused with the strand unchanged;
/// - a slot whose consequence has returned commits no release;
/// - a release enters only its slot's own strand: another compatible strand is refused;
/// - a read with no strand founds one by its emission, bound to the slot, and the consequence returns there;
/// - a return's window is the slot's one receiving phase: a six-cell passage is refused before anything moves, and the
///   bound cell is counted in the resident's state bits.
#[test]
fn a_release_is_one_action_on_its_own_strand_and_its_return_is_its_window() {
    use crate::hnn::encoding::{BoundaryIncidence, DrivenEntrance, Encoded};
    use crate::hnn::reference::CommittedArrival;
    let field = joined_recording_field();
    let (audio, text) = (1, 2);
    let d = field.ring(audio).period() as usize;
    let resonator =
        ResonatorMaterial::of_parametron(&cycle(d, vec![Rat::one(); d], vec![integer(2); d]), &rat(1, 8), None).unwrap();
    let theta = Constitution::initial(&field, 1 << 40).unwrap().with_ring_resonator(&field, audio, resonator).unwrap();
    let current = Current::at_rest(&field);
    let phases = ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
    let reference = Reference::new(64, u64::MAX).with_reception(Reception::Carry(Absorption::Nothing));
    let entrance = DrivenEntrance::found(&field, text, BoundaryIncidence::declared(vec![1, 2, 3, 4]).unwrap()).unwrap();
    let per_slot = phases.junction_steps() - 1;
    let bind = RecordingDeclaration { ring: audio, coordinate: 0, lattice: Some(Lattice::new(32)) };
    let label = |l: usize| -> Encoded { entrance.admit(&field, &[vec![l]]).unwrap().remove(0) };
    let close = |resident: &mut Resident, carry_out: bool| {
        if carry_out {
            let admitted = resident.admitted().to_vec();
            reference.close_aeon(resident, &admitted).unwrap();
        }
    };
    let mut samples: Vec<Rat> = (0..(6 * per_slot) as i64).map(|n| rat((n * 7919 % 4001) - 2000, 1 << 15)).collect();
    samples.extend(std::iter::repeat_n(Rat::zero(), 24 * per_slot));
    let mut resident = reference.mount_with(&field, &current, theta).unwrap();
    let operands = carry_operands(&resident, audio);
    let wave = MatchedWave::new(operands.admittance().clone(), operands.hop().clone(), samples).unwrap();
    let mut from = 0;
    for n in 0..6 {
        let (id, _) = reference.refine_recorded(&mut resident, &phases, &wave, from, (n == 0).then_some(bind)).unwrap();
        from += per_slot;
        reference.discard(&mut resident, Handle::Pending(id)).unwrap();
    }
    // A pressure-only read founds a strand by its emission; the consequence returns there.
    let (first, _) = reference.refine_recorded(&mut resident, &phases, &wave, from, None).unwrap();
    from += per_slot;
    let committed = reference.commit_release(&mut resident, first, &entrance, None).unwrap();
    let strand = match &committed.arrival {
        CommittedArrival::Entered { moment, ingested, label: emitted } => {
            close(&mut resident, ingested.forward.carry_out);
            println!("lifecycle: the first read's emission {emitted} founded its strand");
            *moment
        }
        other => panic!("the fixture's first transcript region releases a declared class: {other:?}"),
    };
    // Committed once: a second commit is refused, the strand unchanged.
    let cells = resident.moment(&strand).unwrap().cells();
    assert!(matches!(
        reference.commit_release(&mut resident, first, &entrance, None),
        Err(HnnError::Unadmitted { reason }) if reason.contains("committed once")
    ));
    assert_eq!(resident.moment(&strand).unwrap().cells(), cells, "nothing entered");
    // A fork before the return keeps the founded strand reachable: the founded handle is reissued with its slot by the
    // fork's one join, so the fork's return enters the fork's strand and compares there; the origin is untouched.
    let mut fork = resident.fork().unwrap();
    let forked = fork.reissued(first).unwrap();
    let returned = reference.return_consequence(&mut fork, forked, &label(1)).expect("the fork's return reaches its strand");
    close(&mut fork, returned.forward.carry_out);
    reference.compare(&mut fork, forked, &label(1)).expect("and compares on the fork");
    assert_eq!(resident.moment(&strand).unwrap().cells(), cells, "the origin's strand is untouched");
    let returned = reference.return_consequence(&mut resident, first, &label(1)).unwrap();
    close(&mut resident, returned.forward.carry_out);
    let (staged, _) = reference.compare(&mut resident, first, &label(1)).expect("the founded strand's return compares");
    reference.deposit(&mut resident, staged).unwrap();
    // A slot whose consequence returned commits no release.
    let (next, _) = reference.refine_recorded_with(&mut resident, &strand, &phases, &wave, from, None).unwrap();
    from += per_slot;
    let returned = reference.return_consequence(&mut resident, next, &label(2)).unwrap();
    close(&mut resident, returned.forward.carry_out);
    assert!(matches!(
        reference.commit_release(&mut resident, next, &entrance, Some(&strand)),
        Err(HnnError::Unadmitted { reason }) if reason.contains("consequence returned")
    ));
    reference.discard(&mut resident, Handle::Pending(next)).unwrap();
    // A release enters only its slot's own strand.
    let (other, ingested) = reference.ingest(&mut resident, None, &label(3)).unwrap();
    close(&mut resident, ingested.forward.carry_out);
    let (slot, _) = reference.refine_recorded_with(&mut resident, &strand, &phases, &wave, from, None).unwrap();
    from += per_slot;
    let cells = resident.moment(&other).unwrap().cells();
    assert!(matches!(
        reference.commit_release(&mut resident, slot, &entrance, Some(&other)),
        Err(HnnError::Unadmitted { reason }) if reason.contains("own strand")
    ));
    assert_eq!(resident.moment(&other).unwrap().cells(), cells, "nothing entered the other strand");
    // A return of another source incidence is refused before anything moves (one admission for both arrivals).
    let foreign = super::support::encoded(&field, &[1]);
    let cells = resident.moment(&strand).unwrap().cells();
    assert!(matches!(
        reference.return_consequence(&mut resident, slot, &foreign),
        Err(HnnError::Unadmitted { reason }) if reason.contains("own source incidence")
    ));
    assert_eq!(resident.moment(&strand).unwrap().cells(), cells, "nothing entered");
    // A return's window is the slot's one receiving phase: a six-cell passage is refused before anything moves.
    let passage = entrance.admit(&field, &[vec![0, 1, 2, 3, 0, 1]]).unwrap().remove(0);
    let cells = resident.moment(&strand).unwrap().cells();
    assert!(matches!(
        reference.return_consequence(&mut resident, slot, &passage),
        Err(HnnError::Unadmitted { reason }) if reason.contains("one cell")
    ));
    assert_eq!(resident.moment(&strand).unwrap().cells(), cells, "nothing entered");
    let bits = resident.state_bits();
    let slot_bits = resident.pending_bits(slot).unwrap();
    let consequence = label(0);
    let returned = reference.return_consequence(&mut resident, slot, &consequence).unwrap();
    close(&mut resident, returned.forward.carry_out);
    assert!(resident.state_bits() > bits, "the bound consequence is counted");
    // The slot retains the consequence as the compare consumes it, its classes and its one target phase from the
    // slot's anchor, and counts exactly those: each class by its value's bits and its unit denominator's, the branch's,
    // and each phase by its numerator's and denominator's.
    let (classes, read) = resident.returned_target(slot).unwrap();
    assert_eq!(classes, consequence.cells());
    assert_eq!(read.phases.len(), 1, "one receiving phase");
    let class = consequence.cells()[0].class();
    assert_eq!(
        resident.pending_bits(slot).unwrap() - slot_bits,
        u64::from(usize::BITS - class.leading_zeros())
            + 1
            + read.branch.bits()
            + read.phases.iter().map(|x| x.numer().bits() + x.denom().bits()).sum::<u64>(),
        "the slot's census grows by exactly the bound target"
    );
    // A slot with no strand whose response entered nothing (here a pressure-only read not acted on; a held or
    // undeclared release is the same slot with its action spent): its returned consequence founds its strand, and the
    // slot compares and deposits against it.
    let (passive, _) = reference.refine_recorded(&mut resident, &phases, &wave, from, None).unwrap();
    let strands = resident.moments().count();
    let returned = reference.return_consequence(&mut resident, passive, &label(2)).expect("the consequence founds the strand");
    assert_eq!(resident.moments().count(), strands + 1, "one strand founded");
    close(&mut resident, returned.forward.carry_out);
    // One use: the slot's consequence returned once, and the slot commits no release after it.
    let strands = resident.moments().count();
    assert!(matches!(
        reference.return_consequence(&mut resident, passive, &label(2)),
        Err(HnnError::Unadmitted { reason }) if reason.contains("returned once")
    ));
    assert!(matches!(
        reference.commit_release(&mut resident, passive, &entrance, None),
        Err(HnnError::Unadmitted { reason }) if reason.contains("consequence returned")
    ));
    assert_eq!(resident.moments().count(), strands, "no second strand founded");
    let (staged, _) = reference.compare(&mut resident, passive, &label(2)).expect("and compares against it");
    // The correction reaches the material: the receiving map moves at the deposit.
    let map = crate::hnn::field::FieldMaterial::receiving_map(resident.constitution(), phases.ring()).cloned();
    reference.deposit(&mut resident, staged).unwrap();
    assert_ne!(
        crate::hnn::field::FieldMaterial::receiving_map(resident.constitution(), phases.ring()).cloned(),
        map,
        "the founded return's correction moves the receiving map"
    );
}
