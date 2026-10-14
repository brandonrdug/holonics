//! Card-independent checks of the actual immutable law selection on native packets.
use super::super::native_tests::{fixture_channels, station_seed};
use super::*;
use holonics::hnn::encoding::{BoundaryIncidence, DrivenEntrance};
use holonics::hnn::physical::PhysicalReceiver;
use holonics::hnn::physical::contact::{
    RecordedPhysicalCohortMember, receive_recorded_physical_cohort_blind,
};
use holonics::hnn::wave::MatchedWave;
use holonics::hnn::word::realization::{PhysicalSectionImage, PhysicalSectionPreparationKey};
use holonics::hnn::word::variation::{
    ConditionalColumnImage, ConditionalColumnRealization, ConditionalColumnTick,
};
use holonics::ratio::rat;

#[derive(Default)]
struct HostLawProbe {
    plans: Vec<resident::ResidentLaw<'static>>,
    keys: Vec<PhysicalSectionPreparationKey>,
    inputs: Vec<Vec<Rat>>,
    stats: StageAccounting,
    acknowledgements: usize,
}
impl ConditionalColumnRealization for HostLawProbe {
    fn invalidate(&mut self) {
        self.plans.clear();
        self.keys.clear();
    }
    fn advance(
        &mut self,
        _: &ConditionalColumnTick<'_>,
    ) -> Result<ConditionalColumnImage, HnnError> {
        panic!("a complete native cohort never falls back to a tick adapter")
    }
    fn realizes_physical_cohorts(&self) -> bool {
        true
    }
    fn prepare_physical_cohort(
        &mut self,
        packets: &[&PhysicalSectionPacket<'_>],
    ) -> Result<(), HnnError> {
        self.plans.clear();
        self.inputs.clear();
        self.keys = packets.iter().map(|p| p.preparation_key()).collect();
        for packet in packets {
            let plan = resident::ResidentLaw::compiled_or_reused(
                packet,
                resident::Descriptor::of(packet)?,
                self.plans.iter(),
                &mut self.stats,
            )?;
            // The shared reset image has no initial mutable source/current/J/E.
            for (slot, _) in &plan.program.inputs {
                let value = plan.program.initial[*slot as usize];
                assert!(integer_from_wire(value.n).is_zero());
                assert_eq!(integer_from_wire(value.d), BigInt::one());
            }
            self.inputs.push(
                plan.program
                    .inputs
                    .iter()
                    .filter_map(|(_, binding)| {
                        matches!(binding, resident::Ingress::Pressure(_))
                            .then(|| binding.read(packet).cloned())
                    })
                    .collect::<Result<Vec<_>, _>>()?,
            );
            self.plans.push(plan);
        }
        Ok(())
    }
    fn additional_bits(&self) -> Result<u64, HnnError> {
        // Only host laws exist in this CPU control. Charge full views, including
        // wire staging, even when immutable storage is shared. No Card is opened.
        self.plans.iter().try_fold(0u64, |total, plan| {
            total
                .checked_add(
                    plan.program
                        .bytes()?
                        .checked_mul(24)
                        .and_then(|b| b.checked_add(plan.program.host_bits))
                        .and_then(|b| b.checked_add(plan.descriptor_bits))
                        .ok_or(HnnError::CountOverflow)?,
                )
                .ok_or(HnnError::CountOverflow)
        })
    }
    fn execute_physical_cohort(
        &mut self,
        packets: &[&PhysicalSectionPacket<'_>],
    ) -> Result<Vec<PhysicalSectionImage>, HnnError> {
        for (key, packet) in self.keys.iter().zip(packets) {
            assert!(key.matches(packet));
        }
        for (index, packet) in packets.iter().enumerate() {
            assert!(
                packets[..index]
                    .iter()
                    .all(|other| !packet.preparation_key().matches(other))
            );
        }
        // This explicit CPU reference exists only in the control. The product
        // device implementation consumes the shared law through its actual graph.
        packets.iter().map(|p| p.reference_image()).collect()
    }
    fn acknowledge_physical_cohort(&mut self) {
        self.acknowledgements += 1;
    }
}

#[test]
fn native_cohort_shares_scrubbed_numerical_law_with_fresh_pressure_and_private_issuances() {
    let (field, theta, current, recording) = fixture_channels(1);
    let receiver = field.receivers()[0].clone();
    let ticks = holonics::hnn::ReceivingPhases::declare(&field, &theta, &current, &receiver)
        .unwrap()
        .junction_steps();
    let wave = MatchedWave::new(
        integer(2),
        field.step().clone(),
        (0..2 * ticks).map(|k| rat((k % 3 + 1) as i64, 7)).collect(),
    )
    .unwrap();
    let changed = MatchedWave::new(
        integer(2),
        field.step().clone(),
        (0..2 * ticks).map(|k| rat((k % 3 + 5) as i64, 7)).collect(),
    )
    .unwrap();
    let seed = station_seed(&field, theta, current, recording, &wave);
    let mut a = PhysicalReceiver::from_resident(&field, seed.resident().fork().unwrap()).unwrap();
    let mut b = PhysicalReceiver::from_resident(&field, seed.resident().fork().unwrap()).unwrap();
    let entrance =
        DrivenEntrance::found(&field, 1, BoundaryIncidence::declared(vec![0, 1]).unwrap()).unwrap();
    let empty = entrance
        .admit(&field, &[vec![1, 0]])
        .unwrap()
        .remove(0)
        .part(0..0)
        .unwrap();
    let mut probe = HostLawProbe::default();
    let receipts = receive_recorded_physical_cohort_blind(
        vec![
            RecordedPhysicalCohortMember::supplied(&mut a, &empty, &receiver, &wave, ticks),
            RecordedPhysicalCohortMember::supplied(&mut b, &empty, &receiver, &changed, ticks),
        ],
        &mut probe,
    )
    .unwrap();
    assert!(receipts.iter().all(|r| r.closes()));
    assert_eq!(probe.stats.compilations, 1);
    assert_eq!(probe.stats.shared_law_reuses, 1);
    assert_eq!(probe.acknowledgements, 1);
    assert!(Rc::ptr_eq(&probe.plans[0].section, &probe.plans[1].section));
    assert!(Rc::ptr_eq(&probe.plans[0].outputs, &probe.plans[1].outputs));
    assert!(Rc::ptr_eq(&probe.plans[0].program, &probe.plans[1].program));
    assert!(!probe.inputs[0].is_empty());
    assert_ne!(probe.inputs[0], probe.inputs[1]);
    assert_ne!(a.resident().carried(), b.resident().carried());
}

#[test]
fn native_cohort_keeps_different_full_descriptors_in_separate_numerical_laws() {
    let (fa, ta, ca, ra) = fixture_channels(1);
    let (fb, tb, cb, rb) = fixture_channels(2);
    let da = fa.receivers()[0].clone();
    let db = fb.receivers()[0].clone();
    let ticks = holonics::hnn::ReceivingPhases::declare(&fa, &ta, &ca, &da)
        .unwrap()
        .junction_steps();
    let wave = MatchedWave::new(
        integer(2),
        fa.step().clone(),
        (0..2 * ticks).map(|k| rat((k % 3 + 1) as i64, 7)).collect(),
    )
    .unwrap();
    let mut a = station_seed(&fa, ta, ca, ra, &wave);
    let mut b = station_seed(&fb, tb, cb, rb, &wave);
    let ea = DrivenEntrance::found(&fa, 1, BoundaryIncidence::declared(vec![0, 1]).unwrap())
        .unwrap()
        .admit(&fa, &[vec![1, 0]])
        .unwrap()
        .remove(0)
        .part(0..0)
        .unwrap();
    let eb = DrivenEntrance::found(&fb, 1, BoundaryIncidence::declared(vec![0, 1]).unwrap())
        .unwrap()
        .admit(&fb, &[vec![1, 0]])
        .unwrap()
        .remove(0)
        .part(0..0)
        .unwrap();
    let mut probe = HostLawProbe::default();
    let receipts = receive_recorded_physical_cohort_blind(
        vec![
            RecordedPhysicalCohortMember::supplied(&mut a, &ea, &da, &wave, ticks),
            RecordedPhysicalCohortMember::supplied(&mut b, &eb, &db, &wave, ticks),
        ],
        &mut probe,
    )
    .unwrap();
    assert!(receipts.iter().all(|r| r.closes()));
    assert_eq!(probe.stats.compilations, 2);
    assert_eq!(probe.stats.shared_law_reuses, 0);
    assert_eq!(probe.acknowledgements, 1);
    assert!(!Rc::ptr_eq(
        &probe.plans[0].program,
        &probe.plans[1].program
    ));
}
