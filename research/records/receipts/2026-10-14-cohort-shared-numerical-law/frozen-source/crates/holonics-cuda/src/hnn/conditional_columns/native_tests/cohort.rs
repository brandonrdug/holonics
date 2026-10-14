//! Actual native all-member publication, with the reference confined to this control.
use super::*;
use holonics::hnn::physical::contact::{
    RecordedContactBlindReception, RecordedPhysicalCohortMember,
    receive_recorded_physical_cohort_blind,
};
use holonics::hnn::word::realization::{PhysicalSectionImage, PhysicalSectionPacket};

mod stations;

#[derive(Clone, Copy)]
enum Fault {
    None,
    ForeignSecond,
    NegativeSecondRadius,
    Reordered,
    ReturnedError,
}

struct CheckedCohort<'c> {
    device: super::super::physical::NativePhysicalSections<'c>,
    fault: Fault,
    attempts: usize,
    acknowledgements: usize,
}
impl ConditionalColumnRealization for CheckedCohort<'_> {
    fn advance(
        &mut self,
        _: &ConditionalColumnTick<'_>,
    ) -> Result<ConditionalColumnImage, HnnError> {
        panic!("a native cohort never falls back to per-tick realization")
    }
    fn additional_bits(&self) -> Result<u64, HnnError> {
        self.device.additional_bits()
    }
    fn invalidate(&mut self) {
        self.device.invalidate();
    }
    fn realizes_physical_cohorts(&self) -> bool {
        true
    }
    fn prepare_physical_cohort(
        &mut self,
        packets: &[&PhysicalSectionPacket<'_>],
    ) -> Result<(), HnnError> {
        assert_eq!(packets.len(), 2);
        assert!(packets.iter().all(|p| p.station_plan().is_none()));
        assert!(!packets[0].preparation_key().matches(packets[1]));
        self.device.prepare_physical_cohort(packets)?;
        assert!(self.device.additional_bits()? > 0);
        Ok(())
    }
    fn execute_physical_cohort(
        &mut self,
        packets: &[&PhysicalSectionPacket<'_>],
    ) -> Result<Vec<PhysicalSectionImage>, HnnError> {
        self.attempts += 1;
        let references = packets
            .iter()
            .map(|p| p.reference_image())
            .collect::<Result<Vec<_>, _>>()?;
        let mut images = self.device.execute_physical_cohort(packets)?;
        assert!(!self.device.is_available(), "Resident ACK is still owed");
        for (actual, reference) in images.iter().zip(&references) {
            let a = &actual.output;
            let b = &reference.output;
            assert_eq!(a.end, b.end);
            assert_eq!(a.remainders, b.remainders);
            assert_eq!(a.resonators, b.resonators);
            assert_eq!(a.last_crossing, b.last_crossing);
            assert_eq!(a.last_partings, b.last_partings);
            assert_eq!(a.balance, b.balance);
            assert_eq!(a.field_balance, b.field_balance);
            assert_eq!(a.circulation, b.circulation);
            assert_eq!(a.columns, b.columns);
        }
        match self.fault {
            Fault::None => {}
            Fault::ForeignSecond => {
                images[1] = packets[0].image(images[1].output.clone());
            }
            Fault::NegativeSecondRadius => {
                images[1].output.columns.radii[0][0] = -integer(1);
            }
            Fault::Reordered => images.swap(0, 1),
            Fault::ReturnedError => {
                return Err(HnnError::Unadmitted {
                    reason: "test refusal after both genuine GPU images and before native import",
                });
            }
        }
        Ok(images)
    }
    fn acknowledge_physical_cohort(&mut self) {
        assert!(!self.device.is_available());
        self.device.acknowledge_physical_cohort();
        assert!(self.device.is_available());
        self.acknowledgements += 1;
    }
}

fn compare_receipt(a: &RecordedContactBlindReception, b: &RecordedContactBlindReception) {
    assert!(a.closes() && b.closes());
    assert_eq!(a.opening, b.opening);
    assert_eq!(a.opening_split, b.opening_split);
    assert_eq!(a.opening_error, b.opening_error);
    // The resident section retains its native fold, while the explicit host
    // reference may hold every tick. Compare their existing common reading.
    assert_eq!(a.balances.len(), b.balances.len());
    assert_eq!(a.balances.reading(), b.balances.reading());
    assert_eq!(a.word, b.word);
    assert_eq!(a.carry, b.carry);
    assert_eq!(a.recording, b.recording);
    assert_eq!(a.full_ticks, b.full_ticks);
    assert_eq!(a.input, b.input);
    assert_eq!(a.variation.column_ticks, b.variation.column_ticks);
    assert_eq!(a.variation.words, b.variation.words);
    assert_eq!(a.variation.next_tick, b.variation.next_tick);
}

fn compare_continuation(a: &PhysicalReceiver<'_>, b: &PhysicalReceiver<'_>) {
    assert_eq!(a.current(), b.current());
    assert_eq!(a.constitution(), b.constitution());
    assert_eq!(a.resident().carried(), b.resident().carried());
    assert_eq!(a.resident().recording(), b.resident().recording());
    let a = a.resident().held_contact_variation().unwrap();
    let b = b.resident().held_contact_variation().unwrap();
    assert_eq!(a.columns(), b.columns());
    assert_eq!(a.column_radii(), b.column_radii());
}

#[test]
#[ignore = "requires an NVIDIA GPU and the single native lease"]
fn gpu_native_physical_cohort_publishes_supplied_free_and_reused_current_together() {
    let card = Card::open(0).unwrap();
    let (field, theta, current, recording) = fixture();
    let receiver = field.receivers()[0].clone();
    let ticks = holonics::hnn::ReceivingPhases::declare(&field, &theta, &current, &receiver)
        .unwrap()
        .junction_steps();
    let wave = MatchedWave::new(
        integer(2),
        field.step().clone(),
        (0..2 * ticks).map(|k| rat((k as i64 % 3) + 1, 7)).collect(),
    )
    .unwrap();
    let changed = MatchedWave::new(
        integer(2),
        field.step().clone(),
        (0..2 * ticks).map(|k| rat((k as i64 % 3) + 5, 7)).collect(),
    )
    .unwrap();
    let seed = station_seed(&field, theta, current, recording, &wave);
    let entrance =
        DrivenEntrance::found(&field, 1, BoundaryIncidence::declared(vec![0, 1]).unwrap()).unwrap();
    let empty = entrance
        .admit(&field, &[vec![1, 0]])
        .unwrap()
        .remove(0)
        .part(0..0)
        .unwrap();
    let make = || PhysicalReceiver::from_resident(&field, seed.resident().fork().unwrap()).unwrap();
    let mut hosts = [make(), make()];
    let mut devices = [make(), make()];
    let mut backend = CheckedCohort {
        device: super::super::physical::NativePhysicalSections::new(&card),
        fault: Fault::None,
        attempts: 0,
        acknowledgements: 0,
    };
    let expected = hosts
        .iter_mut()
        .zip([&wave, &changed])
        .map(|(host, wave)| {
            host.receive_recorded_contact_continuing_blind(&empty, &receiver, wave, ticks)
                .unwrap()
        })
        .collect::<Vec<_>>();
    let [a, b] = &mut devices;
    let actual = receive_recorded_physical_cohort_blind(
        vec![
            RecordedPhysicalCohortMember::supplied(a, &empty, &receiver, &wave, ticks),
            RecordedPhysicalCohortMember::supplied(b, &empty, &receiver, &changed, ticks),
        ],
        &mut backend,
    )
    .unwrap();
    for ((host, device), (a, b)) in hosts.iter().zip(&devices).zip(expected.iter().zip(&actual)) {
        compare_receipt(a, b);
        compare_continuation(host, device);
    }
    assert_eq!(backend.device.stages.resident_builds, 1);

    // Another actual opening/issuance and changed pressure reuse this composite
    // supplied graph; these are fresh native Members, not replayed images.
    let mut fresh_hosts = [make(), make()];
    let mut fresh_devices = [make(), make()];
    let expected = fresh_hosts
        .iter_mut()
        .zip([&changed, &wave])
        .map(|(host, wave)| {
            host.receive_recorded_contact_continuing_blind(&empty, &receiver, wave, ticks)
                .unwrap()
        })
        .collect::<Vec<_>>();
    let [a, b] = &mut fresh_devices;
    let actual = receive_recorded_physical_cohort_blind(
        vec![
            RecordedPhysicalCohortMember::supplied(a, &empty, &receiver, &changed, ticks),
            RecordedPhysicalCohortMember::supplied(b, &empty, &receiver, &wave, ticks),
        ],
        &mut backend,
    )
    .unwrap();
    for ((host, device), (a, b)) in fresh_hosts
        .iter()
        .zip(&fresh_devices)
        .zip(expected.iter().zip(&actual))
    {
        compare_receipt(a, b);
        compare_continuation(host, device);
    }
    assert_eq!(backend.device.stages.resident_builds, 1);
    assert_eq!(backend.device.stages.resident_reuses, 1);
    assert_eq!(backend.device.stages.compilations, 1);
    assert_eq!(backend.device.stages.law_reuses, 3);
    assert_eq!(backend.device.stages.shared_law_reuses, 1);

    let expected = hosts
        .iter_mut()
        .map(|host| {
            host.receive_recorded_contact_free(&empty, &receiver)
                .unwrap()
        })
        .collect::<Vec<_>>();
    let [a, b] = &mut devices;
    let actual = receive_recorded_physical_cohort_blind(
        vec![
            RecordedPhysicalCohortMember::free(a, &empty, &receiver),
            RecordedPhysicalCohortMember::free(b, &empty, &receiver),
        ],
        &mut backend,
    )
    .unwrap();
    for ((host, device), (a, b)) in hosts.iter().zip(&devices).zip(expected.iter().zip(&actual)) {
        compare_receipt(a, b);
        compare_continuation(host, device);
    }
    assert_eq!(backend.attempts, 3);
    assert_eq!(backend.acknowledgements, 3);
    assert_eq!(backend.device.completed_sections, 6);
    assert_eq!(backend.device.stages.compilations, 2);
    assert_eq!(backend.device.stages.shared_law_reuses, 2);
    assert_eq!(backend.device.stages.resident_builds, 2);
    assert!(backend.device.is_available());
    backend.device.acknowledge_physical_cohort();
    assert!(
        !backend.device.is_available(),
        "a repeated ACK cannot reopen a future"
    );
}

#[test]
#[ignore = "requires an NVIDIA GPU and the single native lease"]
fn gpu_native_physical_cohort_refusal_publishes_no_member_and_invalidates_all() {
    let card = Card::open(0).unwrap();
    let (field, theta, current, recording) = fixture();
    let receiver = field.receivers()[0].clone();
    let ticks = holonics::hnn::ReceivingPhases::declare(&field, &theta, &current, &receiver)
        .unwrap()
        .junction_steps();
    let wave =
        MatchedWave::new(integer(2), field.step().clone(), vec![rat(2, 7); 2 * ticks]).unwrap();
    let seed = station_seed(&field, theta, current, recording, &wave);
    let entrance =
        DrivenEntrance::found(&field, 1, BoundaryIncidence::declared(vec![0, 1]).unwrap()).unwrap();
    let empty = entrance
        .admit(&field, &[vec![1, 0]])
        .unwrap()
        .remove(0)
        .part(0..0)
        .unwrap();
    let make = || PhysicalReceiver::from_resident(&field, seed.resident().fork().unwrap()).unwrap();
    for fault in [
        Fault::ForeignSecond,
        Fault::NegativeSecondRadius,
        Fault::Reordered,
        Fault::ReturnedError,
    ] {
        let mut devices = [make(), make()];
        let before = devices
            .iter()
            .map(|d| format!("{:?}", d.resident()))
            .collect::<Vec<_>>();
        let mut backend = CheckedCohort {
            device: super::super::physical::NativePhysicalSections::new(&card),
            fault,
            attempts: 0,
            acknowledgements: 0,
        };
        let [a, b] = &mut devices;
        assert!(
            receive_recorded_physical_cohort_blind(
                vec![
                    RecordedPhysicalCohortMember::supplied(a, &empty, &receiver, &wave, ticks),
                    RecordedPhysicalCohortMember::supplied(b, &empty, &receiver, &wave, ticks),
                ],
                &mut backend,
            )
            .is_err()
        );
        assert_eq!(
            backend.device.completed_sections, 2,
            "both numerical images really completed"
        );
        assert_eq!(backend.acknowledgements, 0);
        assert!(!backend.device.is_available());
        for (before, device) in before.iter().zip(&devices) {
            assert_eq!(before, &format!("{:?}", device.resident()));
        }
    }

    let huge = MatchedWave::new(
        integer(2),
        field.step().clone(),
        vec![Rat::from_integer(BigInt::one() << 140usize) / integer(7); ticks],
    )
    .unwrap();
    let mut host = make();
    assert!(
        host.receive_recorded_contact_continuing_blind(&empty, &receiver, &huge, 0)
            .unwrap()
            .closes(),
        "the actual native unbounded law admits the pressure"
    );
    let mut devices = [make(), make()];
    let before = devices
        .iter()
        .map(|d| format!("{:?}", d.resident()))
        .collect::<Vec<_>>();
    let mut backend = CheckedCohort {
        device: super::super::physical::NativePhysicalSections::new(&card),
        fault: Fault::None,
        attempts: 0,
        acknowledgements: 0,
    };
    let [a, b] = &mut devices;
    assert!(
        receive_recorded_physical_cohort_blind(
            vec![
                RecordedPhysicalCohortMember::supplied(a, &empty, &receiver, &wave, ticks),
                RecordedPhysicalCohortMember::supplied(b, &empty, &receiver, &huge, 0),
            ],
            &mut backend,
        )
        .is_err()
    );
    assert_eq!(backend.attempts, 1);
    assert_eq!(backend.acknowledgements, 0);
    assert_eq!(backend.device.completed_sections, 0);
    assert!(!backend.device.is_available());
    assert!(matches!(backend.device.last_error(),
        Some(super::super::physical::SectionError::Numerical { status }) if status & 1 != 0));
    for (before, device) in before.iter().zip(&devices) {
        assert_eq!(before, &format!("{:?}", device.resident()));
    }
}

#[test]
#[ignore = "requires an NVIDIA GPU and the single native lease"]
fn gpu_native_physical_cohort_rebuilds_when_only_a_shared_member_law_changes() {
    let card = Card::open(0).unwrap();
    let (field, theta, current, recording) = fixture();
    let changed_theta = theta.clone().with_channel(0,
        theta.contact_storage(0).scaled(&integer(2)),
        theta.contact_stiffness(0).clone(),theta.contact_dissipation(0).clone()).unwrap();
    let receiver = field.receivers()[0].clone();
    let ticks = holonics::hnn::ReceivingPhases::declare(&field,&theta,&current,&receiver).unwrap().junction_steps();
    let wave = MatchedWave::new(integer(2),field.step().clone(),
        (0..2*ticks).map(|k|rat((k%3+1) as i64,7)).collect()).unwrap();
    let seed_a = station_seed(&field,theta,current.clone(),recording.clone(),&wave);
    let seed_b = station_seed(&field,changed_theta,current,recording,&wave);
    let entrance = DrivenEntrance::found(&field,1,BoundaryIncidence::declared(vec![0,1]).unwrap()).unwrap();
    let empty = entrance.admit(&field,&[vec![1,0]]).unwrap().remove(0).part(0..0).unwrap();
    let make_a = || PhysicalReceiver::from_resident(&field,seed_a.resident().fork().unwrap()).unwrap();
    let make_b = || PhysicalReceiver::from_resident(&field,seed_b.resident().fork().unwrap()).unwrap();
    let mut backend = CheckedCohort {
        device: super::super::physical::NativePhysicalSections::new(&card),
        fault: Fault::None,attempts:0,acknowledgements:0,
    };
    for identical in [false,true] {
        let mut hosts = [make_a(),if identical {make_a()} else {make_b()}];
        let mut devices = [make_a(),if identical {make_a()} else {make_b()}];
        let expected = hosts.iter_mut().map(|a|
            a.receive_recorded_contact_continuing_blind(&empty,&receiver,&wave,ticks).unwrap()).collect::<Vec<_>>();
        let [a,b] = &mut devices;
        let actual = receive_recorded_physical_cohort_blind(vec![
            RecordedPhysicalCohortMember::supplied(a,&empty,&receiver,&wave,ticks),
            RecordedPhysicalCohortMember::supplied(b,&empty,&receiver,&wave,ticks),
        ],&mut backend).unwrap();
        for ((host,device),(a,b)) in hosts.iter().zip(&devices).zip(expected.iter().zip(&actual)) {
            compare_receipt(a,b);compare_continuation(host,device);
        }
        assert_eq!(backend.device.stages.compilations,2);
        assert_eq!(backend.device.stages.resident_builds,if identical {2} else {1});
    }
    // A,B -> A,A changes the second member without any new compilation. Its
    // direct sum and buffers still rebuild, and every native image uses its own key.
    assert_eq!(backend.device.stages.shared_law_reuses,1);
    assert_eq!(backend.acknowledgements,2);
    assert!(backend.device.is_available());
}
