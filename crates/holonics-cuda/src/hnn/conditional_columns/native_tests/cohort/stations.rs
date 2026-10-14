//! Native observational cohort, without comparison or material-return authority.
use super::*;
use holonics::hnn::physical::contact::receive_recorded_physical_cohort_stations;
use holonics::hnn::word::realization::PhysicalStationSectionImage;

mod fixture;

#[derive(Clone, Copy)]
enum StationFault {
    None,
    LastAnchor,
    ForeignSecond,
}

struct CheckedStations<'c> {
    device: super::super::super::physical::NativePhysicalSections<'c>,
    fault: StationFault,
    acknowledgements: usize,
    anchor_only_members: usize,
}
impl ConditionalColumnRealization for CheckedStations<'_> {
    fn advance(
        &mut self,
        _: &ConditionalColumnTick<'_>,
    ) -> Result<ConditionalColumnImage, HnnError> {
        panic!("station cohorts never fall back to a per-tick adapter")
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
    fn realizes_station_cohorts(&self) -> bool {
        true
    }
    fn prepare_physical_cohort(
        &mut self,
        packets: &[&PhysicalSectionPacket<'_>],
    ) -> Result<(), HnnError> {
        assert!(packets.iter().all(|p| p.station_plan().is_some()));
        self.device.prepare_physical_cohort(packets)
    }
    fn execute_physical_cohort(
        &mut self,
        _: &[&PhysicalSectionPacket<'_>],
    ) -> Result<Vec<PhysicalSectionImage>, HnnError> {
        panic!("even NoScore keeps its declared actual anchor-only station plan")
    }
    fn execute_physical_station_cohort(
        &mut self,
        packets: &[&PhysicalSectionPacket<'_>],
    ) -> Result<Vec<PhysicalStationSectionImage>, HnnError> {
        let expected = packets
            .iter()
            .map(|p| p.reference_station_image())
            .collect::<Result<Vec<_>, _>>()?;
        let mut images = self.device.execute_physical_station_cohort(packets)?;
        assert!(!self.device.is_available());
        for ((actual, expected), packet) in images.iter().zip(&expected).zip(packets) {
            assert_eq!(actual.samples(), expected.samples());
            let a = actual.output();
            let b = expected.output();
            assert_eq!(a.end, b.end);
            assert_eq!(a.remainders, b.remainders);
            assert_eq!(a.resonators, b.resonators);
            assert_eq!(a.last_crossing, b.last_crossing);
            assert_eq!(a.last_partings, b.last_partings);
            assert_eq!(a.balance, b.balance);
            assert_eq!(a.field_balance, b.field_balance);
            assert_eq!(a.circulation, b.circulation);
            assert_eq!(a.columns, b.columns);
            if !packet.station_plan().unwrap().observes_columns() {
                assert!(actual.samples().columns.is_none());
                self.anchor_only_members += 1;
            }
        }
        match self.fault {
            StationFault::None => {}
            StationFault::LastAnchor => {
                let mut samples = images[1].samples().clone();
                samples.anchors.last_mut().unwrap()[0] +=
                    packets[1].operands().lattice().unwrap().transient().unit();
                images[1] = packets[1].station_image(images[1].output().clone(), samples)?;
            }
            StationFault::ForeignSecond => {
                images[1] = packets[0]
                    .station_image(images[1].output().clone(), images[1].samples().clone())?;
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

#[test]
#[ignore = "requires an NVIDIA GPU and the single native lease"]
fn gpu_native_physical_station_cohort_observes_each_actual_clock_and_continues() {
    let card = Card::open(0).unwrap();
    let (f1, t1, c1, e1, w1) = fixture::fixture(2);
    let (f2, t2, c2, e2, _) = fixture::fixture(3);
    let w2 = MatchedWave::new(integer(2), f2.step().clone(), vec![rat(-2, 5); 64]).unwrap();
    let r1 = &f1.receivers()[0];
    let r2 = &f2.receivers()[0];
    let mut a = fixture::mounted(&f1, &t1, &c1, &e1, &w1, 1);
    let mut ax = fixture::mounted(&f1, &t1, &c1, &e1, &w1, 1);
    let mut b = fixture::mounted(&f2, &t2, &c2, &e2, &w2, 2);
    let mut bx = fixture::mounted(&f2, &t2, &c2, &e2, &w2, 2);
    let n1 = a.declared_contact_steps(r1).unwrap();
    let expected1 = ax
        .communicate_recorded_contact_continuing(&e1, r1, &w1, n1, |_| None)
        .unwrap();
    let expected2 = bx
        .communicate_recorded_contact_region_free(&e2, r2, |_| Ok(None))
        .unwrap();
    let mut backend = CheckedStations {
        device: super::super::super::physical::NativePhysicalSections::new(&card),
        fault: StationFault::None,
        acknowledgements: 0,
        anchor_only_members: 0,
    };
    let actual = receive_recorded_physical_cohort_stations(
        vec![
            RecordedPhysicalCohortMember::supplied(&mut a, &e1, r1, &w1, n1),
            RecordedPhysicalCohortMember::free(&mut b, &e2, r2),
        ],
        &mut backend,
    )
    .unwrap();
    for (actual, expected) in actual.iter().zip([expected1, expected2]) {
        assert!(actual.passage.closes() && expected.closes());
        assert_eq!(actual.passage.carry, expected.carry);
        assert_eq!(Some(&actual.passage.recording), expected.recording.as_ref());
        assert_eq!(actual.boundary, expected.boundary);
        assert_eq!(actual.station_features, expected.station_features);
        assert_eq!(
            actual.response.as_ref().unwrap(),
            expected.station_response.as_ref().unwrap()
        );
    }
    assert_ne!(
        actual[0].response.as_ref().unwrap().opened_at,
        actual[1].response.as_ref().unwrap().opened_at
    );
    compare_continuation(&a, &ax);
    compare_continuation(&b, &bx);
    let actual = receive_recorded_physical_cohort_stations(
        vec![RecordedPhysicalCohortMember::free(&mut a, &e1, r1)],
        &mut backend,
    )
    .unwrap()
    .remove(0);
    let expected = ax
        .communicate_recorded_contact_region_free(&e1, r1, |_| Ok(None))
        .unwrap();
    assert_eq!(actual.boundary, expected.boundary);
    assert_eq!(actual.passage.carry, expected.carry);
    assert_eq!(actual.response.unwrap(), expected.station_response.unwrap());
    compare_continuation(&a, &ax);
    assert_eq!(backend.device.completed_sections, 3);
    assert_eq!(backend.acknowledgements, 2);
    assert_eq!(backend.anchor_only_members, 0);
    assert!(backend.device.is_available());
}

#[test]
#[ignore = "requires an NVIDIA GPU and the single native lease"]
fn gpu_native_physical_station_cohort_noscore_and_malformed_images_keep_the_native_law() {
    let card = Card::open(0).unwrap();
    let (f, t, c, e, w) = fixture::fixture(2);
    let r = &f.receivers()[0];
    let mut a = fixture::mounted_with_observer(&f, &t, &c, &e, &w, 1, false);
    let mut ax = fixture::mounted_with_observer(&f, &t, &c, &e, &w, 1, false);
    let n = a.declared_contact_steps(r).unwrap();
    let expected = ax
        .communicate_recorded_contact_continuing(&e, r, &w, n, |_| None)
        .unwrap();
    let mut backend = CheckedStations {
        device: super::super::super::physical::NativePhysicalSections::new(&card),
        fault: StationFault::None,
        acknowledgements: 0,
        anchor_only_members: 0,
    };
    let actual = receive_recorded_physical_cohort_stations(
        vec![RecordedPhysicalCohortMember::supplied(&mut a, &e, r, &w, n)],
        &mut backend,
    )
    .unwrap()
    .remove(0);
    assert!(actual.response.is_err() && expected.observer_refusal.is_some());
    assert!(actual.passage.closes());
    assert_eq!(actual.passage.carry, expected.carry);
    assert_eq!(actual.boundary, expected.boundary);
    compare_continuation(&a, &ax);
    assert_eq!(backend.anchor_only_members, 1);
    assert_eq!(backend.acknowledgements, 1);
    assert!(backend.device.is_available());

    for fault in [StationFault::LastAnchor, StationFault::ForeignSecond] {
        let mut a = fixture::mounted(&f, &t, &c, &e, &w, 1);
        let mut b = fixture::mounted(&f, &t, &c, &e, &w, 1);
        let before_a = format!("{:?}", a.resident());
        let before_b = format!("{:?}", b.resident());
        let n = a.declared_contact_steps(r).unwrap();
        let mut backend = CheckedStations {
            device: super::super::super::physical::NativePhysicalSections::new(&card),
            fault,
            acknowledgements: 0,
            anchor_only_members: 0,
        };
        assert!(
            receive_recorded_physical_cohort_stations(
                vec![
                    RecordedPhysicalCohortMember::supplied(&mut a, &e, r, &w, n),
                    RecordedPhysicalCohortMember::supplied(&mut b, &e, r, &w, n),
                ],
                &mut backend,
            )
            .is_err()
        );
        assert_eq!(backend.device.completed_sections, 2);
        assert_eq!(backend.acknowledgements, 0);
        assert!(!backend.device.is_available());
        assert_eq!(before_a, format!("{:?}", a.resident()));
        assert_eq!(before_b, format!("{:?}", b.resident()));
    }
}
