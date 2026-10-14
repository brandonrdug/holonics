use super::*;
use holonics::compression::landmark::context::{BaseMeasure, StopPrior};
use holonics::geometry::{RatVec3, screw::ScrewGenerator};
use holonics::hnn::constitution::{CAMPAIGN_ONE_BUDGET, Lattice, Locus};
use holonics::hnn::encoding::{BoundaryIncidence, DrivenEntrance};
use holonics::hnn::field::{
    ConstitutionRead, ContactDeclaration, CribDeclaration, ReceiverDeclaration,
};
use holonics::hnn::physical::PhysicalReceiver;
use holonics::hnn::physical::contact::ContactObservation;
use holonics::hnn::propagation::Operands;
use holonics::hnn::reference::{RecordingDeclaration, Reference};
use holonics::hnn::ring::ResonatorMaterial;
use holonics::hnn::wave::MatchedWave;
use holonics::hnn::word::EndChange;
use holonics::hnn::word::variation::{
    ConditionalColumnImage, ConditionalColumnRealization, ConditionalColumnTick, VariationBudget,
};
use holonics::hnn::{Constitution, Current, Field, FieldDeclaration, HnnError, RingDeclaration};
use holonics::ratio::rat;

mod cohort;

// Existing recorded-input fixture, with two native channel rebases producing
// heterogeneous actual raw units. No authored numeric image or task predictor.
fn fixture() -> (Field, Constitution, Current, RecordingDeclaration) {
    fixture_channels(1)
}

pub(super) fn fixture_channels(matches: usize) -> (Field, Constitution, Current, RecordingDeclaration) {
    let ring = |period: u64, lock: Vec<u64>| RingDeclaration {
        period,
        screw: ScrewGenerator::new(RatVec3::from_i64(0, 0, 1), RatVec3::zero()),
        placements: (0..period)
            .map(|node| FieldDeclaration::quarter_turn(node, period))
            .collect(),
        lock,
        reflector: (0..period)
            .map(|p| ((period - p) % period) as usize)
            .collect(),
        admittance: integer(2),
        initial: 0,
    };
    let field = Field::declare(
        FieldDeclaration {
            rings: vec![ring(2, vec![]), ring(2, vec![0, 1]), ring(7, vec![])],
            contacts: vec![0, 1]
                .into_iter()
                .map(|from| ContactDeclaration {
                    from,
                    to: 2,
                    channel: (0..matches).map(|i| (i, i)).collect(),
                    admittance: integer(2),
                    exponent: integer(0),
                })
                .collect(),
            loops: vec![],
            sources: vec![0, 1],
            offsets: vec![],
            alphabet: 2,
            step: integer(1),
            exponent_grain: 1,
            receivers: vec![ReceiverDeclaration {
                ring: 2,
                aperture: 2,
                tolerance: rat(1, 16),
                depth: 2,
                prior: StopPrior::half(),
                mass: 1,
                base: BaseMeasure::Even,
                receiving_prior: 0,
            }],
            crib: CribDeclaration {
                window: 16,
                offset: 1,
            },
            population: 1 << 16,
            lattice: Default::default(),
        }
        .by_lattice_rule(),
    )
    .unwrap();
    let mut theta = Constitution::initial(&field, CAMPAIGN_ONE_BUDGET).unwrap();
    for ring in 0..field.rings().len() {
        let n = field.ring(ring).width();
        theta = theta
            .with_element(
                ring,
                ExactRatMatrix::identity(n).unwrap(),
                ExactRatMatrix::zero(n, n).unwrap(),
                (0..n)
                    .map(|_| (vec![integer(0); n], vec![integer(0); n]))
                    .collect(),
            )
            .unwrap();
    }
    for contact in 0..field.contacts().len() {
        let eye = ExactRatMatrix::identity(field.contact(contact).width()).unwrap();
        theta = theta
            .with_channel(contact, eye.clone(), eye.clone(), eye)
            .unwrap();
    }
    let n = field.ring(0).width();
    let eye = ExactRatMatrix::identity(n).unwrap();
    theta = theta
        .with_ring_resonator(
            &field,
            0,
            ResonatorMaterial::new(eye.clone(), eye, ExactRatMatrix::zero(n, n).unwrap(), None)
                .unwrap(),
        )
        .unwrap();
    let source = theta.source_port(1).unwrap().scaled(&rat(2, 3));
    theta = theta.with_ports(1, None, Some(source), None).unwrap();
    let retained = holonics::hnn::retention::loci(&field).into_iter().collect();
    theta = theta
        .rebased(Locus::Channel(0), 8, &retained)
        .unwrap()
        .rebased(Locus::Channel(1), 7, &retained)
        .unwrap();
    let current = Current::at_rest(&field);
    (
        field,
        theta,
        current,
        RecordingDeclaration {
            ring: 0,
            coordinate: 0,
            lattice: Some(Lattice::new(32)),
        },
    )
}

fn values(x: &EndChange) -> Vec<Rat> {
    x.storage
        .iter()
        .flatten()
        .chain(x.arrivals.iter().flatten().flatten())
        .chain(x.states.iter().flatten().flatten())
        .chain(x.resonators.iter().flatten().flatten().flatten())
        .cloned()
        .collect()
}

// Whole-section controls use the native reference only HERE, as an independent
// untimed oracle. The production backend contains no host primal execution.
struct CheckedPhysicalSection<'c> {
    device: super::physical::NativePhysicalSections<'c>,
    card: &'c Card,
    previous_key: Option<holonics::hnn::word::realization::PhysicalSectionPreparationKey>,
    calls: usize,
}
impl ConditionalColumnRealization for CheckedPhysicalSection<'_> {
    fn advance(
        &mut self,
        _: &ConditionalColumnTick<'_>,
    ) -> Result<ConditionalColumnImage, HnnError> {
        panic!("the actual physical section never enters the per-tick host adapter")
    }
    fn additional_bits(&self) -> Result<u64, HnnError> {
        self.device.additional_bits()
    }
    fn invalidate(&mut self) {
        self.device.invalidate();
    }
    fn realizes_physical_sections(&self) -> bool {
        true
    }
    fn prepare_physical_section(
        &mut self,
        p: &holonics::hnn::word::realization::PhysicalSectionPacket<'_>,
    ) -> Result<(), HnnError> {
        let mut duplicate = super::physical::NativePhysicalSections::new(self.card);
        assert!(duplicate.prepare_independent(&[p, p]).is_err());
        assert!(!duplicate.is_available());
        assert_eq!(duplicate.completed_sections, 0);
        let mut unprepared = super::physical::NativePhysicalSections::new(self.card);
        assert!(matches!(
            unprepared.execute_physical_section(p),
            Err(HnnError::Unadmitted {
                reason: "the physical section executes only its actual previously prepared and admitted owner"
            })
        ));
        assert!(!unprepared.is_available());
        assert_eq!(unprepared.completed_sections, 0);
        if let Some(previous) = &self.previous_key {
            assert!(!previous.matches(p));
            let mut foreign = super::physical::NativePhysicalSections::new(self.card);
            foreign.prepare_physical_section(p)?;
            assert!(foreign.additional_bits()? > 0);
            foreign.replace_preparation_key(previous.clone());
            assert!(matches!(
                foreign.execute_physical_section(p),
                Err(HnnError::Unadmitted {
                    reason: "a prepared physical section belongs to this same native common issuance"
                })
            ));
            assert!(!foreign.is_available());
            assert_eq!(foreign.completed_sections, 0);
        }
        self.device.prepare_physical_section(p)?;
        assert!(self.device.additional_bits()? > 0);
        self.previous_key = Some(p.preparation_key());
        Ok(())
    }
    fn execute_physical_section(
        &mut self,
        p: &holonics::hnn::word::realization::PhysicalSectionPacket<'_>,
    ) -> Result<holonics::hnn::word::realization::PhysicalSectionImage, HnnError> {
        assert!(
            p.panel()
                .raw_basis_units()
                .iter()
                .any(|u| u != &p.panel().raw_basis_units()[0])
        );
        let reference = p.reference_image()?;
        let actual = self.device.execute_physical_section(p)?;
        assert_eq!(actual.output.end, reference.output.end);
        assert_eq!(actual.output.remainders, reference.output.remainders);
        assert_eq!(actual.output.resonators, reference.output.resonators);
        assert_eq!(actual.output.last_crossing, reference.output.last_crossing);
        assert_eq!(actual.output.last_partings, reference.output.last_partings);
        assert_eq!(actual.output.balance, reference.output.balance);
        assert_eq!(actual.output.field_balance, reference.output.field_balance);
        assert_eq!(actual.output.circulation, reference.output.circulation);
        assert_eq!(actual.output.columns, reference.output.columns);
        self.calls += 1;
        Ok(actual)
    }
}

#[test]
#[ignore = "requires an NVIDIA GPU and the single native lease"]
fn gpu_whole_physical_pressure_and_free_sections_preserve_the_native_future() {
    whole_physical_section_case(false);
}

#[test]
#[ignore = "requires an NVIDIA GPU and the single native lease"]
fn gpu_whole_physical_sections_follow_the_actual_changing_pump() {
    whole_physical_section_case(true);
}

/// A measured public-consumer boundary, with independent host/device processes.
/// No `CheckedPhysicalSection`, reference image or parity oracle runs in this
/// timed path. The external runner compares complete final numeric endpoints.
#[test]
#[ignore = "requires the fixed native lease; external runner selects arm and fixture"]
fn native_physical_section_inclusive_profile() {
    let total_start = Instant::now();
    let arm = std::env::var("NATIVE_PHYSICAL_PROFILE_ARM").unwrap();
    assert!(arm == "host" || arm == "cuda");
    let matches = std::env::var("NATIVE_PHYSICAL_PROFILE_MATCHES")
        .unwrap()
        .parse::<usize>()
        .unwrap();
    assert!((1..=2).contains(&matches));
    let setup_start = Instant::now();
    let (field, theta, current, recording) = fixture_channels(matches);
    let receiver = field.receivers()[0].clone();
    let reference = Reference::new(4, CAMPAIGN_ONE_BUDGET);
    let mut seed = PhysicalReceiver::from_resident(
        &field,
        reference
            .mount_with(&field, &current, theta.clone())
            .unwrap(),
    )
    .unwrap();
    let ticks = seed.declared_contact_steps(&receiver).unwrap();
    let entrance =
        DrivenEntrance::found(&field, 1, BoundaryIncidence::declared(vec![0, 1]).unwrap()).unwrap();
    let target = entrance.admit(&field, &[vec![1, 0]]).unwrap().remove(0);
    let empty = target.part(0..0).unwrap();
    let ops = Operands::at_cut(&field, &theta, &current).unwrap();
    let states = values(&EndChange::rest(&field, &ops)).len();
    let parameters: usize = (0..field.contacts().len())
        .map(|a| {
            [
                theta.contact_storage(a),
                theta.contact_stiffness(a),
                theta.contact_dissipation(a),
            ]
            .iter()
            .map(|f| f.rows() * f.columns())
            .sum::<usize>()
        })
        .sum();
    let rows = receiver.aperture * 2 * field.alphabet();
    let budget = VariationBudget {
        ratios: (6 * parameters * states + states + parameters + 1)
            .max(rows * (2 * parameters + states)),
        bits: CAMPAIGN_ONE_BUDGET,
        column_ticks: 3 * ticks * (parameters + states),
    };
    let wave = MatchedWave::new(
        integer(2),
        field.step().clone(),
        (0..2 * ticks).map(|k| rat((k as i64 % 3) + 1, 7)).collect(),
    )
    .unwrap();
    seed.receive_recorded_contact_blind(&empty, &receiver, &wave, 0, Some(recording), Some(budget))
        .unwrap();
    seed.declare_finite_contact_error_box(
        rat(1, 65536),
        Rat::from_integer(BigInt::one() << 32usize),
    )
    .unwrap();
    let setup_ns = setup_start.elapsed().as_nanos();
    let fork_start = Instant::now();
    let mut actual =
        PhysicalReceiver::from_resident(&field, seed.resident().fork().unwrap()).unwrap();
    let fork_ns = fork_start.elapsed().as_nanos();
    let card_start = Instant::now();
    let card = if arm == "cuda" {
        Some(Card::open(0).unwrap())
    } else {
        None
    };
    let card_open_ns = card_start.elapsed().as_nanos();
    let mut backend = card
        .as_ref()
        .map(super::physical::NativePhysicalSections::new);
    let run_start = Instant::now();
    let supplied = match &mut backend {
        Some(device) => actual.receive_recorded_contact_continuing_blind_with_realization(
            &empty, &receiver, &wave, ticks, device,
        ),
        None => actual.receive_recorded_contact_continuing_blind(&empty, &receiver, &wave, ticks),
    }
    .unwrap();
    let free = match &mut backend {
        Some(device) => {
            actual.receive_recorded_contact_free_with_realization(&empty, &receiver, device)
        }
        None => actual.receive_recorded_contact_free(&empty, &receiver),
    }
    .unwrap();
    let consumer_ns = run_start.elapsed().as_nanos();
    assert!(supplied.closes() && free.closes());
    let device_work = backend.as_ref().map(|b| {
        (
            b.completed_sections,
            b.operation_count,
            b.arithmetic_levels,
            b.wire_bytes_bound_peak,
            b.kernel_workspace_bytes_bound_peak,
            b.kernel_census.clone(),
            b.stages.clone(),
        )
    });
    let drop_start = Instant::now();
    drop(backend);
    drop(card);
    let card_free_ns = drop_start.elapsed().as_nanos();
    let inclusive_ns = total_start.elapsed().as_nanos();
    // Execution process peak is read before formatting/writing the endpoint.
    // Compiler/cgroup peaks belong to the separate outer run receipt.
    let status = std::fs::read_to_string("/proc/self/status").unwrap();
    let process_read = status
        .lines()
        .filter(|line| line.starts_with("VmHWM:") || line.starts_with("VmRSS:"))
        .collect::<Vec<_>>()
        .join("\n");
    let endpoint = format!(
        "current={:?}\nmaterial={:?}\ncarry={:?}\nrecording={:?}\nsupplied_carry={:?}\nsupplied_recording={:?}\nsupplied_balance={:?}\nfree_carry={:?}\nfree_recording={:?}\nfree_balance={:?}\nJ={:?}\nE={:?}\n",
        actual.current(),
        actual.constitution(),
        actual.resident().carried(),
        actual.resident().recording(),
        supplied.carry,
        supplied.recording,
        supplied.balances.reading(),
        free.carry,
        free.recording,
        free.balances.reading(),
        actual
            .resident()
            .held_contact_variation()
            .unwrap()
            .columns(),
        actual
            .resident()
            .held_contact_variation()
            .unwrap()
            .column_radii()
    );
    std::fs::write(
        std::env::var("NATIVE_PHYSICAL_PROFILE_ENDPOINT").unwrap(),
        endpoint,
    )
    .unwrap();
    println!(
        "PHYSICAL_PROFILE arm={arm} matches={matches} parameters={parameters} states={states} sections=2 full_ticks={} setup_ns={setup_ns} fork_ns={fork_ns} card_open_ns={card_open_ns} consumer_ns={consumer_ns} card_free_ns={card_free_ns} inclusive_ns={inclusive_ns} device={device_work:?}\n{process_read}\nexecutable={}",
        2 * ticks,
        std::env::current_exe().unwrap().display()
    );
}

fn whole_physical_section_case(pumped: bool) {
    let card = Card::open(0).unwrap();
    let (field, mut theta, current, recording) = fixture();
    if pumped {
        use holonics::hnn::ring::{PumpDeclaration, PumpStep};
        let pump = PumpDeclaration::new(
            rat(1, 16),
            holonics::holon::parametron::Carrier::new(integer(1), integer(0)).unwrap(),
            PumpStep::Half,
        )
        .unwrap();
        let n = field.ring(1).width();
        let eye = ExactRatMatrix::identity(n).unwrap();
        let material = ResonatorMaterial::new(
            eye.clone(),
            eye,
            ExactRatMatrix::zero(n, n).unwrap(),
            Some(pump),
        )
        .unwrap();
        theta = theta.with_ring_resonator(&field, 1, material).unwrap();
    }
    let receiver = field.receivers()[0].clone();
    let reference = Reference::new(4, CAMPAIGN_ONE_BUDGET);
    let resident = reference
        .mount_with(&field, &current, theta.clone())
        .unwrap();
    let mut host = PhysicalReceiver::from_resident(&field, resident).unwrap();
    let ticks = host.declared_contact_steps(&receiver).unwrap();
    let entrance =
        DrivenEntrance::found(&field, 1, BoundaryIncidence::declared(vec![0, 1]).unwrap()).unwrap();
    let target = entrance.admit(&field, &[vec![1, 0]]).unwrap().remove(0);
    let empty = target.part(0..0).unwrap();
    let ops = Operands::at_cut(&field, &theta, &current).unwrap();
    let s = values(&EndChange::rest(&field, &ops)).len();
    let p: usize = (0..field.contacts().len())
        .map(|a| {
            [
                theta.contact_storage(a),
                theta.contact_stiffness(a),
                theta.contact_dissipation(a),
            ]
            .iter()
            .map(|f| f.rows() * f.columns())
            .sum::<usize>()
        })
        .sum();
    let rows = receiver.aperture * 2 * field.alphabet();
    let budget = VariationBudget {
        ratios: (6 * p * s + s + p + 1).max(rows * (2 * p + s)),
        bits: CAMPAIGN_ONE_BUDGET,
        column_ticks: 5 * ticks * (p + s),
    };
    let wave = MatchedWave::new(
        integer(2),
        field.step().clone(),
        (0..2 * ticks).map(|k| rat((k as i64 % 3) + 1, 7)).collect(),
    )
    .unwrap();
    host.receive_recorded_contact_blind(&empty, &receiver, &wave, 0, Some(recording), Some(budget))
        .unwrap();
    host.declare_finite_contact_error_box(
        rat(1, 65536),
        Rat::from_integer(BigInt::one() << 32usize),
    )
    .unwrap();
    let mut device_host =
        PhysicalReceiver::from_resident(&field, host.resident().fork().unwrap()).unwrap();
    let mut backend = CheckedPhysicalSection {
        device: super::physical::NativePhysicalSections::new(&card),
        card: &card,
        previous_key: None,
        calls: 0,
    };
    let a = host
        .receive_recorded_contact_continuing_blind(&empty, &receiver, &wave, ticks)
        .unwrap();
    let b = device_host
        .receive_recorded_contact_continuing_blind_with_realization(
            &empty,
            &receiver,
            &wave,
            ticks,
            &mut backend,
        )
        .unwrap();
    assert!(a.closes() && b.closes());
    assert_eq!(a.carry, b.carry);
    assert_eq!(a.recording, b.recording);
    assert_eq!(a.word, b.word);
    if !pumped {
        let before_ingress = device_host
            .resident()
            .held_contact_variation()
            .unwrap()
            .columns();
        let ha = host.ingest_recorded_contact_source(None, &target).unwrap();
        let hb = device_host
            .ingest_recorded_contact_source(None, &target)
            .unwrap();
        assert_eq!(ha.opening.canonical, hb.opening.canonical);
        assert_eq!(ha.opening.recording, hb.opening.recording);
        assert_ne!(
            before_ingress,
            device_host
                .resident()
                .held_contact_variation()
                .unwrap()
                .columns(),
            "actual source ingress changes J before the next resident section"
        );
    } else {
        let before = format!("{:?}", host.resident());
        assert!(matches!(
            host.ingest_recorded_contact_source(None, &target),
            Err(HnnError::Unadmitted {
                reason: "native source ingress preserves its actual unpumped executed coefficients and frame with or without a response scope"
            })
        ));
        assert_eq!(before, format!("{:?}", host.resident()));
    }
    let a = host
        .receive_recorded_contact_free(&empty, &receiver)
        .unwrap();
    let b = device_host
        .receive_recorded_contact_free_with_realization(&empty, &receiver, &mut backend)
        .unwrap();
    assert!(a.closes() && b.closes());
    assert_eq!(a.carry, b.carry);
    assert_eq!(a.recording, b.recording);
    assert_eq!(a.word, b.word);
    assert_eq!(host.current(), device_host.current());
    assert_eq!(host.constitution(), device_host.constitution());
    assert_eq!(
        host.resident().held_contact_variation().unwrap().columns(),
        device_host
            .resident()
            .held_contact_variation()
            .unwrap()
            .columns()
    );
    assert_eq!(
        host.resident()
            .held_contact_variation()
            .unwrap()
            .column_radii(),
        device_host
            .resident()
            .held_contact_variation()
            .unwrap()
            .column_radii()
    );
    assert_eq!(backend.calls, 2);
    assert!(backend.device.is_available());
    // A later real host station Word compares actual target regions through
    // the imported future. Its current/carried/total covectors and radii are
    // read by the native owner, then its receiving material is published.
    let frame = host.current().clone();
    let mut a_cursor =
        holonics::hnn::ratio::PacketPhaseCursor::open(&field, &target, &frame, &receiver).unwrap();
    let mut b_cursor =
        holonics::hnn::ratio::PacketPhaseCursor::open(&field, &target, &frame, &receiver).unwrap();
    let a = host
        .communicate_recorded_contact_region_free(&empty, &receiver, |issued| {
            let region = a_cursor
                .next_region(&field, issued.scope().current(), &receiver)?
                .unwrap();
            let mask = region.observations().iter().map(Option::is_some).collect();
            issued.answer(region, mask).map(Some)
        })
        .unwrap();
    let b = device_host
        .communicate_recorded_contact_region_free(&empty, &receiver, |issued| {
            let region = b_cursor
                .next_region(&field, issued.scope().current(), &receiver)?
                .unwrap();
            let mask = region.observations().iter().map(Option::is_some).collect();
            issued.answer(region, mask).map(Some)
        })
        .unwrap();
    assert_eq!(a.carry, b.carry);
    assert_eq!(a.recording, b.recording);
    assert_eq!(a.station_response, b.station_response);
    let ca = a.held_comparison.as_ref().unwrap().as_ref().unwrap();
    let cb = b.held_comparison.as_ref().unwrap().as_ref().unwrap();
    assert_eq!(ca.total, cb.total);
    assert_eq!(ca.carried, cb.carried);
    assert_eq!(ca.within_word, cb.within_word);
    assert_eq!(ca.total_radius, cb.total_radius);
    assert_eq!(ca.carried_radius, cb.carried_radius);
    assert_eq!(ca.within_word_radius, cb.within_word_radius);
    assert_eq!(host.constitution(), device_host.constitution());
    assert_eq!(
        host.resident().held_contact_variation().unwrap().columns(),
        device_host
            .resident()
            .held_contact_variation()
            .unwrap()
            .columns()
    );
    assert_eq!(
        host.resident()
            .held_contact_variation()
            .unwrap()
            .column_radii(),
        device_host
            .resident()
            .held_contact_variation()
            .unwrap()
            .column_radii()
    );
    // An actual admitted pressure is representable at upload (141-bit numerator),
    // but its work requires more than the device's 256-bit carrier. The SAME
    // native input executes and closes using unbounded exact arithmetic.
    let huge = Rat::from_integer(BigInt::one() << 140usize) / integer(7);
    let huge_wave = MatchedWave::new(integer(2), field.step().clone(), vec![huge; ticks]).unwrap();
    let snapshot = format!("{:?}", device_host.resident());
    let accepted = host
        .receive_recorded_contact_continuing_blind(&empty, &receiver, &huge_wave, 0)
        .unwrap();
    assert!(accepted.closes());
    let refused = device_host.receive_recorded_contact_continuing_blind_with_realization(
        &empty,
        &receiver,
        &huge_wave,
        0,
        &mut backend.device,
    );
    assert!(refused.is_err());
    assert!(!backend.device.is_available());
    assert!(
        matches!(backend.device.last_error(),Some(super::physical::SectionError::Numerical {status}) if status&1!=0),
        "{:?}",
        backend.device.last_error()
    );
    assert_eq!(
        format!("{:?}", device_host.resident()),
        snapshot,
        "no partial primal, recording or J/E successor is published after actual carrier refusal"
    );
    assert_eq!(backend.device.completed_sections, 2);
    eprintln!(
        "physical_sections={} last_attempt_operations={} last_attempt_levels={} wire_bytes_bound_peak={}",
        backend.calls,
        backend.device.operation_count,
        backend.device.arithmetic_levels,
        backend.device.wire_bytes_bound_peak
    );
}

struct CheckedNative<'c> {
    device: NativeConditionalColumns<'c>,
    calls: usize,
    oracle_ns: u128,
}
impl ConditionalColumnRealization for CheckedNative<'_> {
    fn advance(
        &mut self,
        tick: &ConditionalColumnTick<'_>,
    ) -> Result<ConditionalColumnImage, HnnError> {
        let units = tick.raw_basis_units();
        assert!(
            units.iter().any(|u| u != &units[0]),
            "actual native rebases supply heterogeneous units"
        );
        let start = Instant::now();
        let expected = tick.reference_image()?;
        self.oracle_ns += start.elapsed().as_nanos();
        let actual = self.device.advance(tick)?;
        assert_eq!(actual.centers, expected.centers);
        assert_eq!(actual.radii, expected.radii);
        // The actual recording's immutable internal direction has zero J and E.
        let mut mask = tick.operator().output_shape().clone();
        let recorded = tick.operator().recorded_ring().unwrap();
        for x in mask.resonators[recorded]
            .as_mut()
            .unwrap()
            .iter_mut()
            .flatten()
        {
            *x = integer(1);
        }
        let mask = values(&mask);
        for (center, radius) in actual.centers.iter().zip(&actual.radii) {
            for ((c, r), mark) in center.iter().zip(radius).zip(&mask) {
                if !mark.is_zero() {
                    assert!(c.is_zero() && r.is_zero());
                }
            }
        }
        self.calls += 1;
        Ok(actual)
    }
    fn invalidate(&mut self) {
        self.device.invalidate();
    }

    fn additional_bits(&self) -> Result<u64, HnnError> {
        self.device.additional_bits()
    }
}

#[test]
#[ignore = "requires an NVIDIA GPU and the single native lease"]
fn gpu_actual_native_panel_reaches_comparison_publication_and_free_continuation() {
    let card = Card::open(0).unwrap();
    let (field, theta, current, recording) = fixture();
    let receiver = field.receivers()[0].clone();
    let reference = Reference::new(4, CAMPAIGN_ONE_BUDGET);
    let resident = reference
        .mount_with(&field, &current, theta.clone())
        .unwrap();
    let mut host = PhysicalReceiver::from_resident(&field, resident).unwrap();
    let ticks = host.declared_contact_steps(&receiver).unwrap();
    let entrance =
        DrivenEntrance::found(&field, 1, BoundaryIncidence::declared(vec![0, 1]).unwrap()).unwrap();
    let target = entrance.admit(&field, &[vec![1, 0]]).unwrap().remove(0);
    let empty = target.part(0..0).unwrap();
    let ops = Operands::at_cut(&field, &theta, &current).unwrap();
    let s = values(&EndChange::rest(&field, &ops)).len();
    let p: usize = (0..field.contacts().len())
        .map(|a| {
            [
                theta.contact_storage(a),
                theta.contact_stiffness(a),
                theta.contact_dissipation(a),
            ]
            .iter()
            .map(|f| f.rows() * f.columns())
            .sum::<usize>()
        })
        .sum();
    let rows = receiver.aperture * 2 * field.alphabet();
    let budget = VariationBudget {
        ratios: (6 * p * s + s + p + 1).max(rows * (2 * p + s)),
        bits: CAMPAIGN_ONE_BUDGET,
        column_ticks: 3 * ticks * (p + s),
    };
    let wave = MatchedWave::new(
        integer(2),
        field.step().clone(),
        (0..2 * ticks).map(|k| rat((k as i64 % 3) + 1, 7)).collect(),
    )
    .unwrap();
    host.receive_recorded_contact_blind(&empty, &receiver, &wave, 0, Some(recording), Some(budget))
        .unwrap();
    assert!(
        host.resident()
            .held_contact_variation()
            .unwrap()
            .columns()
            .iter()
            .flat_map(values)
            .any(|x| !x.is_zero()),
        "the supplied warm Word carries actual nonzero J"
    );
    // A predeclared diagnostic radius-only domain, not a derived capacity or
    // accuracy guarantee. The finite policy and every realized radius are checked.
    host.declare_finite_contact_error_box(
        rat(1, 65536),
        Rat::from_integer(BigInt::one() << 32usize),
    )
    .unwrap();
    assert!(
        host.resident()
            .held_contact_variation()
            .unwrap()
            .column_radii()
            .iter()
            .flatten()
            .any(|x| x.is_positive()),
        "the native installation carries nonzero E"
    );
    let receiving_before = host
        .constitution()
        .receiving_map(receiver.ring)
        .unwrap()
        .clone();
    let seed = host.resident().fork().unwrap();
    let mut realized = PhysicalReceiver::from_resident(&field, seed).unwrap();
    let mut device = NativeConditionalColumns::new(&card);
    device.measure_cost();
    let mut checked = CheckedNative {
        device,
        calls: 0,
        oracle_ns: 0,
    };
    let start = Instant::now();
    let ordinary = host
        .communicate_recorded_contact_continuing(&empty, &receiver, &wave, ticks, |_| {
            Some(ContactObservation {
                observed: target.clone(),
                compared: vec![true; receiver.aperture],
            })
        })
        .unwrap();
    let host_ns = start.elapsed().as_nanos();
    let start = Instant::now();
    let returned = realized
        .communicate_recorded_contact_continuing_with_realization(
            &empty,
            &receiver,
            &wave,
            ticks,
            &mut checked,
            |_| {
                Some(ContactObservation {
                    observed: target.clone(),
                    compared: vec![true; receiver.aperture],
                })
            },
        )
        .unwrap();
    let realized_ns = start.elapsed().as_nanos();
    assert!(ordinary.closes() && returned.closes());
    assert_eq!(returned.carry, ordinary.carry);
    assert_eq!(returned.recording, ordinary.recording);
    assert_eq!(returned.station_response, ordinary.station_response);
    let a = ordinary.held_comparison.as_ref().unwrap().as_ref().unwrap();
    let b = returned.held_comparison.as_ref().unwrap().as_ref().unwrap();
    assert_eq!(b.total, a.total);
    assert_eq!(b.carried, a.carried);
    assert_eq!(b.within_word, a.within_word);
    assert_eq!(b.total_radius, a.total_radius);
    assert!(returned.held_publication.as_ref().unwrap().is_some());
    assert_eq!(realized.constitution(), host.constitution());
    assert_ne!(
        host.constitution().receiving_map(receiver.ring).unwrap(),
        &receiving_before,
        "publication moves the actual raw receiving map, beyond statistics or a commit count"
    );
    assert_eq!(
        realized
            .resident()
            .held_contact_variation()
            .unwrap()
            .columns(),
        host.resident().held_contact_variation().unwrap().columns()
    );
    assert_eq!(
        realized
            .resident()
            .held_contact_variation()
            .unwrap()
            .column_radii(),
        host.resident()
            .held_contact_variation()
            .unwrap()
            .column_radii()
    );
    let ordinary = host
        .communicate_recorded_contact_region_free(&empty, &receiver, |_| Ok(None))
        .unwrap();
    let returned = realized
        .communicate_recorded_contact_region_free_with_realization(
            &empty,
            &receiver,
            &mut checked,
            |_| Ok(None),
        )
        .unwrap();
    assert!(ordinary.closes() && returned.closes());
    assert_eq!(returned.carry, ordinary.carry);
    assert_eq!(returned.recording, ordinary.recording);
    assert_eq!(returned.boundary, ordinary.boundary);
    assert_eq!(returned.station_features, ordinary.station_features);
    assert_eq!(returned.station_response, ordinary.station_response);
    assert_eq!(
        realized
            .resident()
            .held_contact_variation()
            .unwrap()
            .columns(),
        host.resident().held_contact_variation().unwrap().columns()
    );
    assert_eq!(
        realized
            .resident()
            .held_contact_variation()
            .unwrap()
            .column_radii(),
        host.resident()
            .held_contact_variation()
            .unwrap()
            .column_radii()
    );
    assert_eq!(checked.calls, 2 * ticks);
    assert!(checked.device.is_available());
    let reuse = checked.device.cost_reading();
    assert!(reuse.descriptor_reuses > 0);
    assert!(reuse.opening_uploads_avoided > 0);
    checked.device.invalidate();
    assert!(!checked.device.is_available());
    println!(
        "native CUDA conditional cost: states={s} parameters={p} ticks={} host_comparison_ns={host_ns} realized_comparison_ns={realized_ns} explicit_oracle_ns={} reading={:?}",
        2 * ticks,
        checked.oracle_ns,
        checked.device.cost_reading()
    );
}

// A matched actual native consumer. The diagnostic declaration has all of its
// C/K/D directions; column scaling never subsamples that native population.
#[test]
#[ignore = "requires an NVIDIA GPU and the single native lease"]
fn gpu_native_residency_scaling_case() {
    let matches: usize = std::env::var("SCALING_MATCHES")
        .unwrap_or_else(|_| "1".into())
        .parse()
        .unwrap();
    let words: usize = std::env::var("SCALING_WORDS")
        .unwrap_or_else(|_| "2".into())
        .parse()
        .unwrap();
    assert!([1, 2].contains(&matches) && [2, 8].contains(&words));
    let setup_start = Instant::now();
    let (field, theta, current, recording) = fixture_channels(matches);
    let receiver = field.receivers()[0].clone();
    let reference = Reference::new(4, CAMPAIGN_ONE_BUDGET);
    let resident = reference
        .mount_with(&field, &current, theta.clone())
        .unwrap();
    let mut warm = PhysicalReceiver::from_resident(&field, resident).unwrap();
    let ticks = warm.declared_contact_steps(&receiver).unwrap();
    let entrance =
        DrivenEntrance::found(&field, 1, BoundaryIncidence::declared(vec![0, 1]).unwrap()).unwrap();
    let target = entrance.admit(&field, &[vec![1, 0]]).unwrap().remove(0);
    let empty = target.part(0..0).unwrap();
    let ops = Operands::at_cut(&field, &theta, &current).unwrap();
    let s = values(&EndChange::rest(&field, &ops)).len();
    let p: usize = (0..field.contacts().len())
        .map(|a| {
            [
                theta.contact_storage(a),
                theta.contact_stiffness(a),
                theta.contact_dissipation(a),
            ]
            .iter()
            .map(|f| f.rows() * f.columns())
            .sum::<usize>()
        })
        .sum();
    let rows = receiver.aperture * 2 * field.alphabet();
    let budget = VariationBudget {
        ratios: (6 * p * s + s + p + 1).max(rows * (2 * p + s)),
        bits: CAMPAIGN_ONE_BUDGET,
        column_ticks: (words + 2) * ticks * (p + s),
    };
    let wave = MatchedWave::new(
        integer(2),
        field.step().clone(),
        (0..(words + 1) * ticks)
            .map(|k| rat((k as i64 % 3) + 1, 7))
            .collect(),
    )
    .unwrap();
    warm.receive_recorded_contact_blind(&empty, &receiver, &wave, 0, Some(recording), Some(budget))
        .unwrap();
    warm.declare_finite_contact_error_box(
        rat(1, 65536),
        Rat::from_integer(BigInt::one() << 32usize),
    )
    .unwrap();
    let shared_setup_ns = setup_start.elapsed().as_nanos();
    let start = Instant::now();
    let mut host =
        PhysicalReceiver::from_resident(&field, warm.resident().fork().unwrap()).unwrap();
    let host_fork_ns = start.elapsed().as_nanos();
    let start = Instant::now();
    let mut realized =
        PhysicalReceiver::from_resident(&field, warm.resident().fork().unwrap()).unwrap();
    let device_fork_ns = start.elapsed().as_nanos();
    let start = Instant::now();
    let card = Card::open(0).unwrap();
    let card_open_ns = start.elapsed().as_nanos();
    let mut device = NativeConditionalColumns::new(&card);
    device.measure_cost();
    let mut host_ns = 0;
    let mut device_ns = 0;
    let mut host_first_ns = 0;
    let mut device_first_ns = 0;
    let mut final_reading = None;
    for index in 0..words {
        let from = (index + 1) * ticks;
        let observation = || {
            (index + 1 == words).then(|| ContactObservation {
                observed: target.clone(),
                compared: vec![true; receiver.aperture],
            })
        };
        let start = Instant::now();
        let expected = host
            .communicate_recorded_contact_continuing(&empty, &receiver, &wave, from, |_| {
                observation()
            })
            .unwrap();
        let h = start.elapsed().as_nanos();
        let start = Instant::now();
        let actual = realized
            .communicate_recorded_contact_continuing_with_realization(
                &empty,
                &receiver,
                &wave,
                from,
                &mut device,
                |_| observation(),
            )
            .unwrap();
        let d = start.elapsed().as_nanos();
        host_ns += h;
        device_ns += d;
        if index == 0 {
            host_first_ns = h;
            device_first_ns = d;
        }
        assert!(expected.closes() && actual.closes());
        assert_eq!(actual.carry, expected.carry);
        assert_eq!(actual.recording, expected.recording);
        assert_eq!(actual.boundary, expected.boundary);
        assert_eq!(actual.station_response, expected.station_response);
        assert_eq!(actual.station_features, expected.station_features);
        assert_eq!(realized.constitution(), host.constitution());
        let hj = host.resident().held_contact_variation().unwrap();
        let dj = realized.resident().held_contact_variation().unwrap();
        assert_eq!(dj.columns(), hj.columns());
        assert_eq!(dj.column_radii(), hj.column_radii());
        if index + 1 == words {
            let hc = expected.held_comparison.as_ref().unwrap().as_ref().unwrap();
            let dc = actual.held_comparison.as_ref().unwrap().as_ref().unwrap();
            assert_eq!(dc.total, hc.total);
            assert_eq!(dc.carried, hc.carried);
            assert_eq!(dc.within_word, hc.within_word);
            assert_eq!(dc.total_radius, hc.total_radius);
            assert!(expected.held_publication.as_ref().unwrap().is_some());
            assert!(actual.held_publication.as_ref().unwrap().is_some());
            final_reading = Some(actual);
        }
        println!(
            "scaling unit matches={matches} columns={p} word={} ticks={ticks} host_ns={h} device_ns={d}",
            index + 1
        );
    }
    // The subsequent free continuation is the same actual native control in both
    // arms; its cost is a separate interval and is never hidden in timed totals.
    let start = Instant::now();
    let expected = host
        .communicate_recorded_contact_region_free(&empty, &receiver, |_| Ok(None))
        .unwrap();
    let host_free_ns = start.elapsed().as_nanos();
    let start = Instant::now();
    let actual = realized
        .communicate_recorded_contact_region_free_with_realization(
            &empty,
            &receiver,
            &mut device,
            |_| Ok(None),
        )
        .unwrap();
    let device_free_ns = start.elapsed().as_nanos();
    assert!(expected.closes() && actual.closes());
    assert_eq!(actual.carry, expected.carry);
    assert_eq!(actual.recording, expected.recording);
    assert_eq!(actual.boundary, expected.boundary);
    assert_eq!(actual.station_response, expected.station_response);
    assert_eq!(realized.constitution(), host.constitution());
    assert_eq!(
        realized
            .resident()
            .held_contact_variation()
            .unwrap()
            .columns(),
        host.resident().held_contact_variation().unwrap().columns()
    );
    assert_eq!(
        realized
            .resident()
            .held_contact_variation()
            .unwrap()
            .column_radii(),
        host.resident()
            .held_contact_variation()
            .unwrap()
            .column_radii()
    );
    assert!(device.is_available());
    // Capture execution memory before constructing the exterior evidence text.
    if let Ok(path) = std::env::var("SCALING_PROCESS_READ") {
        let status = std::fs::read_to_string("/proc/self/status").unwrap();
        let selected = status
            .lines()
            .filter(|line| line.starts_with("VmHWM:") || line.starts_with("VmRSS:"))
            .collect::<Vec<_>>()
            .join("\n");
        std::fs::write(path, selected + "\n").unwrap();
    }
    if let Ok(path) = std::env::var("SCALING_EVIDENCE") {
        let final_word = final_reading.unwrap();
        std::fs::write(path,format!("material={:?}\nfinal_carry={:?}\nfinal_recording={:?}\nfinal_response={:?}\nfinal_comparison={:?}\nfree_carry={:?}\nfree_recording={:?}\nfree_J={:?}\nfree_E={:?}\nfree_response={:?}\n",
            realized.constitution(),final_word.carry,final_word.recording,final_word.station_response,final_word.held_comparison,
            actual.carry,actual.recording,realized.resident().held_contact_variation().unwrap().columns(),
            realized.resident().held_contact_variation().unwrap().column_radii(),actual.station_response)).unwrap();
    }
    let reading = device.cost_reading();
    println!(
        "SCALING matches={matches} states={s} columns={p} words={words} ticks={} shared_setup_ns={shared_setup_ns} host_fork_ns={host_fork_ns} device_fork_ns={device_fork_ns} card_open_ns={card_open_ns} host_consumer_ns={host_ns} device_consumer_ns={device_ns} host_first_ns={host_first_ns} device_first_ns={device_first_ns} host_free_ns={host_free_ns} device_free_ns={device_free_ns} cost={reading:?}",
        words * ticks
    );
}

// Native source ingress changes the admitted present columns before the next
// pressure tick. A stamp match alone must never skip that actual refresh.
#[test]
#[ignore = "requires an NVIDIA GPU and the single native lease"]
fn gpu_native_source_ingress_refreshes_the_changed_actual_panel() {
    let card = Card::open(0).unwrap();
    let (field, theta, current, recording) = fixture();
    let receiver = field.receivers()[0].clone();
    let reference = Reference::new(4, CAMPAIGN_ONE_BUDGET);
    let resident = reference
        .mount_with(&field, &current, theta.clone())
        .unwrap();
    let mut host = PhysicalReceiver::from_resident(&field, resident).unwrap();
    let ticks = host.declared_contact_steps(&receiver).unwrap();
    let entrance =
        DrivenEntrance::found(&field, 1, BoundaryIncidence::declared(vec![0, 1]).unwrap()).unwrap();
    let target = entrance.admit(&field, &[vec![1, 0]]).unwrap().remove(0);
    let empty = target.part(0..0).unwrap();
    let ops = Operands::at_cut(&field, &theta, &current).unwrap();
    let s = values(&EndChange::rest(&field, &ops)).len();
    let p: usize = (0..field.contacts().len())
        .map(|a| {
            [
                theta.contact_storage(a),
                theta.contact_stiffness(a),
                theta.contact_dissipation(a),
            ]
            .iter()
            .map(|f| f.rows() * f.columns())
            .sum::<usize>()
        })
        .sum();
    let rows = receiver.aperture * 2 * field.alphabet();
    let budget = VariationBudget {
        ratios: (6 * p * s + s + p + 1).max(rows * (2 * p + s)),
        bits: CAMPAIGN_ONE_BUDGET,
        column_ticks: 4 * ticks * (p + s),
    };
    let wave = MatchedWave::new(
        integer(2),
        field.step().clone(),
        (0..4 * ticks).map(|k| rat((k as i64 % 3) + 1, 7)).collect(),
    )
    .unwrap();
    host.receive_recorded_contact_blind(&empty, &receiver, &wave, 0, Some(recording), Some(budget))
        .unwrap();
    assert!(
        host.resident()
            .held_contact_variation()
            .unwrap()
            .columns()
            .iter()
            .flat_map(values)
            .any(|x| !x.is_zero()),
        "the supplied warm Word carries actual nonzero J"
    );
    // A predeclared diagnostic radius-only domain, not a derived capacity or
    // accuracy guarantee. The finite policy and every realized radius are checked.
    host.declare_finite_contact_error_box(
        rat(1, 65536),
        Rat::from_integer(BigInt::one() << 32usize),
    )
    .unwrap();
    assert!(
        host.resident()
            .held_contact_variation()
            .unwrap()
            .column_radii()
            .iter()
            .flatten()
            .any(|x| x.is_positive()),
        "the native installation carries nonzero E"
    );

    let mut realized =
        PhysicalReceiver::from_resident(&field, host.resident().fork().unwrap()).unwrap();
    let mut device = NativeConditionalColumns::new(&card);
    device.measure_cost();
    let mut checked = CheckedNative {
        device,
        calls: 0,
        oracle_ns: 0,
    };
    let expected = host
        .receive_recorded_contact_continuing_blind(&empty, &receiver, &wave, ticks)
        .unwrap();
    let actual = realized
        .receive_recorded_contact_continuing_blind_with_realization(
            &empty,
            &receiver,
            &wave,
            ticks,
            &mut checked,
        )
        .unwrap();
    assert!(expected.closes() && actual.closes());
    assert_eq!(actual.carry, expected.carry);
    let before = realized
        .resident()
        .held_contact_variation()
        .unwrap()
        .columns();
    let h = host.ingest_recorded_contact_source(None, &target).unwrap();
    let d = realized
        .ingest_recorded_contact_source(None, &target)
        .unwrap();
    assert!(h.opening.source.closes() && d.opening.source.closes());
    assert_eq!(h.opening.canonical, d.opening.canonical);
    assert_eq!(h.opening.recording, d.opening.recording);
    assert_eq!(
        realized
            .resident()
            .held_contact_variation()
            .unwrap()
            .columns(),
        host.resident().held_contact_variation().unwrap().columns()
    );
    assert_ne!(
        before,
        realized
            .resident()
            .held_contact_variation()
            .unwrap()
            .columns(),
        "native source ingress changes the admitted panel"
    );
    let expected = host
        .receive_recorded_contact_continuing_blind(&empty, &receiver, &wave, 2 * ticks)
        .unwrap();
    let actual = realized
        .receive_recorded_contact_continuing_blind_with_realization(
            &empty,
            &receiver,
            &wave,
            2 * ticks,
            &mut checked,
        )
        .unwrap();
    assert!(expected.closes() && actual.closes());
    assert_eq!(actual.carry, expected.carry);
    assert_eq!(actual.recording, expected.recording);
    assert_eq!(
        realized
            .resident()
            .held_contact_variation()
            .unwrap()
            .columns(),
        host.resident().held_contact_variation().unwrap().columns()
    );
    assert_eq!(
        realized
            .resident()
            .held_contact_variation()
            .unwrap()
            .column_radii(),
        host.resident()
            .held_contact_variation()
            .unwrap()
            .column_radii()
    );
    let cost = checked.device.cost_reading();
    assert!(
        cost.device.opening_refreshes > 0,
        "the actual changed native input is refreshed instead of silently reusing an equal operator stamp"
    );
    assert!(checked.device.is_available());
    println!("native source ingress refresh: {cost:?}");
}

#[test]
#[ignore = "requires an NVIDIA GPU and the single native lease"]
fn gpu_physical_reuses_actual_law_graph_and_buffers_for_changed_native_inputs() {
    let card = Card::open(0).unwrap();
    let (field, theta, current, recording) = fixture();
    let receiver = field.receivers()[0].clone();
    let reference = Reference::new(4, CAMPAIGN_ONE_BUDGET);
    let mut seed = PhysicalReceiver::from_resident(
        &field,
        reference
            .mount_with(&field, &current, theta.clone())
            .unwrap(),
    )
    .unwrap();
    let ticks = seed.declared_contact_steps(&receiver).unwrap();
    let entrance =
        DrivenEntrance::found(&field, 1, BoundaryIncidence::declared(vec![0, 1]).unwrap()).unwrap();
    let target = entrance.admit(&field, &[vec![1, 0]]).unwrap().remove(0);
    let empty = target.part(0..0).unwrap();
    let ops = Operands::at_cut(&field, &theta, &current).unwrap();
    let states = values(&EndChange::rest(&field, &ops)).len();
    let parameters: usize = (0..field.contacts().len())
        .map(|a| {
            [
                theta.contact_storage(a),
                theta.contact_stiffness(a),
                theta.contact_dissipation(a),
            ]
            .iter()
            .map(|f| f.rows() * f.columns())
            .sum::<usize>()
        })
        .sum();
    let rows = receiver.aperture * 2 * field.alphabet();
    let budget = VariationBudget {
        ratios: (6 * parameters * states + states + parameters + 1)
            .max(rows * (2 * parameters + states)),
        bits: CAMPAIGN_ONE_BUDGET,
        column_ticks: 5 * ticks * (parameters + states),
    };
    let a = MatchedWave::new(
        integer(2),
        field.step().clone(),
        (0..2 * ticks).map(|k| rat((k as i64 % 3) + 1, 7)).collect(),
    )
    .unwrap();
    let b = MatchedWave::new(
        integer(2),
        field.step().clone(),
        (0..2 * ticks).map(|k| rat((k as i64 % 3) + 5, 7)).collect(),
    )
    .unwrap();
    seed.receive_recorded_contact_blind(&empty, &receiver, &a, 0, Some(recording), Some(budget))
        .unwrap();
    let unissued_seed = seed.resident().fork().unwrap();
    seed.declare_finite_contact_error_box(
        rat(1, 65536),
        Rat::from_integer(BigInt::one() << 32usize),
    )
    .unwrap();
    let mut h1 = PhysicalReceiver::from_resident(&field, seed.resident().fork().unwrap()).unwrap();
    let mut h2 = PhysicalReceiver::from_resident(&field, seed.resident().fork().unwrap()).unwrap();
    let mut d1 = PhysicalReceiver::from_resident(&field, seed.resident().fork().unwrap()).unwrap();
    let mut d2 = PhysicalReceiver::from_resident(&field, seed.resident().fork().unwrap()).unwrap();
    let mut backend = CheckedPhysicalSection {
        device: super::physical::NativePhysicalSections::new(&card),
        card: &card,
        previous_key: None,
        calls: 0,
    };
    for (host, device, wave) in [(&mut h1, &mut d1, &a), (&mut h2, &mut d2, &b)] {
        let expected = host
            .receive_recorded_contact_continuing_blind(&empty, &receiver, wave, ticks)
            .unwrap();
        let actual = device
            .receive_recorded_contact_continuing_blind_with_realization(
                &empty,
                &receiver,
                wave,
                ticks,
                &mut backend,
            )
            .unwrap();
        assert!(expected.closes() && actual.closes());
        assert_eq!(expected.carry, actual.carry);
        assert_eq!(expected.recording, actual.recording);
    }
    assert_ne!(
        d1.resident().recording(),
        d2.resident().recording(),
        "the reused supplied law consumed changed actual pressure"
    );
    for (host, device) in [(&mut h1, &mut d1), (&mut h2, &mut d2)] {
        let expected = host
            .receive_recorded_contact_free(&empty, &receiver)
            .unwrap();
        let actual = device
            .receive_recorded_contact_free_with_realization(&empty, &receiver, &mut backend)
            .unwrap();
        assert!(expected.closes() && actual.closes());
        assert_eq!(expected.carry, actual.carry);
        assert_eq!(expected.recording, actual.recording);
        assert_eq!(host.current(), device.current());
        assert_eq!(
            host.resident().held_contact_variation().unwrap().columns(),
            device
                .resident()
                .held_contact_variation()
                .unwrap()
                .columns()
        );
        assert_eq!(
            host.resident()
                .held_contact_variation()
                .unwrap()
                .column_radii(),
            device
                .resident()
                .held_contact_variation()
                .unwrap()
                .column_radii()
        );
    }
    assert_eq!(backend.calls, 4);
    assert_eq!(backend.device.completed_sections, 4);
    assert_eq!(backend.device.stages.compilations, 2);
    assert_eq!(backend.device.stages.law_reuses, 2);
    assert_eq!(backend.device.stages.resident_builds, 2);
    assert_eq!(backend.device.stages.resident_reuses, 2);
    assert!(backend.device.stages.operations_total > backend.device.operation_count);
    // A changed native quantization descriptor must replace the supplied law.
    let mut h3 = PhysicalReceiver::from_resident(&field, unissued_seed.fork().unwrap()).unwrap();
    let mut d3 = PhysicalReceiver::from_resident(&field, unissued_seed.fork().unwrap()).unwrap();
    for medium in [&mut h3, &mut d3] {
        medium
            .declare_finite_contact_error_box(
                rat(1, 131072),
                Rat::from_integer(BigInt::one() << 32usize),
            )
            .unwrap();
    }
    let expected = h3
        .receive_recorded_contact_continuing_blind(&empty, &receiver, &b, ticks)
        .unwrap();
    let actual = d3
        .receive_recorded_contact_continuing_blind_with_realization(
            &empty,
            &receiver,
            &b,
            ticks,
            &mut backend,
        )
        .unwrap();
    assert!(expected.closes() && actual.closes());
    assert_eq!(expected.carry, actual.carry);
    assert_eq!(expected.recording, actual.recording);
    assert_eq!(backend.device.stages.compilations, 3);
    assert_eq!(backend.device.stages.resident_builds, 3);
    // The same actual descriptor now reaches a genuine carrier refusal through
    // the REUSED graph; native exact arithmetic accepts the declared input.
    let mut h4 = PhysicalReceiver::from_resident(&field, unissued_seed.fork().unwrap()).unwrap();
    let mut d4 = PhysicalReceiver::from_resident(&field, unissued_seed.fork().unwrap()).unwrap();
    for medium in [&mut h4, &mut d4] {
        medium
            .declare_finite_contact_error_box(
                rat(1, 131072),
                Rat::from_integer(BigInt::one() << 32usize),
            )
            .unwrap();
    }
    let huge = MatchedWave::new(
        integer(2),
        field.step().clone(),
        vec![Rat::from_integer(BigInt::one() << 140usize) / integer(7); ticks],
    )
    .unwrap();
    assert!(
        h4.receive_recorded_contact_continuing_blind(&empty, &receiver, &huge, 0)
            .unwrap()
            .closes()
    );
    let before = format!("{:?}", d4.resident());
    assert!(
        d4.receive_recorded_contact_continuing_blind_with_realization(
            &empty,
            &receiver,
            &huge,
            0,
            &mut backend
        )
        .is_err()
    );
    assert_eq!(before, format!("{:?}", d4.resident()));
    assert!(
        matches!(backend.device.last_error(),Some(super::physical::SectionError::Numerical {status}) if status&1!=0),
        "the reused graph must report its actual arithmetic carrier refusal: {:?}",
        backend.device.last_error()
    );
    assert!(!backend.device.is_available());
    assert_eq!(backend.device.stages.compilations, 3);
    assert_eq!(backend.device.stages.resident_builds, 3);
    assert_eq!(backend.device.stages.law_reuses, 3);
    assert_eq!(backend.device.stages.resident_reuses, 3);
    assert_eq!(backend.device.completed_sections, 5);
    eprintln!("actual_native_resident_reuse={:?}", backend.device.stages);
}

struct CheckedStationSection<'c> {
    device: super::physical::NativePhysicalSections<'c>,
    card: &'c Card,
    fault: u8,
    samples: usize,
}
impl ConditionalColumnRealization for CheckedStationSection<'_> {
    fn advance(
        &mut self,
        _: &ConditionalColumnTick<'_>,
    ) -> Result<ConditionalColumnImage, HnnError> {
        panic!("a station section consumes the complete actual native packet")
    }
    fn additional_bits(&self) -> Result<u64, HnnError> {
        self.device.additional_bits()
    }
    fn invalidate(&mut self) {
        self.device.invalidate();
    }
    fn realizes_physical_sections(&self) -> bool {
        true
    }
    fn realizes_station_sections(&self) -> bool {
        true
    }
    fn prepare_physical_section(
        &mut self,
        p: &holonics::hnn::word::realization::PhysicalSectionPacket<'_>,
    ) -> Result<(), HnnError> {
        assert!(p.station_plan().is_some());
        let mut cohort = super::physical::NativePhysicalSections::new(self.card);
        assert!(cohort.prepare_independent(&[p]).is_err());
        assert!(!cohort.is_available());
        self.device.prepare_physical_section(p)
    }
    fn execute_physical_station_section(
        &mut self,
        p: &holonics::hnn::word::realization::PhysicalSectionPacket<'_>,
    ) -> Result<holonics::hnn::word::realization::PhysicalStationSectionImage, HnnError> {
        let expected = p.reference_station_image()?;
        let actual = self.device.execute_physical_station_section(p)?;
        assert_eq!(
            actual.samples(),
            expected.samples(),
            "actual incoming anchors/J/E/windows"
        );
        let a = actual.output();
        let b = expected.output();
        assert_eq!(a.end, b.end);
        assert_eq!(a.remainders, b.remainders);
        assert_eq!(a.resonators, b.resonators);
        assert_eq!(a.last_crossing, b.last_crossing);
        assert_eq!(a.balance, b.balance);
        assert_eq!(a.field_balance, b.field_balance);
        assert_eq!(a.circulation, b.circulation);
        assert_eq!(a.columns, b.columns);
        self.samples += actual.samples().station_ticks.len();
        if self.fault == 0 {
            return Ok(actual);
        }
        let mut samples = actual.samples().clone();
        match self.fault {
            1 => samples.station_ticks[0] += 1,
            2 => {
                samples.columns.as_mut().unwrap().centers[0].pop();
            }
            3 => samples.columns.as_mut().unwrap().radii[0][0][0] = -integer(1),
            4 => {
                // Keep a valid native anchor grain, but contradict the duplicate
                // last-crossing coordinate in the complete physical ending.
                let unit = p.operands().lattice().unwrap().transient().unit();
                samples.anchors.last_mut().unwrap()[0] += unit;
            }
            _ => unreachable!(),
        }
        p.station_image(actual.output().clone(), samples)
    }
}

pub(super) fn station_seed<'a>(
    field: &'a Field,
    theta: Constitution,
    current: Current,
    recording: RecordingDeclaration,
    wave: &MatchedWave,
) -> PhysicalReceiver<'a> {
    let receiver = &field.receivers()[0];
    let mut seed = PhysicalReceiver::from_resident(
        field,
        Reference::new(4, CAMPAIGN_ONE_BUDGET)
            .mount_with(field, &current, theta.clone())
            .unwrap(),
    )
    .unwrap();
    let ticks = seed.declared_contact_steps(receiver).unwrap();
    let ops = Operands::at_cut(field, &theta, &current).unwrap();
    let states = values(&EndChange::rest(field, &ops)).len();
    let parameters: usize = (0..field.contacts().len())
        .map(|a| {
            [
                theta.contact_storage(a),
                theta.contact_stiffness(a),
                theta.contact_dissipation(a),
            ]
            .iter()
            .map(|x| x.rows() * x.columns())
            .sum::<usize>()
        })
        .sum();
    let rows = receiver.aperture * 2 * field.alphabet();
    let budget = VariationBudget {
        ratios: (6 * parameters * states + states + parameters + 1)
            .max(rows * (2 * parameters + states)),
        bits: CAMPAIGN_ONE_BUDGET,
        column_ticks: 5 * ticks * (parameters + states),
    };
    let entrance =
        DrivenEntrance::found(field, 1, BoundaryIncidence::declared(vec![0, 1]).unwrap()).unwrap();
    let empty = entrance
        .admit(field, &[vec![1, 0]])
        .unwrap()
        .remove(0)
        .part(0..0)
        .unwrap();
    seed.receive_recorded_contact_blind(&empty, receiver, wave, 0, Some(recording), Some(budget))
        .unwrap();
    seed.declare_finite_contact_error_box(
        rat(1, 65536),
        Rat::from_integer(BigInt::one() << 32usize),
    )
    .unwrap();
    seed
}

#[test]
#[ignore = "requires an NVIDIA GPU and the single native lease"]
fn gpu_station_sections_sample_incoming_columns_windows_and_publish_the_native_return() {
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
    let mut host = station_seed(&field, theta, current, recording, &wave);
    let fresh_opening = host.resident().fork().unwrap();
    let mut device =
        PhysicalReceiver::from_resident(&field, host.resident().fork().unwrap()).unwrap();
    let entrance =
        DrivenEntrance::found(&field, 1, BoundaryIncidence::declared(vec![0, 1]).unwrap()).unwrap();
    let target = entrance.admit(&field, &[vec![1, 0]]).unwrap().remove(0);
    let empty = target.part(0..0).unwrap();
    let frame = host.current().clone();
    let mut h_cursor =
        holonics::hnn::ratio::PacketPhaseCursor::open(&field, &target, &frame, &receiver).unwrap();
    let mut d_cursor =
        holonics::hnn::ratio::PacketPhaseCursor::open(&field, &target, &frame, &receiver).unwrap();
    let mut backend = CheckedStationSection {
        device: super::physical::NativePhysicalSections::new(&card),
        card: &card,
        fault: 0,
        samples: 0,
    };
    let expected = host
        .communicate_recorded_contact_region_continuing(&empty, &receiver, &wave, ticks, |issued| {
            let region = h_cursor
                .next_region(&field, issued.scope().current(), &receiver)?
                .unwrap();
            let mask = region.observations().iter().map(Option::is_some).collect();
            issued.answer(region, mask).map(Some)
        })
        .unwrap();
    let actual = device
        .communicate_recorded_contact_region_continuing_with_realization(
            &empty,
            &receiver,
            &wave,
            ticks,
            &mut backend,
            |issued| {
                let region = d_cursor
                    .next_region(&field, issued.scope().current(), &receiver)?
                    .unwrap();
                let mask = region.observations().iter().map(Option::is_some).collect();
                issued.answer(region, mask).map(Some)
            },
        )
        .unwrap();
    assert!(expected.closes() && actual.closes());
    assert_eq!(expected.carry, actual.carry);
    assert_eq!(expected.recording, actual.recording);
    assert_eq!(expected.station_features, actual.station_features);
    assert_eq!(expected.station_response, actual.station_response);
    let a = expected.held_comparison.as_ref().unwrap().as_ref().unwrap();
    let b = actual.held_comparison.as_ref().unwrap().as_ref().unwrap();
    assert_eq!(a.total, b.total);
    assert_eq!(a.carried, b.carried);
    assert_eq!(a.within_word, b.within_word);
    assert_eq!(a.total_radius, b.total_radius);
    assert_eq!(a.carried_radius, b.carried_radius);
    assert_eq!(a.within_word_radius, b.within_word_radius);
    assert_eq!(host.constitution(), device.constitution());
    let expected = host
        .communicate_recorded_contact_region_free(&empty, &receiver, |_| Ok(None))
        .unwrap();
    let actual = device
        .communicate_recorded_contact_region_free_with_realization(
            &empty,
            &receiver,
            &mut backend,
            |_| Ok(None),
        )
        .unwrap();
    assert!(expected.closes() && actual.closes());
    assert_eq!(expected.carry, actual.carry);
    assert_eq!(expected.recording, actual.recording);
    assert_eq!(expected.station_features, actual.station_features);
    assert_eq!(expected.station_response, actual.station_response);
    assert_eq!(
        host.resident().held_contact_variation().unwrap().columns(),
        device
            .resident()
            .held_contact_variation()
            .unwrap()
            .columns()
    );
    assert_eq!(
        host.resident()
            .held_contact_variation()
            .unwrap()
            .column_radii(),
        device
            .resident()
            .held_contact_variation()
            .unwrap()
            .column_radii()
    );
    assert_eq!(backend.device.completed_sections, 2);
    assert!(backend.device.is_available());
    assert_eq!(backend.samples, 2 * receiver.aperture);
    let mut host = PhysicalReceiver::from_resident(&field, fresh_opening.fork().unwrap()).unwrap();
    let mut device =
        PhysicalReceiver::from_resident(&field, fresh_opening.fork().unwrap()).unwrap();
    let changed = MatchedWave::new(
        integer(2),
        field.step().clone(),
        (0..2 * ticks).map(|k| rat((k as i64 % 3) + 5, 7)).collect(),
    )
    .unwrap();
    let expected = host
        .communicate_recorded_contact_region_continuing(&empty, &receiver, &changed, ticks, |_| {
            Ok(None)
        })
        .unwrap();
    let actual = device
        .communicate_recorded_contact_region_continuing_with_realization(
            &empty,
            &receiver,
            &changed,
            ticks,
            &mut backend,
            |_| Ok(None),
        )
        .unwrap();
    assert!(expected.closes() && actual.closes());
    assert_eq!(expected.station_features, actual.station_features);
    assert_eq!(expected.station_response, actual.station_response);
    assert_eq!(expected.carry, actual.carry);
    assert_eq!(expected.recording, actual.recording);
    assert_eq!(backend.device.completed_sections, 3);
    assert_eq!(backend.device.stages.compilations, 2);
    assert_eq!(backend.device.stages.resident_builds, 2);
    assert_eq!(backend.device.stages.law_reuses, 1);
    assert_eq!(backend.device.stages.resident_reuses, 1);
    assert_eq!(backend.samples, 3 * receiver.aperture);
}

#[test]
#[ignore = "requires an NVIDIA GPU and the single native lease"]
fn gpu_station_malformed_samples_publish_nothing_and_invalidate_the_backend() {
    let card = Card::open(0).unwrap();
    let (field, theta, current, recording) = fixture();
    let receiver = field.receivers()[0].clone();
    let ticks = holonics::hnn::ReceivingPhases::declare(&field, &theta, &current, &receiver)
        .unwrap()
        .junction_steps();
    let wave =
        MatchedWave::new(integer(2), field.step().clone(), vec![rat(1, 7); 2 * ticks]).unwrap();
    let seed = station_seed(&field, theta, current, recording, &wave);
    let entrance =
        DrivenEntrance::found(&field, 1, BoundaryIncidence::declared(vec![0, 1]).unwrap()).unwrap();
    let empty = entrance
        .admit(&field, &[vec![1, 0]])
        .unwrap()
        .remove(0)
        .part(0..0)
        .unwrap();
    for fault in [1, 2, 3, 4] {
        let mut receiver_state =
            PhysicalReceiver::from_resident(&field, seed.resident().fork().unwrap()).unwrap();
        let before = format!("{:?}", receiver_state.resident());
        let mut backend = CheckedStationSection {
            device: super::physical::NativePhysicalSections::new(&card),
            card: &card,
            fault,
            samples: 0,
        };
        assert!(
            receiver_state
                .communicate_recorded_contact_region_continuing_with_realization(
                    &empty,
                    &receiver,
                    &wave,
                    ticks,
                    &mut backend,
                    |_| panic!("malformed samples issue no comparison")
                )
                .is_err()
        );
        assert_eq!(backend.device.completed_sections, 1);
        assert!(!backend.device.is_available());
        assert_eq!(before, format!("{:?}", receiver_state.resident()));
    }
}
