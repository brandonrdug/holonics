//! A sampled tone's undeclared period is located by the machine's own location law, and the
//! samples then enter as an `Encoded` source through the located chart (acceptance item 5 of the
//! [encoder record](../../../research/records/2026-10-09_THE_HOLONIC_ENCODER_EXPLODES_A_SOURCE_INTO_CO_PRESENT_FRAMES_AND_AN_AXIS_EXPOSES_WITHOUT_AUTHORING_WHEN_NO_RELABELLING_MOVES_IT.md);
//! the [record](../../../research/records/2026-10-09_A_TONES_PERIOD_IS_LOCATED_NOT_DECLARED.md)).
//!
//! The only modality-specific object here is [`SampleChart`], a **provisional** exterior boundary
//! chart: exact integer samples at a declared sample clock, each distinct value an ordinal of the
//! alphabet it is read with. It is not the chosen audio representation (the Holonic Encoder's
//! audio designs are being recovered) and no library type depends on it. Every other object is
//! the library's, and none is told a period: the frame family is the machine's declared carry
//! helices (`compression::keys::frames`), the location is `TransportLocation`'s loop closure, the
//! period is read from a located navigator's closed cycle, and the samples enter through
//! `PassageChart::located`, `Encoding::found` and `Encoded::through`.
//!
//! The consumer equations asserted for every carrying frame, with `x` the samples read:
//!
//! ```text
//! decode(encode x) = x                                        at the boundary, exactly
//! c(ℓ_k) = the encoded cell of sample k,  ℓ_(k+1) = ℓ_k + A(u_k)          the lift is the address
//! D E = ρ,  E T_c = U_c E                                     at the consuming step (check_step)
//! regenerate(key, n') = x'                                    on samples location never read
//! ```
//!
//! No float enters: samples are `i64`, the clock is an integer rate, and the fundamental is
//! reported as the exact division of the rate by the located period, with its remainder.

use holonics::compression::keys::frames::{
    FrameFamily, FrameLocation, FrameReading, FrameRefusal, FrameTally,
};
use holonics::compression::landmark::context::{BaseMeasure, StopPrior};
use holonics::geometry::{RatVec3, screw::ScrewGenerator};
use holonics::hnn::field::{ContactDeclaration, CribDeclaration, ReceiverDeclaration};
use holonics::hnn::{Encoded, Encoding, Field, FieldDeclaration, PassageChart, RingDeclaration};
use holonics::ratio::{integer, rat};

/// The declared sample clock: samples per second. It is the chart's, never the machine's.
const RATE: u64 = 48_000;

// -------------------------------------------------------------------------------------------
// the provisional exterior boundary chart

/// [provisional; modality boundary only] **Exact integer samples at a declared sample clock.** Each
/// distinct sample value is an ordinal of the alphabet in order of first occurrence, and the
/// decoder maps an ordinal back to its exact value. It declares no period, no bins and no
/// meaning of a value; the machine reads the ordinals' equality only.
struct SampleChart {
    rate: u64,
    alphabet: Vec<i64>,
    ordinals: Vec<usize>,
}

impl SampleChart {
    /// Read exact samples; the alphabet is the values met, in order of first occurrence.
    fn read(rate: u64, samples: &[i64]) -> Self {
        let mut alphabet: Vec<i64> = Vec::new();
        let mut ordinals = Vec::with_capacity(samples.len());
        for &sample in samples {
            let ordinal = match alphabet.iter().position(|&seen| seen == sample) {
                Some(ordinal) => ordinal,
                None => {
                    alphabet.push(sample);
                    alphabet.len() - 1
                }
            };
            ordinals.push(ordinal);
        }
        Self {
            rate,
            alphabet,
            ordinals,
        }
    }

    /// The classes: the distinct values met.
    fn classes(&self) -> usize {
        self.alphabet.len()
    }

    /// The passage the machine reads: the ordinals, in sample order.
    fn passage(&self) -> Vec<usize> {
        self.ordinals.clone()
    }

    /// The ordinal of a value, when the alphabet holds it.
    fn ordinal_of(&self, sample: i64) -> Option<usize> {
        self.alphabet.iter().position(|&seen| seen == sample)
    }

    /// The decoder: the exact value of an ordinal.
    fn decode(&self, ordinal: usize) -> i64 {
        self.alphabet[ordinal]
    }

    /// The same samples under the reversed alphabet: a relabelling of the ordinals.
    fn relabelled(&self) -> Self {
        let last = self.alphabet.len() - 1;
        Self {
            rate: self.rate,
            alphabet: self.alphabet.iter().rev().copied().collect(),
            ordinals: self
                .ordinals
                .iter()
                .map(|&ordinal| last - ordinal)
                .collect(),
        }
    }
}

// -------------------------------------------------------------------------------------------
// the declared exact waveforms (terrain: they generate their truth, the machine locates it)

/// A quantized sawtooth: `⌊(k mod period) / step⌋` levels of 256 about −384, exact integers.
fn sawtooth(period: usize, step: usize, count: usize) -> Vec<i64> {
    (0..count)
        .map(|k| 256 * ((k % period) / step) as i64 - 384)
        .collect()
}

/// The Thue–Morse sequence at the same levels: exact, aperiodic and overlap-free, so no
/// eventually periodic generator reproduces a long prefix of it.
fn thue_morse(count: usize) -> Vec<i64> {
    (0..count)
        .map(|k| 256 * i64::from((k as u32).count_ones() % 2) - 384)
        .collect()
}

/// A triangle tone `0,1,2,3,3,2,1` of period 7.
fn triangle_seven(count: usize) -> Vec<i64> {
    const LEVELS: [i64; 7] = [0, 1, 2, 3, 3, 2, 1];
    (0..count).map(|k| 256 * LEVELS[k % 7] - 384).collect()
}

/// A square tone of period 7: three low samples, four high.
fn square_seven(count: usize) -> Vec<i64> {
    (0..count)
        .map(|k| if k % 7 < 3 { -384 } else { 384 })
        .collect()
}

/// A quantized triangle tone of period 12: `0,0,1,1,2,2,3,2,2,1,1,0`.
fn triangle_twelve(count: usize) -> Vec<i64> {
    const LEVELS: [i64; 12] = [0, 0, 1, 1, 2, 2, 3, 2, 2, 1, 1, 0];
    (0..count).map(|k| 256 * LEVELS[k % 12] - 384).collect()
}

// -------------------------------------------------------------------------------------------
// the field the located chart is read against (copied from the source entrance's declarations)

fn ring(period: u64, lock: Vec<u64>) -> RingDeclaration {
    RingDeclaration {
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
    }
}

fn receiver(ring: usize, aperture: usize) -> ReceiverDeclaration {
    ReceiverDeclaration {
        ring,
        aperture,
        tolerance: rat(1, 16),
        depth: 2,
        prior: StopPrior::half(),
        mass: 1,
        base: BaseMeasure::Even,
        receiving_prior: 0,
    }
}

/// One source ring of period 16, wide enough for any frame of the family: `Encoded::through`
/// requires the located chart's cells to inject into every source ring's ports.
fn wide_field() -> Field {
    Field::declare(
        FieldDeclaration {
            rings: vec![ring(16, (0..16).collect())],
            contacts: Vec::new(),
            loops: Vec::new(),
            sources: vec![0],
            offsets: Vec::new(),
            alphabet: 16,
            step: integer(1),
            exponent_grain: 1,
            receivers: vec![receiver(0, 1)],
            crib: CribDeclaration {
                window: 16,
                offset: 1,
            },
            population: 1 << 24,
            lattice: Default::default(),
        }
        .by_lattice_rule(),
    )
    .unwrap()
}

/// A field declared on a frame's own rings, in carry order, with the receiving ring the source:
/// the field `Field::admit` accepts a located passage into (its helix is the field's rings).
fn field_on(periods: &[u64]) -> Field {
    field_on_receiving(periods, periods.len() - 1)
}

/// [`field_on`] with its receiver declared on ring `receiving` (the online-learning record §6: the
/// ring whose clock carries the located cycle); the source ring stays the last.
fn field_on_receiving(periods: &[u64], receiving: usize) -> Field {
    let last = periods.len() - 1;
    let rings = periods
        .iter()
        .enumerate()
        .map(|(g, &period)| {
            if g == last {
                ring(period, (0..period).collect())
            } else {
                ring(period, vec![0])
            }
        })
        .collect();
    let contacts = (0..last)
        .map(|g| ContactDeclaration {
            from: g,
            to: g + 1,
            channel: vec![(0, 0), (1, 1)],
            admittance: integer(2),
            exponent: integer(if g == 0 { 2 } else { 0 }),
        })
        .collect();
    Field::declare(
        FieldDeclaration {
            rings,
            contacts,
            loops: Vec::new(),
            sources: vec![last],
            offsets: Vec::new(),
            alphabet: periods[last] as usize,
            step: integer(1),
            exponent_grain: 1,
            receivers: vec![receiver(receiving, 1)],
            crib: CribDeclaration {
                window: 16,
                offset: 1,
            },
            population: 1 << 24,
            lattice: Default::default(),
        }
        .by_lattice_rule(),
    )
    .unwrap()
}

// -------------------------------------------------------------------------------------------
// receipts

fn describe(reading: &FrameReading) -> String {
    match reading {
        FrameReading::Narrow { classes, cells } => {
            format!("narrow ({classes} classes, {cells} receiving cells)")
        }
        FrameReading::Empty => "empty (no survivor)".to_string(),
        FrameReading::Plural { classes } => format!("plural ({classes} gauge classes)"),
        FrameReading::Open(_) => "open (the key's lift is on no closed cycle)".to_string(),
        FrameReading::One(carrying) => format!(
            "one gauge class: key {} of keys {:?}, cycle of {} steps turning the joint clock {} whole time(s)",
            carrying.key(),
            carrying.keys(),
            carrying.cycle().length,
            carrying.cycle().winding
        ),
    }
}

/// Print the location receipt: every frame's typed reading, then the period or the refusal.
fn print_receipt(name: &str, rate: u64, location: &FrameLocation) {
    println!(
        "{name}: {} classes read, readings {:?}",
        location.classes(),
        location.tally()
    );
    for (helix, reading) in location.readings() {
        println!(
            "  frame {:?} (D = {}, {} cells): {}",
            helix.periods(),
            helix.period(),
            helix.cells(),
            describe(reading)
        );
    }
    match location.period() {
        Ok(period) => println!(
            "  located period: {} samples, read by frames {:?}; fundamental {rate}/{} Hz = {} + {}/{}",
            period.length,
            period.frames,
            period.length,
            rate / period.length,
            rate % period.length,
            period.length
        ),
        Err(refusal) => println!("  refused: {refusal}"),
    }
}

// -------------------------------------------------------------------------------------------
// the admission and its consumer equations

/// Admit the samples read through every carrying frame's located chart and check the consumer
/// equations; `held_out` are samples the location never read, with the read ones as their prefix.
/// Returns the number of frames admitted through.
fn admit_through_each_carrying_frame(
    chart: &SampleChart,
    samples: &[i64],
    held_out: &[i64],
    location: &FrameLocation,
) -> usize {
    let passages = vec![chart.passage()];
    let field = wide_field();
    let extended: Vec<usize> = held_out
        .iter()
        .map(|&sample| {
            chart
                .ordinal_of(sample)
                .expect("the held-out value is in the alphabet")
        })
        .collect();
    let mut admitted = 0;
    for (helix, carrying) in location.carrying() {
        let located = PassageChart::located(carrying.location(), &passages).unwrap();
        let encoding = Encoding::found(&located).unwrap();
        let squares = encoding.squares(&located).unwrap();
        let encoded = Encoded::through(&encoding, &located, &field, &passages).unwrap();
        assert_eq!(encoded.len(), 1);
        let encoded = &encoded[0];
        println!(
            "  admitted through frame {:?}: chart dimension {}, reached {}, founded dimension {}, squares {:?}, fibre {} direction(s), {} cells",
            helix.periods(),
            located.chart(),
            encoding.reached(),
            encoding.dimension(),
            squares,
            encoded.fibre().len(),
            encoded.len()
        );

        // decode(encode x) = x, exactly, at the boundary.
        assert_eq!(encoded.len(), samples.len());
        let decoded: Vec<i64> = encoded
            .cells()
            .iter()
            .map(|&cell| chart.decode(encoded.label(cell).expect("a labelled cell")))
            .collect();
        assert_eq!(decoded, samples);

        // The lift is the sample's address: the receiving cell read at ℓ_k is the encoded cell,
        // the located advance is the one the encoded passage carries, and the squares hold at the
        // consuming step.
        let transport = carrying.transport();
        let lifts = transport.lifts(carrying.key(), &chart.passage()).unwrap();
        assert_eq!(lifts.len(), samples.len() + 1);
        for (k, cell) in encoded.cells().iter().enumerate() {
            assert_eq!(helix.cell(lifts[k]) as usize, cell.class(), "sample {k}");
            assert_eq!(
                transport.emit(lifts[k]),
                Some(chart.ordinals[k]),
                "sample {k}"
            );
            let digits = transport.digits(chart.ordinals[k]);
            assert_eq!(encoded.advance(k), Some(digits.as_slice()), "sample {k}");
            encoded
                .check_step(k, lifts[k] % helix.period(), lifts[k + 1] % helix.period())
                .unwrap();
        }

        // The located navigator regenerates samples location never read.
        assert_eq!(
            transport.regenerate(carrying.key(), extended.len()),
            Some(extended.clone()),
            "the located navigator continues the tone"
        );
        admitted += 1;
    }
    admitted
}

/// Locate a tone read from `samples[..read]` on the family of ring bound `bound`, print the
/// receipt, and return the chart and the location.
fn locate_tone(
    name: &str,
    samples: &[i64],
    read: usize,
    bound: u64,
) -> (SampleChart, FrameFamily, FrameLocation) {
    let chart = SampleChart::read(RATE, &samples[..read]);
    let family = FrameFamily::pairs(bound).unwrap();
    let location = family.locate(chart.classes(), &[chart.passage()]).unwrap();
    print_receipt(name, chart.rate, &location);
    (chart, family, location)
}

// -------------------------------------------------------------------------------------------
// the acceptance

/// [fixture (i)] **A tone of undeclared period 7.** The quantized sawtooth `⌊(k mod 7)/2⌋` read
/// over three periods, on a family whose every ring is shorter than 7: the located period is the
/// carrying frame's closed cycle, not a ring's period, and the samples enter as `Encoded`.
#[test]
fn a_sawtooth_of_undeclared_period_seven_is_located_and_admitted() {
    let samples = sawtooth(7, 2, 35);
    let (chart, family, location) = locate_tone("sawtooth, period 7", &samples, 21, 6);
    assert!(
        family
            .frames()
            .iter()
            .all(|helix| helix.periods().iter().all(|&ring| ring < 7)),
        "no ring of the family has the tone's period"
    );
    let period = location.period().expect("the family locates the tone");
    assert_eq!(period.length, 7);
    let admitted = admit_through_each_carrying_frame(&chart, &samples[..21], &samples, &location);
    assert_eq!(admitted, location.tally().one);
    assert!(admitted >= 1);
}

/// [fixture (ii)] **A different, coprime period: 12.** The quantized sawtooth `⌊(k mod 12)/3⌋`
/// at the same four levels (the alphabet is the same, only the period differs), on a family whose
/// every ring is shorter than 12.
#[test]
fn a_sawtooth_of_undeclared_period_twelve_is_located_and_admitted() {
    let samples = sawtooth(12, 3, 60);
    let (chart, family, location) = locate_tone("sawtooth, period 12", &samples, 36, 6);
    assert!(
        family
            .frames()
            .iter()
            .all(|helix| helix.periods().iter().all(|&ring| ring < 12)),
        "no ring of the family has the tone's period"
    );
    let period = location.period().expect("the family locates the tone");
    assert_eq!(period.length, 12);
    let admitted = admit_through_each_carrying_frame(&chart, &samples[..36], &samples, &location);
    assert_eq!(admitted, location.tally().one);
    assert!(admitted >= 1);
}

/// A wider family (rings up to 9) locates period 7 on several frames at once; they must agree on
/// the cycle, and each admits the samples.
#[test]
fn several_frames_read_one_cycle_for_the_same_tone() {
    let samples = sawtooth(7, 2, 35);
    let (chart, _family, location) = locate_tone("sawtooth, period 7, rings to 9", &samples, 21, 9);
    let period = location
        .period()
        .expect("the wider family locates the tone");
    assert_eq!(period.length, 7);
    assert!(
        period.frames.len() >= 2,
        "the tone is carried by more than one frame: {:?}",
        period.frames
    );
    let admitted = admit_through_each_carrying_frame(&chart, &samples[..21], &samples, &location);
    assert_eq!(admitted, period.frames.len());
}

/// [fixture (iii)] **An aperiodic source is refused, typed.** The Thue–Morse sequence is exact and
/// overlap-free, so no deterministic generator on the family's finite lifts (`D ≤ 30` at ring
/// bound 6) reproduces 128 samples of it: every frame is empty and no period is invented.
#[test]
fn an_aperiodic_source_is_refused_not_given_a_period() {
    let samples = thue_morse(128);
    let (_chart, family, location) = locate_tone("Thue-Morse, 128 samples", &samples, 128, 6);
    let frames = family.frames().len();
    assert_eq!(
        location.period(),
        Err(FrameRefusal::Unlocated {
            tally: FrameTally {
                narrow: 0,
                empty: frames,
                plural: 0,
                open: 0,
                one: 0,
            }
        })
    );
}

/// A periodic tone the family does not carry is held, and a tone it does carry is never given a
/// period other than its own. Each outcome is printed: the family's coverage is a finding, not a
/// claim.
#[test]
fn a_periodic_tone_is_held_or_located_never_given_a_wrong_period() {
    let tones: [(&str, Vec<i64>, u64); 5] = [
        ("triangle, period 7", triangle_seven(35), 7),
        ("square, period 7", square_seven(35), 7),
        ("sawtooth step 2, period 8", sawtooth(8, 2, 40), 8),
        ("sawtooth step 3, period 9", sawtooth(9, 3, 45), 9),
        ("quantized triangle, period 12", triangle_twelve(60), 12),
    ];
    for (name, samples, true_period) in tones {
        let read = 3 * true_period as usize;
        let (_chart, _family, location) = locate_tone(name, &samples, read, 6);
        match location.period() {
            Ok(period) => assert_eq!(period.length, true_period, "{name}"),
            Err(refusal) => println!("  {name}: held, {refusal}"),
        }
    }
}

/// **Relabelling moves no reading** (atlas `hnn.encoded-located-relabelling`, on the acoustic
/// route): the reversed alphabet's ordinals locate the same readings, the same cycle and the same
/// windings; only the decoder carries the labels.
#[test]
fn relabelling_the_sample_alphabet_moves_no_reading() {
    let samples = sawtooth(7, 2, 21);
    let (chart, family, location) = locate_tone("sawtooth, period 7", &samples, 21, 6);
    let moved = chart.relabelled();
    let relabelled = family.locate(moved.classes(), &[moved.passage()]).unwrap();
    print_receipt(
        "sawtooth, period 7, reversed alphabet",
        moved.rate,
        &relabelled,
    );
    assert_eq!(relabelled.tally(), location.tally());
    assert_eq!(relabelled.period(), location.period());
    let decoded: Vec<i64> = moved.passage().iter().map(|&o| moved.decode(o)).collect();
    assert_eq!(decoded, samples);
}

/// The located passage enters a field declared on the carrying frame's own rings
/// (`Field::admit`: its helix is the field's rings in carry order, THE_MACHINE guard 9).
#[test]
fn the_located_tone_enters_a_field_declared_on_its_rings() {
    let samples = sawtooth(12, 3, 36);
    let (chart, _family, location) = locate_tone("sawtooth, period 12", &samples, 36, 6);
    let passages = vec![chart.passage()];
    let mut entered = 0;
    for (helix, carrying) in location.carrying() {
        let located = PassageChart::located(carrying.location(), &passages).unwrap();
        let encoding = Encoding::found(&located).unwrap();
        let field = field_on(helix.periods());
        let encoded = Encoded::through(&encoding, &located, &field, &passages).unwrap();
        field
            .admit(&encoded[0])
            .expect("the field declared on the frame's rings admits its located passage");
        println!(
            "  the field on rings {:?} admits the located tone ({} cells)",
            helix.periods(),
            encoded[0].len()
        );
        entered += 1;
    }
    assert!(entered >= 1);
}

// -------------------------------------------------------------------------------------------
// the located section word (the bank record §23, loop 1)

/// The replica's declared ring `t` (`tests/acoustic_wave_port.rs`'s `declared_ring`): `C = I`,
/// `D = 0`, `K = 4(a² + t²)`, `Y = 1/(4a)`, `a = t/8`, `h = 1`.
fn section_ring(t: i64) -> holonics::hnn::ring::ResonatorOperands {
    use holonics::hnn::ring::{ResonatorMaterial, ResonatorOperands};
    use holonics::ratio::linear::ExactRatMatrix;
    let t = integer(t);
    let a = &t / integer(8);
    let stiffness = integer(4) * (&a * &a + &t * &t);
    let identity = ExactRatMatrix::identity(2).unwrap();
    let material = ResonatorMaterial::new(
        identity.clone(),
        identity.scaled(&stiffness),
        ExactRatMatrix::zero(2, 2).unwrap(),
        None,
    )
    .unwrap();
    ResonatorOperands::at_cut(0, &material, &(integer(1) / (integer(4) * &a)), &integer(1), None).unwrap()
}

/// **A passage ingested whole by the reference port** (§28 F1, §28a R1): each ingest stops after the
/// occurrence whose step carries the joint clock out; the aeon is then closed (`close_aeon`, the
/// port's boundary, over the admitted receiving phases) and the rest of the passage (`Encoded::part`)
/// continues the same moment. Returns the moment and the aeons closed.
fn ingest_whole(
    reference: &holonics::hnn::Reference,
    resident: &mut holonics::hnn::Resident,
    moment: Option<holonics::hnn::MomentId>,
    passage: &Encoded,
) -> (holonics::hnn::MomentId, usize) {
    use holonics::hnn::ExecutionPort;
    let mut moment = moment;
    let mut rest = passage.part(0..passage.len()).unwrap();
    let mut closed = 0;
    loop {
        let (id, ingest) = reference
            .ingest(resident, moment.as_ref(), &rest)
            .unwrap_or_else(|e| panic!("the port refuses a part of {} cells: {e}", rest.len()));
        moment = Some(id);
        let ingested = ingest.forward;
        if ingested.carry_out {
            let admitted = resident.admitted().to_vec();
            reference.close_aeon(resident, &admitted).unwrap();
            closed += 1;
        } else {
            assert_eq!(ingested.cells, rest.len(), "without a carry-out the ingest consumes the whole part");
        }
        if ingested.cells == rest.len() {
            return (moment.unwrap(), closed);
        }
        rest = rest.part(ingested.cells..rest.len()).unwrap();
    }
}

/// Bits naming one of `count` values.
fn index_bits(count: usize) -> usize {
    (usize::BITS - count.saturating_sub(1).leading_zeros()) as usize
}

/// The emission's exterior plumbing: `value` in `width` bits, most significant first.
fn push(bits: &mut Vec<bool>, value: usize, width: usize) {
    bits.extend((0..width).rev().map(|k| (value >> k) & 1 == 1));
}

fn pull(bits: &mut impl Iterator<Item = bool>, width: usize) -> usize {
    (0..width).fold(0, |value, _| (value << 1) | usize::from(bits.next().expect("the emission holds the field")))
}

/// Elias gamma of `n ≥ 1`.
fn push_gamma(bits: &mut Vec<bool>, n: usize) {
    let width = (usize::BITS - n.leading_zeros()) as usize;
    bits.extend(std::iter::repeat_n(false, width - 1));
    push(bits, n, width);
}

fn pull_gamma(bits: &mut impl Iterator<Item = bool>) -> usize {
    let mut zeros = 0;
    while !bits.next().expect("the emission holds the gamma code") {
        zeros += 1;
    }
    (0..zeros).fold(1, |value, _| (value << 1) | usize::from(bits.next().expect("the gamma body")))
}

/// What the independent decoder of §28 returns: the placement (settle tick, window length), the clock
/// (the ring's declared `t` and hop), and the whole section word.
#[derive(Debug, PartialEq, Eq)]
struct DecodedSection {
    settle: usize,
    length: usize,
    ring: usize,
    hop: usize,
    word: holonics::hnn::section_lock::SectionWord,
}

/// **The independent decoder** (bank record §28 F3): it reads only the emission and the declared frame
/// family. The header gives the placement and clock; the start class is two bits; the frame index
/// names the helix; the dictionary maps each ordinal to its advance; `read_located` returns the
/// ordinals; the classes and crossings follow from the start class by the owner's carry law
/// (`dynamic_section::land`), and the word is admitted by `SectionWord::new`.
fn decode_section(emission: &[bool], family: &FrameFamily) -> DecodedSection {
    use holonics::compression::keys::transport::read_located;
    use holonics::hnn::dynamic_section::{SectionSymbol, land};
    use holonics::hnn::section_lock::SectionWord;
    let mut bits = emission.iter().copied();
    let settle = pull_gamma(&mut bits) - 1;
    let length = pull_gamma(&mut bits);
    let ring = pull_gamma(&mut bits);
    let hop = pull_gamma(&mut bits);
    let start = u8::try_from(pull(&mut bits, 2)).unwrap();
    let helix = &family.frames()[pull(&mut bits, index_bits(family.frames().len()))];
    let classes = pull_gamma(&mut bits);
    let dictionary: Vec<i8> = (0..classes)
        .map(|_| i8::try_from(pull(&mut bits, 3)).unwrap() - 2)
        .collect();
    let rest: Vec<bool> = bits.collect();
    let ordinals = read_located(helix, classes, &rest, &[length]).unwrap().remove(0);
    let mut class = start;
    let symbols = ordinals
        .iter()
        .map(|&o| {
            let advance = dictionary[o];
            let (crossing, landed) = land(class, advance).unwrap();
            let symbol = SectionSymbol { class, advance, crossing };
            class = landed;
            symbol
        })
        .collect();
    DecodedSection {
        settle,
        length,
        ring,
        hop,
        word: SectionWord::new(symbols).unwrap(),
    }
}

/// **A ring's departed section word enters the field on its located helix, the pair is read at the
/// ring's own distance cap, and the emission decodes the whole word** (bank record §28, which
/// replaces §26's test, narrowed by the review of `f06ff2b0`). The ring `t = 1` under the replica's
/// F1 tone, clean and with one departure after the settle allowance; the dictionary is the actual
/// word's advances in order of first occurrence (a support restriction and relabelling), the
/// passage the actual word's ordinals, the cycle the near-return's.
/// - F1: on every frame of `FrameFamily::pairs(9)` carrying the cycle, the actual passage (its
///   departures included) is founded by the located chart, encoded on `field_on(helix.periods())`,
///   admitted (`Field::admit`) and ingested by the reference port.
/// - F2: on carrying frames whose receiving period `d` exceeds `τ`, the pair located from the
///   admitted passage with its departures erased releases each departure cell to the cycle's class;
///   the repair's residual of the actual word is refused `NotRegenerated` where a departure exists
///   (a substitution is not an erasure) and is empty on the clean tone.
/// - F3: on carrying frames whose receiving cells equal the classes (`located_code`'s bijection), the
///   emission (header, start class, frame index, dictionary, located code with its patches) is read
///   back by [`decode_section`] to the whole window's `SectionWord`, its placement and its clock.
/// - F4: the emission's bits apart from the header beside the near-return's `L_τ + 2` and the spelled
///   `3L + 2`, with the pair's key bits.
#[test]
fn a_rings_departed_section_word_enters_the_field_on_its_located_helix_and_decodes_whole() {
    use holonics::compression::CompressionError;
    use holonics::compression::keys::repair::{CellRelease, DamagedPassage, key_code, residual_code, restrict};
    use holonics::compression::keys::transport::located_code;
    use holonics::hnn::keys::{PairLocation, damaged_station_pairs};
    use holonics::hnn::section_lock::{LockReader, LockWindow, Settled};
    use holonics::hnn::wave::{MatchedWave, WavePort};
    use holonics::hnn::{Current, ExecutionPort, Reference};
    let f1 = [-9i64, -9, -2, -2, 5, 5, 12];
    let (settle, length, ring_t, hop) = (120usize, 120usize, 1usize, 1usize);
    let window = LockWindow::new(settle, length).unwrap();
    let family = FrameFamily::pairs(9).unwrap();
    let frame_width = index_bits(family.frames().len());
    for (name, departure) in [("clean", None), ("departed", Some((180usize, 7i64)))] {
        let mut tone: Vec<i64> = (0..240).map(|k| f1[k % 7]).collect();
        if let Some((k, d)) = departure {
            tone[k] += d;
        }
        let operands = section_ring(ring_t as i64);
        let wave = MatchedWave::new(
            operands.admittance().clone(),
            operands.hop().clone(),
            tone.iter().map(|&x| integer(x)).collect(),
        )
        .unwrap();
        let mut port = WavePort::at_rest(operands, 0).unwrap();
        let mut reader = LockReader::new(window);
        reader.observe(port.phase_point()).unwrap();
        for tick in port.receive(&wave).unwrap() {
            let tick = tick.unwrap();
            reader.observe([tick.step.state[1][0].clone(), tick.step.state[0][0].clone()]).unwrap();
        }
        let settled = reader.finish().unwrap();
        let near = settled.near_return(&window).unwrap();
        let Settled::Word(word) = &settled else {
            panic!("the ring left rest")
        };
        let advances: Vec<i8> = word.symbols().iter().map(|s| s.advance).collect();
        let mut dictionary: Vec<i8> = Vec::new();
        for &a in &advances {
            if !dictionary.contains(&a) {
                dictionary.push(a);
            }
        }
        let classes = dictionary.len();
        let actual: Vec<usize> = advances
            .iter()
            .map(|&a| dictionary.iter().position(|&s| s == a).unwrap())
            .collect();
        let tau = near.period();
        let departures: Vec<usize> = near.defects().iter().map(|&(k, _)| k).collect();
        let cycle: Vec<usize> = (0..tau)
            .map(|j| actual[(j..length).step_by(tau).find(|k| !departures.contains(k)).unwrap()])
            .collect();
        let periodic: Vec<usize> = (0..length).map(|k| cycle[k % tau]).collect();
        let location = family.locate(classes, &[periodic.clone()]).unwrap();
        println!(
            "§28 ({name}): τ {tau}, departures {:?}, dictionary {:?} ({classes} classes), near-return bits {:?}; tally {:?}",
            near.defects(),
            dictionary,
            near.bits(),
            location.tally()
        );
        // A class the cycle never reads has no transport in a located member (its gauge is plural,
        // never guessed): a dictionary wider than the cycle's support carries on no frame (§28, measured).
        let mut support: Vec<usize> = cycle.clone();
        support.sort_unstable();
        support.dedup();
        if location.carrying().next().is_none() {
            assert!(
                classes > support.len(),
                "F1 ({name}): only a dictionary wider than the cycle's support is refused"
            );
            println!(
                "  ({name}) no frame carries: the dictionary's {classes} classes include {} the cycle never reads",
                classes - support.len()
            );
            continue;
        }
        let (mut entered, mut paired, mut emitted) = (0, 0, 0);
        let mut aeons = Vec::new();
        for (helix, carrying) in location.carrying() {
            let frame = family.frames().iter().position(|h| h.periods() == helix.periods()).unwrap();
            // F1: the actual passage enters the field declared on the frame's own rings.
            let located = PassageChart::located(carrying.location(), &[actual.clone()])
                .unwrap_or_else(|e| panic!("F1 ({name}) frame {:?}: the located chart refuses the actual passage: {e}", helix.periods()));
            let encoding = Encoding::found(&located).unwrap();
            let field = field_on(helix.periods());
            let encoded = Encoded::through(&encoding, &located, &field, &[actual.clone()]).unwrap();
            field.admit(&encoded[0]).unwrap();
            let reference = Reference::new(64, u64::MAX);
            let mut resident = reference.mount(&field, &Current::at_rest(&field)).unwrap();
            let (_, closed) = ingest_whole(&reference, &mut resident, None, &encoded[0]);
            aeons.push(closed);
            entered += 1;
            // F2: the pair at the receiving ring's own distance cap.
            let d = helix.cells() as usize;
            let receiving = helix.periods().len() - 1;
            if d > tau {
                // The admitted passage's own classes are the chart's indices (`classes_read`), over
                // the chart's class count: the pair is read in them, not in the dictionary's ordinals.
                let cells: Vec<usize> = encoded[0].classes_read().collect();
                let chart_classes = encoded[0].classes();
                let cycle_cells: Vec<usize> = (0..tau)
                    .map(|j| cells[(j..length).step_by(tau).find(|k| !departures.contains(k)).unwrap()])
                    .collect();
                let damaged = DamagedPassage::encoded(&encoded[0], &departures, 1).unwrap();
                let mut pair = PairLocation::open(&field, receiving);
                for (_, readings) in damaged_station_pairs(&field, receiving, &damaged).unwrap() {
                    pair.observe(&readings);
                }
                let survivors = pair.survivors();
                match survivors.located() {
                    Some(located_pair) => {
                        let relation = located_pair.relation(&field, receiving, chart_classes).unwrap();
                        let key = key_code(&relation, d).unwrap();
                        let releases = restrict(&damaged, &relation).unwrap().release().unwrap();
                        for &k in &departures {
                            assert_eq!(
                                releases[k],
                                CellRelease::Released(cycle_cells[k % tau]),
                                "F2 ({name}) frame {:?}: the departure cell {k} is released to the cycle's class",
                                helix.periods()
                            );
                        }
                        let residual = residual_code(&cells, &damaged, &relation);
                        if departures.is_empty() {
                            assert_eq!(residual.unwrap(), Vec::<bool>::new(), "F2 ({name}): nothing is held");
                        } else {
                            assert!(
                                matches!(residual, Err(CompressionError::NotRegenerated { .. })),
                                "F2 ({name}): a substitution is not an erasure; got {residual:?}"
                            );
                        }
                        println!(
                            "  F2 frame {:?} (index {frame}, {chart_classes} chart classes): pair (δ {}, map {:?}), key {} bits, surviving distances {:?}",
                            helix.periods(),
                            located_pair.offset,
                            located_pair.map,
                            key.len(),
                            survivors.distances()
                        );
                        paired += 1;
                    }
                    None => println!(
                        "  F2 frame {:?} (index {frame}): no pair located; surviving distances {:?} of {} read",
                        helix.periods(),
                        survivors.distances(),
                        survivors.read
                    ),
                }
            }
            // F3: the emission, read back by the independent decoder.
            if d == classes {
                let code = located_code(carrying.transport(), &[actual.clone()]).unwrap();
                let mut emission = Vec::new();
                push_gamma(&mut emission, settle + 1);
                push_gamma(&mut emission, length);
                push_gamma(&mut emission, ring_t);
                push_gamma(&mut emission, hop);
                let header = emission.len();
                push(&mut emission, usize::from(word.start_class().unwrap()), 2);
                push(&mut emission, frame, frame_width);
                push_gamma(&mut emission, classes);
                for &a in &dictionary {
                    push(&mut emission, usize::try_from(a + 2).unwrap(), 3);
                }
                emission.extend(&code);
                let decoded = decode_section(&emission, &family);
                assert_eq!(
                    decoded,
                    DecodedSection { settle, length, ring: ring_t, hop, word: word.clone() },
                    "F3 ({name}) frame {:?}: the emission decodes the whole word, its placement and clock",
                    helix.periods()
                );
                assert_eq!(decoded.word.winding(), word.winding());
                let (near_bits, raw_bits) = near.bits();
                println!(
                    "  F3 frame {:?} (index {frame}): emission {} bits after a {header}-bit header (located code {}), against near-return {} and spelled {}",
                    helix.periods(),
                    emission.len() - header,
                    code.len(),
                    near_bits + 2,
                    raw_bits + 2
                );
                emitted += 1;
            }
        }
        println!("  ({name}) frames entered {entered} (aeons closed per frame {aeons:?}), paired {paired}, emitted {emitted}");
        assert!(entered > 0, "F1 ({name}): some declared frame carries the cycle");
    }
}

/// The maximal runs of `[0, length)` between the departures, nonempty, in clock order.
fn runs_between(length: usize, departures: &[usize]) -> Vec<std::ops::Range<usize>> {
    let mut runs = Vec::new();
    let mut start = 0;
    for &k in departures.iter().chain(std::iter::once(&length)) {
        if k > start {
            runs.push(start..k);
        }
        start = k + 1;
    }
    runs
}

/// **The independent decoder of §28a** (R3): the header, start class, frame and dictionary as in
/// [`decode_section`]; then the departures (count, each gap and advance); the run lengths follow from
/// them and the window length; `read_located` returns the runs; the departures are interleaved and the
/// classes and crossings follow by `land` from the start class.
fn decode_runs(emission: &[bool], family: &FrameFamily) -> DecodedSection {
    use holonics::compression::keys::transport::read_located;
    use holonics::hnn::dynamic_section::{SectionSymbol, land};
    use holonics::hnn::section_lock::SectionWord;
    let mut bits = emission.iter().copied();
    let settle = pull_gamma(&mut bits) - 1;
    let length = pull_gamma(&mut bits);
    let ring = pull_gamma(&mut bits);
    let hop = pull_gamma(&mut bits);
    let start = u8::try_from(pull(&mut bits, 2)).unwrap();
    let helix = &family.frames()[pull(&mut bits, index_bits(family.frames().len()))];
    let classes = pull_gamma(&mut bits);
    let dictionary: Vec<i8> = (0..classes)
        .map(|_| i8::try_from(pull(&mut bits, 3)).unwrap() - 2)
        .collect();
    let count = pull_gamma(&mut bits) - 1;
    let mut at: isize = -1;
    let departures: Vec<(usize, i8)> = (0..count)
        .map(|_| {
            at += pull_gamma(&mut bits) as isize;
            (at as usize, i8::try_from(pull(&mut bits, 3)).unwrap() - 2)
        })
        .collect();
    let positions: Vec<usize> = departures.iter().map(|&(k, _)| k).collect();
    let runs = runs_between(length, &positions);
    let rest: Vec<bool> = bits.collect();
    let lengths: Vec<usize> = runs.iter().map(|r| r.len()).collect();
    let read = read_located(helix, classes, &rest, &lengths).unwrap();
    let mut advances = vec![0i8; length];
    for (run, ordinals) in runs.iter().zip(&read) {
        for (k, &o) in run.clone().zip(ordinals) {
            advances[k] = dictionary[o];
        }
    }
    for &(k, advance) in &departures {
        advances[k] = advance;
    }
    let mut class = start;
    let symbols = advances
        .iter()
        .map(|&advance| {
            let (crossing, landed) = land(class, advance).unwrap();
            let symbol = SectionSymbol { class, advance, crossing };
            class = landed;
            symbol
        })
        .collect();
    DecodedSection {
        settle,
        length,
        ring,
        hop,
        word: SectionWord::new(symbols).unwrap(),
    }
}

/// **The departed section word enters as its runs in the cycle's chart, its departures the residual**
/// (bank record §28a). §28 measured that a departure outside the cycle's support `S` has no class of
/// the cycle's located chart (the chart's cokernel). The window's maximal runs inside `S` are the
/// passages: founded together by the located chart, each at its own key, encoded on
/// `field_on(helix.periods())`, admitted, and ingested in clock order into one moment (R1); the pair
/// is located from all the runs' stations, each run's repair residual empty (R2); the emission
/// (header, start class, frame, dictionary `S`, the departures by gap and advance, the runs' located
/// code) decodes to the whole word (R3), charged beside the near-return and the spelled word (R4).
#[test]
fn a_departed_section_word_enters_as_its_runs_in_the_cycles_chart_with_its_departures_the_residual() {
    use holonics::compression::keys::repair::{DamagedPassage, residual_code};
    use holonics::compression::keys::transport::located_code;
    use holonics::hnn::keys::{PairLocation, damaged_station_pairs};
    use holonics::hnn::section_lock::{LockReader, LockWindow, Settled};
    use holonics::hnn::wave::{MatchedWave, WavePort};
    use holonics::hnn::{Current, ExecutionPort, Reference};
    let f1 = [-9i64, -9, -2, -2, 5, 5, 12];
    let (settle, length, ring_t, hop) = (120usize, 120usize, 1usize, 1usize);
    let window = LockWindow::new(settle, length).unwrap();
    let family = FrameFamily::pairs(9).unwrap();
    let frame_width = index_bits(family.frames().len());
    let mut tone: Vec<i64> = (0..240).map(|k| f1[k % 7]).collect();
    tone[180] += 7;
    let operands = section_ring(ring_t as i64);
    let wave = MatchedWave::new(
        operands.admittance().clone(),
        operands.hop().clone(),
        tone.iter().map(|&x| integer(x)).collect(),
    )
    .unwrap();
    let mut port = WavePort::at_rest(operands, 0).unwrap();
    let mut reader = LockReader::new(window);
    reader.observe(port.phase_point()).unwrap();
    for tick in port.receive(&wave).unwrap() {
        let tick = tick.unwrap();
        reader.observe([tick.step.state[1][0].clone(), tick.step.state[0][0].clone()]).unwrap();
    }
    let settled = reader.finish().unwrap();
    let near = settled.near_return(&window).unwrap();
    let Settled::Word(word) = &settled else {
        panic!("the ring left rest")
    };
    let advances: Vec<i8> = word.symbols().iter().map(|s| s.advance).collect();
    let tau = near.period();
    let defects: Vec<usize> = near.defects().iter().map(|&(k, _)| k).collect();
    // The cycle's advances and its support `S`, in order of first occurrence.
    let cycle: Vec<i8> = (0..tau)
        .map(|j| advances[(j..length).step_by(tau).find(|k| !defects.contains(k)).unwrap()])
        .collect();
    let mut support: Vec<i8> = Vec::new();
    for &a in &cycle {
        if !support.contains(&a) {
            support.push(a);
        }
    }
    let classes = support.len();
    let ordinal = |a: i8| support.iter().position(|&s| s == a);
    let periodic: Vec<usize> = (0..length).map(|k| ordinal(cycle[k % tau]).unwrap()).collect();
    // The departures: the cells outside the chart's support.
    let departures: Vec<usize> = (0..length).filter(|&k| ordinal(advances[k]).is_none()).collect();
    let runs = runs_between(length, &departures);
    let passages: Vec<Vec<usize>> = runs
        .iter()
        .map(|run| run.clone().map(|k| ordinal(advances[k]).unwrap()).collect())
        .collect();
    let location = family.locate(classes, &[periodic.clone()]).unwrap();
    println!(
        "§28a: τ {tau}, support {support:?}, departures {departures:?}, runs {:?}; tally {:?}",
        runs,
        location.tally()
    );
    assert_eq!(location.carrying().count(), 18, "R1: the cycle in S carries on the clean tone's 18 frames");
    let (mut paired, mut emitted) = (0, 0);
    let mut aeons = Vec::new();
    for (helix, carrying) in location.carrying() {
        let frame = family.frames().iter().position(|h| h.periods() == helix.periods()).unwrap();
        // R1: the runs enter, in clock order, into one moment.
        let located = PassageChart::located(carrying.location(), &passages).unwrap();
        let encoding = Encoding::found(&located).unwrap();
        let field = field_on(helix.periods());
        let encoded = Encoded::through(&encoding, &located, &field, &passages).unwrap();
        let reference = Reference::new(64, u64::MAX);
        let mut resident = reference.mount(&field, &Current::at_rest(&field)).unwrap();
        let mut moment = None;
        let mut closed = 0;
        for passage in &encoded {
            field.admit(passage).unwrap();
            let (id, aeons) = ingest_whole(&reference, &mut resident, moment, passage);
            moment = Some(id);
            closed += aeons;
        }
        aeons.push(closed);
        // R2: the pair from every run's stations.
        let d = helix.cells() as usize;
        let receiving = helix.periods().len() - 1;
        if d > tau {
            let mut pair = PairLocation::open(&field, receiving);
            let damaged: Vec<DamagedPassage> =
                encoded.iter().map(|passage| DamagedPassage::encoded(passage, &[], 1).unwrap()).collect();
            for passage in &damaged {
                for (_, readings) in damaged_station_pairs(&field, receiving, passage).unwrap() {
                    pair.observe(&readings);
                }
            }
            let survivors = pair.survivors();
            let located_pair = survivors.located().unwrap_or_else(|| {
                panic!("R2 frame {:?}: no pair located; surviving {:?}", helix.periods(), survivors.distances())
            });
            let relation = located_pair.relation(&field, receiving, encoded[0].classes()).unwrap();
            for (passage, run_cells) in damaged.iter().zip(&encoded) {
                let cells: Vec<usize> = run_cells.classes_read().collect();
                assert_eq!(residual_code(&cells, passage, &relation).unwrap(), Vec::<bool>::new(), "R2: a run holds no departure");
            }
            println!(
                "  R2 frame {:?} (index {frame}): pair (δ {}, map {:?}), surviving {:?}",
                helix.periods(),
                located_pair.offset,
                located_pair.map,
                survivors.distances()
            );
            paired += 1;
        }
        // R3: the emission and the independent decoder.
        if d == classes {
            let code = located_code(carrying.transport(), &passages).unwrap();
            let mut emission = Vec::new();
            push_gamma(&mut emission, settle + 1);
            push_gamma(&mut emission, length);
            push_gamma(&mut emission, ring_t);
            push_gamma(&mut emission, hop);
            let header = emission.len();
            push(&mut emission, usize::from(word.start_class().unwrap()), 2);
            push(&mut emission, frame, frame_width);
            push_gamma(&mut emission, classes);
            for &a in &support {
                push(&mut emission, usize::try_from(a + 2).unwrap(), 3);
            }
            push_gamma(&mut emission, departures.len() + 1);
            let mut at: isize = -1;
            for &k in &departures {
                push_gamma(&mut emission, (k as isize - at) as usize);
                push(&mut emission, usize::try_from(advances[k] + 2).unwrap(), 3);
                at = k as isize;
            }
            let residual = emission.len() - header;
            emission.extend(&code);
            let decoded = decode_runs(&emission, &family);
            assert_eq!(
                decoded,
                DecodedSection { settle, length, ring: ring_t, hop, word: word.clone() },
                "R3 frame {:?}: the emission decodes the whole departed word, its placement and clock",
                helix.periods()
            );
            let (near_bits, raw_bits) = near.bits();
            println!(
                "  R3 frame {:?} (index {frame}): emission {} bits after a {header}-bit header (start, frame, dictionary and departures {residual}; the runs' located code {}), against near-return {} and spelled {}",
                helix.periods(),
                emission.len() - header,
                code.len(),
                near_bits + 2,
                raw_bits + 2
            );
            emitted += 1;
        }
    }
    println!("  §28a: frames entered 18 (aeons closed per frame {aeons:?}), paired {paired}, emitted {emitted}");
    assert!(emitted > 0, "R3: some carrying frame's code ranks the support");
}

// -------------------------------------------------------------------------------------------
// the field learns the section word online (the online-learning record §1)

/// The clean F1 section word of the ring `t = 1` over the window opening at `settle` and running
/// `length` ticks: its advances read as their own ordinals (the dictionary in order of first
/// occurrence), and the near-return's period of the word's first `prefix` ticks alone (the
/// development prefix; the online-learning record §10).
fn clean_section_word(settle: usize, length: usize, prefix: usize) -> (Vec<usize>, Vec<i8>, usize) {
    use holonics::hnn::section_lock::{LockReader, LockWindow, Settled};
    use holonics::hnn::wave::{MatchedWave, WavePort};
    let f1 = [-9i64, -9, -2, -2, 5, 5, 12];
    let tone: Vec<i64> = (0..settle + length).map(|k| f1[k % 7]).collect();
    let read = |window: LockWindow| -> Settled {
        let operands = section_ring(1);
        let wave = MatchedWave::new(
            operands.admittance().clone(),
            operands.hop().clone(),
            tone.iter().map(|&x| integer(x)).collect(),
        )
        .unwrap();
        let mut port = WavePort::at_rest(operands, 0).unwrap();
        let mut reader = LockReader::new(window);
        reader.observe(port.phase_point()).unwrap();
        for tick in port.receive(&wave).unwrap() {
            let tick = tick.unwrap();
            reader.observe([tick.step.state[1][0].clone(), tick.step.state[0][0].clone()]).unwrap();
        }
        reader.finish().unwrap()
    };
    let development = LockWindow::new(settle, prefix).unwrap();
    let tau = read(development).near_return(&development).unwrap().period();
    let Settled::Word(word) = read(LockWindow::new(settle, length).unwrap()) else {
        panic!("the ring left rest")
    };
    // The dictionary is read from the development prefix alone (the online-learning record §12): a
    // later advance outside it has no ordinal, and is refused rather than added.
    let mut dictionary: Vec<i8> = Vec::new();
    for symbol in &word.symbols()[..prefix] {
        if !dictionary.contains(&symbol.advance) {
            dictionary.push(symbol.advance);
        }
    }
    let ordinals = word
        .symbols()
        .iter()
        .map(|symbol| dictionary.iter().position(|&a| a == symbol.advance).expect("an advance of the prefix's dictionary"))
        .collect();
    (ordinals, dictionary, tau)
}

/// **The field learns a ring's section word online, its chart pinned from a development prefix**
/// (the online-learning record §1–§10). For two openings of the clean F1 window (`settle` 120 and
/// 123, a shifted phase of the same cycle), the cycle's period and the located chart are read from
/// the word's first 28 cells only and frozen; the field declared on each carrying frame whose
/// receiving cells equal the support ingests the prefix, then each later cell is coded at the
/// receiver's population (the compare's receipt) before it is read: the learner deposits, the twin
/// discards its staged deposit. The receiver addresses by cells alone, or by cells and the hidden
/// ring's phase class (`Phase(0, d_0)`, the located navigator's clock, read after each received
/// cell). Asserts, on cells `60 … 119`: C1, the learner below its twin; with the clock letter, C2″
/// (every cell of the last two cycles below one bit) and C3″ (the clocked learner's code below the
/// cell-only learner's); and reports the letters' description charge (`Field::describe`) and the
/// frozen chart's located code beside them.
#[test]
fn the_field_learns_a_rings_section_word_online() {
    use holonics::compression::keys::transport::located_code;
    use holonics::hnn::port::ReceiptDetail;
    use holonics::hnn::receiving::{Feature, FeatureFamily};
    use holonics::hnn::{Current, ExecutionPort, Handle, Reference};
    use std::time::Instant;
    let (length, prefix) = (120usize, 28usize);
    let started = Instant::now();
    let mut read = 0;
    for settle in [120usize, 123] {
        let (actual, dictionary, tau) = clean_section_word(settle, length, prefix);
        // The development prefix alone founds the chart: its cycle, located and frozen.
        let periodic: Vec<usize> = (0..prefix).map(|k| actual[k % tau]).collect();
        let family = FrameFamily::pairs(9).unwrap();
        let location = family.locate(dictionary.len(), &[periodic.clone()]).unwrap();
        for (helix, carrying) in location.carrying() {
            if helix.cells() as usize != dictionary.len() {
                continue;
            }
            read += 1;
            let located = PassageChart::located(carrying.location(), &[actual[..prefix].to_vec()]).unwrap();
            let encoding = Encoding::found(&located).unwrap();
            let chart_bits = located_code(carrying.transport(), &[actual[..prefix].to_vec()]).unwrap().len();
            let mut learner_sums = Vec::new();
            let mut letters_charge_clocked = 0i64;
            for clocked in [false, true] {
                let plain = field_on(helix.periods());
                let field = if clocked {
                    let letter = Feature::Phase { ring: 0, grain: helix.periods()[0] };
                    plain.clone().with_letter_family(FeatureFamily::new(vec![letter]).unwrap()).unwrap()
                } else {
                    plain.clone()
                };
                let letters_charge = field.describe(u64::MAX, 64).len() as i64 - plain.describe(u64::MAX, 64).len() as i64;
                let encoded = Encoded::through(&encoding, &located, &field, &[actual.clone()]).unwrap().remove(0);
                let mut sums = Vec::new();
                let mut continued = 0;
                let mut minus = Vec::new();
                for learner in [true, false] {
                    let reference = Reference::new(64, u64::MAX);
                    let mut resident = reference.mount(&field, &Current::at_rest(&field)).unwrap();
                    let (moment, _) = ingest_whole(&reference, &mut resident, None, &encoded.part(0..prefix).unwrap());
                    let phases = resident.admitted()[0].clone();
                    let (mut lower, mut upper) = (rat(0, 1), rat(0, 1));
                    for n in prefix..length {
                        let (pending, _) = reference.refine(&mut resident, &moment, &phases).unwrap();
                        let (staged, compared) = reference
                            .compare(&mut resident, pending, &encoded.part(n..n + 1).unwrap())
                            .unwrap();
                        let code = match &compared.receipt.detail {
                            ReceiptDetail::Compare { code_length, .. } => code_length.clone(),
                            _ => panic!("a compare's receipt"),
                        };
                        if n >= length / 2 {
                            lower = lower + &code.lower;
                            upper = upper + &code.upper;
                        }
                        if learner {
                            reference.deposit(&mut resident, staged).unwrap();
                            if n >= length - 2 * tau {
                                if code.upper < rat(1, 1) {
                                    continued += 1;
                                }
                                if dictionary[actual[n]] == -2 {
                                    minus.push((n, code.clone()));
                                }
                            }
                        } else {
                            reference.discard(&mut resident, Handle::Staged(staged)).unwrap();
                        }
                        ingest_whole(&reference, &mut resident, Some(moment), &encoded.part(n..n + 1).unwrap());
                    }
                    sums.push((lower, upper));
                }
                println!(
                    "§10 settle {settle} frame {:?} clocked {clocked}: τ {tau} from the {prefix}-cell prefix; cells {}..{} population, learner [{}, {}] against twin [{}, {}]; continued {continued} of {}; the -2 cells {:?}; letters charge {letters_charge} bits; frozen chart {chart_bits} bits ({} ms)",
                    helix.periods(),
                    length / 2,
                    length,
                    sums[0].0,
                    sums[0].1,
                    sums[1].0,
                    sums[1].1,
                    2 * tau,
                    minus.iter().map(|(n, c)| (*n, c.upper.clone())).collect::<Vec<_>>(),
                    started.elapsed().as_millis()
                );
                assert!(sums[0].1 < sums[1].0, "C1: the learner codes the second half below its twin");
                if clocked {
                    assert_eq!(continued, 2 * tau, "C2'': the clocked learner codes the last two cycles below one bit");
                    assert!(letters_charge > 0, "the declared letters are charged in the field's code");
                } else {
                    assert!(continued < 2 * tau, "cell letters alone: the majority read (§3, §4)");
                }
                learner_sums.push(sums[0].clone());
                if clocked {
                    letters_charge_clocked = letters_charge;
                }
            }
            println!(
                "§10 settle {settle} frame {:?}: C3'' the clocked learner's upper {} against the cell-only learner's lower {}",
                helix.periods(),
                learner_sums[1].1,
                learner_sums[0].0
            );
            // C3'' charged: the clocked learner's code plus the letters' declaration in the field's
            // code lies below the cell-only learner's (§10, §13).
            let charged = &learner_sums[1].1 + integer(letters_charge_clocked);
            assert!(charged < learner_sums[0].0, "C3'': the clock letter lowers the learner's code, its charge included");
        }
    }
    assert!(read > 0);
}

// -------------------------------------------------------------------------------------------
// the field decodes the tone (the online-learning record §9)

/// The clean F1 tone's samples over ticks `0 … settle + length`.
fn clean_tone(settle: usize, length: usize) -> Vec<i64> {
    let f1 = [-9i64, -9, -2, -2, 5, 5, 12];
    (0..settle + length).map(|k| f1[k % 7]).collect()
}

/// **The exact interval code** (the boundary codec of §9): a code point narrowed by each cell's
/// exact mass, its codeword the shortest dyadic inside the final interval. Exact rationals; the
/// field's face is the model and the code learns nothing.
struct IntervalCode {
    low: holonics::ratio::Rat,
    width: holonics::ratio::Rat,
}

impl IntervalCode {
    fn new() -> Self {
        Self { low: rat(0, 1), width: rat(1, 1) }
    }

    /// Narrow by class `class` under the masses `p` (summing to one).
    fn narrow(&mut self, p: &[holonics::ratio::Rat], class: usize) {
        let below: holonics::ratio::Rat = p[..class].iter().fold(rat(0, 1), |sum, mass| sum + mass);
        self.low = &self.low + &self.width * below;
        self.width = &self.width * &p[class];
    }

    /// The shortest dyadic `m / 2^k` in `[low, low + width)`, as its `k` bits.
    fn finish(&self) -> Vec<bool> {
        use num_bigint::BigInt;
        let high = &self.low + &self.width;
        let mut k = 0usize;
        loop {
            let scale = holonics::ratio::Rat::from_integer(BigInt::from(1) << k);
            let m = (&self.low * &scale).ceil();
            if m < &high * &scale {
                let m = m.to_integer();
                return (0..k).rev().map(|bit| (&m >> bit) % 2 == BigInt::from(1)).collect();
            }
            k += 1;
        }
    }

    /// The decoder's class under `p` at the code point `point`, and its narrowing.
    fn decode(&mut self, p: &[holonics::ratio::Rat], point: &holonics::ratio::Rat) -> usize {
        let mut below = rat(0, 1);
        for (class, mass) in p.iter().enumerate() {
            let next = &below + mass;
            if *point < &self.low + &self.width * &next {
                self.narrow(p, class);
                return class;
            }
            below = next;
        }
        unreachable!("the code point lies in the unit interval")
    }
}

/// What the tone's decoder is given (the online-learning record §9, §12): the declared field (its
/// frame, letters and receiver), the located chart and its encoding founded from the prefix, the
/// prefix's cells as ordinals, the prefix's dictionary, the ring and the window's opening state,
/// the window's clocks, and the sample grid. Nothing of the word after the prefix.
struct ToneContext {
    field: Field,
    encoding: Encoding,
    located: PassageChart,
    prefix_ordinals: Vec<usize>,
    dictionary: Vec<i8>,
    operands: holonics::hnn::ring::ResonatorOperands,
    opening: [Vec<holonics::ratio::Rat>; 2],
    settle: usize,
    length: usize,
    grain: holonics::ratio::Rat,
    range: (num_bigint::BigInt, num_bigint::BigInt),
}

impl ToneContext {
    /// One ordinal as a one-cell passage through the chart.
    fn cell(&self, ordinal: usize) -> Encoded {
        Encoded::through(&self.encoding, &self.located, &self.field, &[vec![ordinal]]).unwrap().remove(0)
    }

    /// The chart's class of each ordinal and back, read from the prefix alone.
    fn classes(&self) -> Vec<Option<usize>> {
        let prefix = Encoded::through(&self.encoding, &self.located, &self.field, &[self.prefix_ordinals.clone()])
            .unwrap()
            .remove(0);
        let mut ordinal_of = vec![None; prefix.classes()];
        for (class, &ordinal) in prefix.classes_read().zip(&self.prefix_ordinals) {
            ordinal_of[class] = Some(ordinal);
        }
        ordinal_of
    }

    /// **The field's online pass** over the continuation: per cell the released face's exact masses
    /// (or the uniform masses of a typed hold), the class `choose` returns, then compare, deposit and
    /// ingest of that class. Returns the classes and the holds.
    fn field_pass(&self, choose: &mut dyn FnMut(usize, &[holonics::ratio::Rat]) -> usize) -> (Vec<usize>, usize) {
        use holonics::hnn::{Current, ExecutionPort, Reference};
        use holonics::receiver::release::{BeyondTolerance, DecisionRule, WithinTolerance};
        let releasing = DecisionRule::new("release at the grain", WithinTolerance::Release, BeyondTolerance::Hold);
        let ordinal_of = self.classes();
        let reference = Reference::new(64, u64::MAX);
        let mut resident = reference.mount(&self.field, &Current::at_rest(&self.field)).unwrap();
        let prefix = Encoded::through(&self.encoding, &self.located, &self.field, &[self.prefix_ordinals.clone()])
            .unwrap()
            .remove(0);
        let (moment, _) = ingest_whole(&reference, &mut resident, None, &prefix);
        let phases = resident.admitted()[0].clone();
        let mut classes = Vec::new();
        let mut held = 0;
        for n in self.prefix_ordinals.len()..self.length {
            let (pending, _) = reference.refine(&mut resident, &moment, &phases).unwrap();
            let released = reference.release(&mut resident, &pending, &releasing).unwrap();
            let masses = match released.forward.into_released() {
                Some(faces) => faces.faces[0].odometer_masses().unwrap(),
                None => {
                    held += 1;
                    vec![rat(1, prefix.classes() as i64); prefix.classes()]
                }
            };
            let class = choose(n, &masses);
            let target = self.cell(ordinal_of[class].unwrap());
            assert_eq!(target.classes_read().next(), Some(class));
            let (staged, _) = reference.compare(&mut resident, pending, &target).unwrap();
            reference.deposit(&mut resident, staged).unwrap();
            ingest_whole(&reference, &mut resident, Some(moment), &target);
            classes.push(class);
        }
        (classes, held)
    }
}

/// Elias gamma of `n ≥ 1` onto a bit stream, and its reader.
fn gamma_push(bits: &mut Vec<bool>, n: usize) {
    let width = (usize::BITS - n.leading_zeros()) as usize;
    bits.extend(std::iter::repeat_n(false, width - 1));
    bits.extend((0..width).rev().map(|k| (n >> k) & 1 == 1));
}

fn gamma_pull(bits: &mut impl Iterator<Item = bool>) -> usize {
    let mut zeros = 0;
    while !bits.next().expect("a gamma code") {
        zeros += 1;
    }
    (0..zeros).fold(1, |value, _| (value << 1) | usize::from(bits.next().expect("a gamma body")))
}

/// **The tone's decoder** (§9, §12): from the context and one self-delimiting stream alone (the class
/// code's length in Elias gamma, the class code, then each tick's index in its landing cell's drive
/// interval), the window's samples. It replays the field from the classes it decodes, decodes each
/// landing by the carry law, and checks each decoded sample's landing.
fn decode_tone(context: &ToneContext, stream: &[bool]) -> Vec<num_bigint::BigInt> {
    use holonics::hnn::dynamic_section::{land, quadrant};
    use holonics::hnn::ring::ResonatorRemainders;
    use num_bigint::BigInt;
    let mut bits = stream.iter().copied();
    let length = gamma_pull(&mut bits) - 1;
    let class_bits: Vec<bool> = (0..length).map(|_| bits.next().unwrap()).collect();
    let point = class_bits.iter().fold((rat(0, 1), rat(1, 2)), |(value, unit), &bit| {
        (if bit { value + &unit } else { value }, unit / integer(2))
    }).0;
    let mut decoding = IntervalCode::new();
    let (continuation, _) = context.field_pass(&mut |_, masses| decoding.decode(masses, &point));
    let ordinal_of = context.classes();
    let prefix_classes: Vec<usize> = {
        let mut of: Vec<(usize, usize)> = Vec::new();
        for (class, ordinal) in ordinal_of.iter().enumerate() {
            if let Some(ordinal) = ordinal {
                of.push((*ordinal, class));
            }
        }
        context.prefix_ordinals.iter().map(|o| of.iter().find(|(x, _)| x == o).unwrap().1).collect()
    };
    // Each decoded chart cell denotes an advance (its ordinal's label in the dictionary); the
    // section symbols follow by the carry law from the opening's class, and the word is admitted.
    let start = quadrant(&[context.opening[1][0].clone(), context.opening[0][0].clone()]).unwrap();
    let mut class = start;
    let mut symbols = Vec::with_capacity(context.length);
    for &cell in prefix_classes.iter().chain(&continuation) {
        let advance = context.dictionary[ordinal_of[cell].unwrap()];
        let (crossing, landed) = land(class, advance).unwrap();
        symbols.push(holonics::hnn::dynamic_section::SectionSymbol { class, advance, crossing });
        class = landed;
    }
    let word = holonics::hnn::section_lock::SectionWord::new(symbols).expect("the decoded symbols are a section word");
    let landings: Vec<u8> = word
        .symbols()
        .iter()
        .map(|symbol| land(symbol.class, symbol.advance).unwrap().1)
        .collect();
    let zero = ResonatorRemainders::default();
    let mut state = context.opening.clone();
    let mut samples = Vec::with_capacity(context.length);
    for k in 0..context.length {
        let n = context.settle + k;
        let (lo, hi) = context
            .operands
            .drive_interval(n, 0, [&state[0], &state[1]], Some(landings[k]), None, &context.grain, context.range.clone())
            .unwrap();
        let width = (&hi - &lo).bits() as usize;
        let index = (0..width).fold(BigInt::from(0), |value, _| (value << 1) + BigInt::from(u8::from(bits.next().unwrap())));
        let sample = &lo + index;
        let step = context
            .operands
            .step(n, &[holonics::ratio::Rat::from_integer(sample.clone()), rat(0, 1)], [&state[0], &state[1]], &zero, None)
            .unwrap();
        assert_eq!(quadrant(&[step.state[1][0].clone(), step.state[0][0].clone()]), Some(landings[k]), "the landing at tick {n}");
        samples.push(sample);
        state = [step.state[0].clone(), step.state[1].clone()];
    }
    assert!(bits.next().is_none(), "the stream ends with the window");
    samples
}

/// **The field decodes the tone from its released face** (the online-learning record §9, §12). On frame
/// `[7, 2]`, with the clocked receivers and the chart pinned from the word's first 28 cells, the
/// encoder runs the learner online and writes one self-delimiting stream: the class code under the
/// field's released faces (interval-coded, its length in Elias gamma), then each tick's index in its
/// landing cell's drive interval (the within-cell fibre). The decoder (`decode_tone`) is given that
/// stream and the declared context (`ToneContext`: nothing of the word after the prefix) and returns
/// every sample of the window exactly (D1); the charges are reported (D2) and every hold (D3).
#[test]
fn the_field_decodes_the_tone_from_its_released_face() {
    use holonics::hnn::dynamic_section::quadrant;
    use holonics::hnn::receiving::{Feature, FeatureFamily};
    use holonics::hnn::ring::ResonatorRemainders;
    use num_bigint::BigInt;
    let (settle, length, prefix) = (120usize, 120usize, 28usize);
    let (actual, dictionary, tau) = clean_section_word(settle, length, prefix);
    let tone = clean_tone(settle, length);
    let periodic: Vec<usize> = (0..prefix).map(|k| actual[k % tau]).collect();
    let family = FrameFamily::pairs(9).unwrap();
    let location = family.locate(dictionary.len(), &[periodic]).unwrap();
    let (helix, carrying) = location
        .carrying()
        .find(|(helix, _)| helix.periods() == [7, 2])
        .expect("the frame [7, 2] carries the prefix's cycle");
    let located = PassageChart::located(carrying.location(), &[actual[..prefix].to_vec()]).unwrap();
    let encoding = Encoding::found(&located).unwrap();
    let letter = Feature::Phase { ring: 0, grain: helix.periods()[0] };
    let field = field_on(helix.periods()).with_letter_family(FeatureFamily::new(vec![letter]).unwrap()).unwrap();
    let operands = section_ring(1);
    let opening = {
        let mut port = holonics::hnn::wave::WavePort::at_rest(operands.clone(), 0).unwrap();
        let wave = holonics::hnn::wave::MatchedWave::new(
            operands.admittance().clone(),
            operands.hop().clone(),
            tone[..settle].iter().map(|&x| integer(x)).collect(),
        )
        .unwrap();
        for tick in port.receive(&wave).unwrap() {
            tick.unwrap();
        }
        port.state().map(<[holonics::ratio::Rat]>::to_vec)
    };
    let context = ToneContext {
        field,
        encoding,
        located,
        prefix_ordinals: actual[..prefix].to_vec(),
        dictionary,
        operands,
        opening,
        settle,
        length,
        grain: rat(1, 1),
        range: (BigInt::from(-32), BigInt::from(31)),
    };
    // The encoder: the actual continuation's classes through the chart, coded under the field's faces.
    let ordinal_of = context.classes();
    let class_of = |ordinal: usize| ordinal_of.iter().position(|o| *o == Some(ordinal)).unwrap();
    let mut code = IntervalCode::new();
    let (classes, held) = context.field_pass(&mut |n, masses| {
        let class = class_of(actual[n]);
        code.narrow(masses, class);
        class
    });
    let class_bits = code.finish();
    let mut index_bits: Vec<bool> = Vec::new();
    let mut state = context.opening.clone();
    let zero = ResonatorRemainders::default();
    for k in 0..length {
        let n = settle + k;
        let step = context.operands.step(n, &[integer(tone[n]), rat(0, 1)], [&state[0], &state[1]], &zero, None).unwrap();
        let landing = quadrant(&[step.state[1][0].clone(), step.state[0][0].clone()]);
        let (lo, hi) = context
            .operands
            .drive_interval(n, 0, [&state[0], &state[1]], landing, None, &context.grain, context.range.clone())
            .unwrap();
        let index = BigInt::from(tone[n]) - &lo;
        let width = (&hi - &lo).bits() as usize;
        index_bits.extend((0..width).rev().map(|bit| (&index >> bit) % 2 == BigInt::from(1)));
        state = [step.state[0].clone(), step.state[1].clone()];
    }
    let mut stream = Vec::new();
    gamma_push(&mut stream, class_bits.len() + 1);
    let framing = stream.len();
    stream.extend(&class_bits);
    stream.extend(&index_bits);
    // The decoder: the context and the stream only.
    let samples = decode_tone(&context, &stream);
    let expected: Vec<BigInt> = tone[settle..].iter().map(|&x| BigInt::from(x)).collect();
    assert_eq!(samples, expected, "D1: every sample of the window, exactly");
    assert_eq!(classes.len(), length - prefix);
    println!(
        "§9 frame [7, 2]: D2 stream {} bits = framing {framing} + class code {} (cells {prefix}..{length}) + indices {} ({length} ticks); the prefix's {prefix} cells are context (one bit each if sent); holds {held}; the near-return codes the word in {:?}",
        stream.len(),
        class_bits.len(),
        index_bits.len(),
        settled_near_bits(settle, length)
    );
}

/// The near-return's description of the clean window (§28's reading), `(L_τ, 3L)`.
fn settled_near_bits(settle: usize, length: usize) -> (u64, u64) {
    use holonics::hnn::section_lock::{LockReader, LockWindow};
    use holonics::hnn::wave::{MatchedWave, WavePort};
    let tone = clean_tone(settle, length);
    let window = LockWindow::new(settle, length).unwrap();
    let operands = section_ring(1);
    let wave = MatchedWave::new(operands.admittance().clone(), operands.hop().clone(), tone.iter().map(|&x| integer(x)).collect()).unwrap();
    let mut port = WavePort::at_rest(operands, 0).unwrap();
    let mut reader = LockReader::new(window);
    reader.observe(port.phase_point()).unwrap();
    for tick in port.receive(&wave).unwrap() {
        let tick = tick.unwrap();
        reader.observe([tick.step.state[1][0].clone(), tick.step.state[0][0].clone()]).unwrap();
    }
    reader.finish().unwrap().near_return(&window).unwrap().bits()
}

// -------------------------------------------------------------------------------------------
// the tone's complete code, matched, and its next window from the retained field (the dated
// record of October 10, 16:30 UTC)

/// The ring's reading of the clean tone over ticks `start … start + length`, from rest: the window's
/// settled section word and its near-return.
fn tone_window(start: usize, length: usize) -> (holonics::hnn::section_lock::SectionWord, Option<holonics::hnn::section_lock::NearReturn>) {
    tone_window_of(&clean_tone(start, length), start, length)
}

/// [`tone_window`] over a given source `tone` (its samples from tick 0, at least `start + length`).
fn tone_window_of(tone: &[i64], start: usize, length: usize) -> (holonics::hnn::section_lock::SectionWord, Option<holonics::hnn::section_lock::NearReturn>) {
    use holonics::hnn::section_lock::{LockReader, LockWindow, Settled};
    use holonics::hnn::wave::{MatchedWave, WavePort};
    let tone = &tone[..start + length];
    let window = LockWindow::new(start, length).unwrap();
    let operands = section_ring(1);
    let wave = MatchedWave::new(operands.admittance().clone(), operands.hop().clone(), tone.iter().map(|&x| integer(x)).collect()).unwrap();
    let mut port = WavePort::at_rest(operands, 0).unwrap();
    let mut reader = LockReader::new(window);
    reader.observe(port.phase_point()).unwrap();
    for tick in port.receive(&wave).unwrap() {
        let tick = tick.unwrap();
        reader.observe([tick.step.state[1][0].clone(), tick.step.state[0][0].clone()]).unwrap();
    }
    let settled = reader.finish().unwrap();
    let near = settled.near_return(&window).ok();
    let Settled::Word(word) = settled else { panic!("the ring left rest") };
    (word, near)
}

/// The section ring's state after the clean tone's first `ticks` samples (the common ladder's
/// window opening).
fn tone_state(ticks: usize) -> [Vec<holonics::ratio::Rat>; 2] {
    tone_state_of(&clean_tone(ticks, 0), ticks)
}

/// [`tone_state`] over a given source `tone`.
fn tone_state_of(tone: &[i64], ticks: usize) -> [Vec<holonics::ratio::Rat>; 2] {
    let operands = section_ring(1);
    let mut port = holonics::hnn::wave::WavePort::at_rest(operands.clone(), 0).unwrap();
    let wave = holonics::hnn::wave::MatchedWave::new(
        operands.admittance().clone(),
        operands.hop().clone(),
        tone[..ticks].iter().map(|&x| integer(x)).collect(),
    )
    .unwrap();
    for tick in port.receive(&wave).unwrap() {
        tick.unwrap();
    }
    port.state().map(<[holonics::ratio::Rat]>::to_vec)
}

/// Each tick's index in its landing cell's drive interval over `start … start + length`, from
/// `state` (the within-cell fibre; identical in every codec of the comparison), and the end state.
fn tone_indices(state: &[Vec<holonics::ratio::Rat>; 2], start: usize, length: usize) -> (Vec<bool>, [Vec<holonics::ratio::Rat>; 2]) {
    tone_indices_of(&clean_tone(start, length), state, start, length)
}

/// [`tone_indices`] over a given source `tone`.
fn tone_indices_of(tone: &[i64], state: &[Vec<holonics::ratio::Rat>; 2], start: usize, length: usize) -> (Vec<bool>, [Vec<holonics::ratio::Rat>; 2]) {
    use holonics::hnn::dynamic_section::quadrant;
    use holonics::hnn::ring::ResonatorRemainders;
    use num_bigint::BigInt;
    let operands = section_ring(1);
    let zero = ResonatorRemainders::default();
    let (grain, range) = (rat(1, 1), (BigInt::from(-32), BigInt::from(31)));
    let mut state = state.clone();
    let mut bits = Vec::new();
    for n in start..start + length {
        let step = operands.step(n, &[integer(tone[n]), rat(0, 1)], [&state[0], &state[1]], &zero, None).unwrap();
        let landing = quadrant(&[step.state[1][0].clone(), step.state[0][0].clone()]);
        let (lo, hi) = operands.drive_interval(n, 0, [&state[0], &state[1]], landing, None, &grain, range.clone()).unwrap();
        let index = BigInt::from(tone[n]) - &lo;
        let width = (&hi - &lo).bits() as usize;
        bits.extend((0..width).rev().map(|bit| (&index >> bit) % 2 == BigInt::from(1)));
        state = [step.state[0].clone(), step.state[1].clone()];
    }
    (bits, state)
}

/// The fixed width of an index among `count` declared choices, `⌈log₂ count⌉`.
fn choice_width(count: usize) -> usize {
    if count <= 1 { 0 } else { (usize::BITS - (count - 1).leading_zeros()) as usize }
}

/// The decoder's own derivation of a window's context from its prefix's section word: the dictionary
/// (first appearance), the ordinals, the frame family's carrying frames over the prefix's cycle of
/// period `tau`, the frame chosen by `index`, its located chart and encoding, the letters by the
/// declared rule, and the field. Returns the context and the number of carrying frames.
fn derive_tone_context(
    prefix_word: &holonics::hnn::section_lock::SectionWord,
    tau: usize,
    index: Option<usize>,
    opening: [Vec<holonics::ratio::Rat>; 2],
    settle: usize,
    length: usize,
) -> (ToneContext, usize, usize) {
    use holonics::hnn::receiving::{Feature, FeatureFamily};
    use num_bigint::BigInt;
    let mut dictionary: Vec<i8> = Vec::new();
    for symbol in prefix_word.symbols() {
        if !dictionary.contains(&symbol.advance) {
            dictionary.push(symbol.advance);
        }
    }
    let ordinals: Vec<usize> = prefix_word.symbols().iter().map(|s| dictionary.iter().position(|&a| a == s.advance).unwrap()).collect();
    let prefix = ordinals.len();
    let periodic: Vec<usize> = (0..prefix).map(|k| ordinals[k % tau]).collect();
    let location = FrameFamily::pairs(9).unwrap().locate(dictionary.len(), &[periodic]).unwrap();
    let carrying: Vec<_> = location.carrying().collect();
    let chosen = index.unwrap_or_else(|| carrying.iter().position(|(helix, _)| helix.periods() == [7, 2]).expect("the frame [7, 2] carries the prefix's cycle"));
    let (helix, cycle) = carrying[chosen];
    let located = PassageChart::located(cycle.location(), &[ordinals.clone()]).unwrap();
    let encoding = Encoding::found(&located).unwrap();
    let letter = Feature::Phase { ring: 0, grain: helix.periods()[0] };
    let field = field_on(helix.periods()).with_letter_family(FeatureFamily::new(vec![letter]).unwrap()).unwrap();
    let context = ToneContext {
        field,
        encoding,
        located,
        prefix_ordinals: ordinals,
        dictionary,
        operands: section_ring(1),
        opening,
        settle,
        length,
        grain: rat(1, 1),
        range: (BigInt::from(-32), BigInt::from(31)),
    };
    (context, carrying.len(), chosen)
}

/// A continuing field run: the reference, its resident, the open moment and the admitted phases.
struct ToneRun {
    reference: holonics::hnn::Reference,
    resident: holonics::hnn::Resident,
    moment: holonics::hnn::MomentId,
    phases: holonics::hnn::ReceivingPhases,
}

impl ToneContext {
    /// A run mounted at rest, the prefix ingested.
    fn mount_run(&self) -> ToneRun {
        use holonics::hnn::{Current, ExecutionPort, Reference};
        let reference = Reference::new(64, u64::MAX);
        let mut resident = reference.mount(&self.field, &Current::at_rest(&self.field)).unwrap();
        let prefix = Encoded::through(&self.encoding, &self.located, &self.field, &[self.prefix_ordinals.clone()]).unwrap().remove(0);
        let (moment, _) = ingest_whole(&reference, &mut resident, None, &prefix);
        let phases = resident.admitted()[0].clone();
        ToneRun { reference, resident, moment, phases }
    }

    /// `count` cells of the run (§9's step per cell): the released face's masses or a typed hold's
    /// uniform masses, the class `choose` returns, then compare, deposit and ingest of that class.
    fn pass_on(&self, run: &mut ToneRun, count: usize, choose: &mut dyn FnMut(usize, &[holonics::ratio::Rat]) -> usize) -> (Vec<usize>, usize) {
        use holonics::hnn::ExecutionPort;
        use holonics::receiver::release::{BeyondTolerance, DecisionRule, WithinTolerance};
        let releasing = DecisionRule::new("release at the grain", WithinTolerance::Release, BeyondTolerance::Hold);
        let ordinal_of = self.classes();
        let alphabet = ordinal_of.len();
        let (mut classes, mut held) = (Vec::with_capacity(count), 0);
        for k in 0..count {
            let (pending, _) = run.reference.refine(&mut run.resident, &run.moment, &run.phases).unwrap();
            let released = run.reference.release(&mut run.resident, &pending, &releasing).unwrap();
            let masses = match released.forward.into_released() {
                Some(faces) => faces.faces[0].odometer_masses().unwrap(),
                None => {
                    held += 1;
                    vec![rat(1, alphabet as i64); alphabet]
                }
            };
            let class = choose(k, &masses);
            let target = self.cell(ordinal_of[class].expect("a class of the prefix's chart"));
            let (staged, _) = run.reference.compare(&mut run.resident, pending, &target).unwrap();
            run.reference.deposit(&mut run.resident, staged).unwrap();
            ingest_whole(&run.reference, &mut run.resident, Some(run.moment), &target);
            classes.push(class);
        }
        (classes, held)
    }
}

/// **A run saved and restored cold** (K4): the resident's continuing state, written as text, read back and
/// mounted on a fresh founding constitution with the saved moment re-issued at its number and the admitted
/// phases. Every refusal is returned typed, never unwrapped.
fn restore_run(context: &ToneContext, run: &ToneRun) -> Result<ToneRun, holonics::hnn::HnnError> {
    use holonics::hnn::constitution::{Constitution, ContinuingState};
    use holonics::hnn::{Current, Reference};
    let source = context.field.sources()[0];
    let state = run.resident.continuing_state(source)?;
    let state = ContinuingState::from_text(&state.to_text())?;
    let reference = Reference::new(64, u64::MAX);
    let resident = reference.mount_continued(
        &context.field,
        &Current::at_rest(&context.field),
        Constitution::initial(&context.field, u64::MAX)?,
        &state,
    )?;
    // The cold mount is a new occurrence (G14; the endgame record §3h): the saved moment continues as the
    // remount's own re-issue at its number, never as the saved handle.
    let moment = resident
        .moments()
        .find(|moment| moment.number() == run.moment.number())
        .ok_or(holonics::hnn::HnnError::UnknownHandle { handle: holonics::hnn::Handle::Moment(run.moment) })?;
    let phases = resident.admitted()[0].clone();
    Ok(ToneRun { reference, resident, moment, phases })
}

/// The chart's class of each ordinal (the inverse of `ToneContext::classes`).
fn class_of_ordinal(context: &ToneContext, ordinal: usize) -> usize {
    context.classes().iter().position(|o| *o == Some(ordinal)).expect("an ordinal of the prefix's dictionary")
}

/// **Encode `count` cells** of `ordinals` on the run: the class code under the released faces, framed
/// as `γ(|code| + 1)` then the code. Returns the framed bits, the code's length and the holds.
fn encode_cells(context: &ToneContext, run: &mut ToneRun, ordinals: &[usize]) -> (Vec<bool>, usize, usize) {
    let classes: Vec<usize> = ordinals.iter().map(|&o| class_of_ordinal(context, o)).collect();
    let mut code = IntervalCode::new();
    let (_, held) = context.pass_on(run, classes.len(), &mut |k, masses| {
        code.narrow(masses, classes[k]);
        classes[k]
    });
    let class_bits = code.finish();
    let mut framed = Vec::new();
    gamma_push(&mut framed, class_bits.len() + 1);
    let length = class_bits.len();
    framed.extend(class_bits);
    (framed, length, held)
}

/// **Decode `count` cells and the window's samples** on the run: the framed class code, the classes
/// by replaying the field, the section symbols from the opening's class through `before` (cells the
/// decoder already holds) and the decoded cells, then each tick's index and sample. Returns the
/// samples, the end state and the decoded classes.
fn decode_cells(
    context: &ToneContext,
    run: &mut ToneRun,
    bits: &mut impl Iterator<Item = bool>,
    before: &[usize],
    count: usize,
    opening: &[Vec<holonics::ratio::Rat>; 2],
    start: usize,
    length: usize,
) -> (Vec<num_bigint::BigInt>, [Vec<holonics::ratio::Rat>; 2], Vec<usize>) {
    use holonics::hnn::dynamic_section::{land, quadrant};
    use holonics::hnn::ring::ResonatorRemainders;
    use num_bigint::BigInt;
    let code_length = gamma_pull(bits) - 1;
    let class_bits: Vec<bool> = (0..code_length).map(|_| bits.next().unwrap()).collect();
    let point = class_bits.iter().fold((rat(0, 1), rat(1, 2)), |(value, unit), &bit| {
        (if bit { value + &unit } else { value }, unit / integer(2))
    }).0;
    let mut decoding = IntervalCode::new();
    let (decoded, _) = context.pass_on(run, count, &mut |_, masses| decoding.decode(masses, &point));
    let ordinal_of = context.classes();
    let mut class = quadrant(&[opening[1][0].clone(), opening[0][0].clone()]).unwrap();
    let mut symbols = Vec::with_capacity(length);
    for &cell in before.iter().chain(&decoded) {
        let advance = context.dictionary[ordinal_of[cell].unwrap()];
        let (crossing, landed) = land(class, advance).unwrap();
        symbols.push(holonics::hnn::dynamic_section::SectionSymbol { class, advance, crossing });
        class = landed;
    }
    let word = holonics::hnn::section_lock::SectionWord::new(symbols).expect("the decoded symbols are a section word");
    let landings: Vec<u8> = word.symbols().iter().map(|s| land(s.class, s.advance).unwrap().1).collect();
    let zero = ResonatorRemainders::default();
    let mut state = opening.clone();
    let mut samples = Vec::with_capacity(length);
    for k in 0..length {
        let n = start + k;
        let (lo, hi) = context
            .operands
            .drive_interval(n, 0, [&state[0], &state[1]], Some(landings[k]), None, &context.grain, context.range.clone())
            .unwrap();
        let width = (&hi - &lo).bits() as usize;
        let index = (0..width).fold(BigInt::from(0), |value, _| (value << 1) + BigInt::from(u8::from(bits.next().unwrap())));
        let sample = &lo + index;
        let step = context
            .operands
            .step(n, &[holonics::ratio::Rat::from_integer(sample.clone()), rat(0, 1)], [&state[0], &state[1]], &zero, None)
            .unwrap();
        assert_eq!(quadrant(&[step.state[1][0].clone(), step.state[0][0].clone()]), Some(landings[k]), "the landing at tick {n}");
        samples.push(sample);
        state = [step.state[0].clone(), step.state[1].clone()];
    }
    (samples, state, decoded)
}

/// One fresh window's complete stream `D` (the record's §2): the prefix's cells by their
/// near-return code, the frame's index among the carrying frames, the framed class code of the
/// continuation, and the indices. Returns the stream, its series and the encoder's run at its end.
struct FreshWindow {
    stream: Vec<bool>,
    prefix_bits: usize,
    frame_bits: usize,
    framing_bits: usize,
    class_bits: usize,
    index_bits: usize,
    holds: usize,
    run: ToneRun,
    context: ToneContext,
}

fn encode_fresh(start: usize, length: usize, prefix: usize) -> FreshWindow {
    encode_fresh_of(&clean_tone(start, length), start, length, prefix)
}

/// [`encode_fresh`] over a given source `tone`.
fn encode_fresh_of(tone: &[i64], start: usize, length: usize, prefix: usize) -> FreshWindow {
    let opening = tone_state_of(tone, start);
    let (prefix_word, near) = tone_window_of(tone, start, prefix);
    let near = near.expect("the prefix's near-return is admitted");
    let (context, carrying, chosen) = derive_tone_context(&prefix_word, near.period(), None, opening.clone(), start, length);
    let (word, _) = tone_window_of(tone, start, length);
    assert_eq!(&word.symbols()[..prefix], prefix_word.symbols(), "the prefix window's word is the window's first cells");
    let ordinals: Vec<usize> = word
        .symbols()
        .iter()
        .map(|s| context.dictionary.iter().position(|&a| a == s.advance).expect("an advance of the prefix's dictionary"))
        .collect();
    let mut stream = near.code();
    let prefix_bits = stream.len();
    let frame_bits = choice_width(carrying);
    stream.extend((0..frame_bits).rev().map(|bit| (chosen >> bit) & 1 == 1));
    let mut run = context.mount_run();
    let (framed, class_bits, holds) = encode_cells(&context, &mut run, &ordinals[prefix..]);
    let framing_bits = framed.len() - class_bits;
    stream.extend(framed);
    let (indices, _) = tone_indices_of(tone, &opening, start, length);
    let index_bits = indices.len();
    stream.extend(indices);
    FreshWindow { stream, prefix_bits, frame_bits, framing_bits, class_bits, index_bits, holds, run, context }
}

/// The decoder of a fresh window: from the common ladder (the opening state, the window's clocks and
/// prefix length) and the stream alone it reads the prefix's word, derives the context and the frame,
/// replays the field and returns the samples, its run and the context it derived.
fn decode_fresh(stream: &[bool], opening: [Vec<holonics::ratio::Rat>; 2], start: usize, length: usize, prefix: usize) -> (Vec<num_bigint::BigInt>, ToneRun, ToneContext, [Vec<holonics::ratio::Rat>; 2]) {
    use holonics::hnn::dynamic_section::quadrant;
    use holonics::hnn::section_lock::NearReturn;
    let mut bits = stream.iter().copied();
    let tau = gamma_pull(&mut bits.clone());
    let start_class = quadrant(&[opening[1][0].clone(), opening[0][0].clone()]).unwrap();
    let prefix_word = NearReturn::read(&mut bits, start_class, prefix).unwrap();
    let (probe, carrying, _) = derive_tone_context(&prefix_word, tau, Some(0), opening.clone(), start, length);
    drop(probe);
    let width = choice_width(carrying);
    let chosen = (0..width).fold(0usize, |value, _| (value << 1) | usize::from(bits.next().unwrap()));
    let (context, _, _) = derive_tone_context(&prefix_word, tau, Some(chosen), opening.clone(), start, length);
    let mut run = context.mount_run();
    let before: Vec<usize> = context.prefix_ordinals.clone().into_iter().map(|o| class_of_ordinal(&context, o)).collect();
    let (samples, state, _) = decode_cells(&context, &mut run, &mut bits, &before, length - prefix, &opening, start, length);
    assert!(bits.next().is_none(), "the stream ends with the window");
    (samples, run, context, state)
}

/// **The tone's complete code, matched, and its next window from the retained field** (the dated
/// record of October 10, §2–§4). On the clean F1 tone, section ring 1, quarter grain, range
/// `[−32, 31]`, window `W1 = 120 … 240` and `W2 = 240 … 360`, with the common ladder (ring, grain,
/// range, clocks, each window's opening state) charged to no codec:
/// - K1: the complete stream `D(W1)` decodes every sample exactly with nothing else in memory; so do
///   `D(W2 | Θ_W1)` (the retained field, no prefix or frame sent) and `D(W2 | rest)`.
/// - K2: `R`, `C`, `S` and `D` on `W1`, each as its series.
/// - K3: `D(W2 | Θ_W1)` against `D(W2 | rest)`, as series.
/// - K4: the encoder's and the decoder's residents, each saved and restored cold, encode and decode `W2`
///   exactly as the warm ones (class bits, every sample, the end state, the stream's end), or the save
///   or restore refusal is typed and the reading is warm only.
/// The inequalities are reported, not asserted: the record claims them only where they are strict.
#[test]
fn the_tones_complete_code_matched_and_its_next_window_from_the_retained_field() {
    use num_bigint::BigInt;
    let (settle, length, prefix) = (120usize, 120usize, 28usize);
    let next = settle + length;
    let tone: Vec<BigInt> = clean_tone(next, length).into_iter().map(BigInt::from).collect();

    // W1: the fresh complete stream and its matched codecs.
    let mut w1 = encode_fresh(settle, length, prefix);
    let opening = tone_state(settle);
    let (samples, mut decoder_run, decoder_context, decoder_state) = decode_fresh(&w1.stream, opening.clone(), settle, length, prefix);
    assert_eq!(samples, tone[settle..next].to_vec(), "K1: W1 exactly from D's complete stream");
    assert_eq!(decoder_context.dictionary, w1.context.dictionary);
    assert_eq!(decoder_context.prefix_ordinals, w1.context.prefix_ordinals);
    let (_, window_near) = tone_window(settle, length);
    let section = match &window_near {
        Some(near) => 1 + near.bits().0 as usize + w1.index_bits,
        None => 1 + 3 * length + w1.index_bits,
    };
    println!(
        "K2 W1 (ticks {settle}..{next}): R {} = {length} x 6; C {} = cells {} + indices {}; S {section} = flag 1 + L_tau {:?} + indices {}; D {} = prefix L_tau {} + frame {} + framing {} + class {} + indices {}; holds {}",
        6 * length,
        3 * length + w1.index_bits,
        3 * length,
        w1.index_bits,
        window_near.as_ref().map(|near| near.bits()),
        w1.index_bits,
        w1.stream.len(),
        w1.prefix_bits,
        w1.frame_bits,
        w1.framing_bits,
        w1.class_bits,
        w1.index_bits,
        w1.holds,
    );

    // W2 from the retained field: the encoder's and the decoder's runs continue.
    let (w2_word, _) = tone_window(settle, 2 * length);
    let w2_ordinals: Vec<usize> = w2_word.symbols()[length..]
        .iter()
        .map(|s| w1.context.dictionary.iter().position(|&a| a == s.advance).expect("W2's advances are W1's dictionary's"))
        .collect();
    let w2_opening = tone_state(next);
    assert_eq!(decoder_state, w2_opening, "the decoder holds W2's opening from W1");
    // K4: both residents saved and restored cold before the warm runs move on; refusals typed.
    let cold_encoder = restore_run(&w1.context, &w1.run);
    let cold_decoder = restore_run(&decoder_context, &decoder_run);
    let (retained, retained_class, retained_holds) = encode_cells(&w1.context, &mut w1.run, &w2_ordinals);
    let (w2_indices, _) = tone_indices(&w2_opening, next, length);
    let mut retained_stream = retained.clone();
    retained_stream.extend(&w2_indices);
    let mut bits = retained_stream.iter().copied();
    let (samples, warm_end, _) = decode_cells(&decoder_context, &mut decoder_run, &mut bits, &[], length, &decoder_state, next, length);
    assert!(bits.next().is_none(), "the retained stream ends with the window");
    assert_eq!(samples, tone[next..next + length].to_vec(), "K1: W2 exactly from the retained field");
    match (cold_encoder, cold_decoder) {
        (Ok(mut encoder), Ok(mut decoder)) => {
            let (cold_stream, _, _) = encode_cells(&w1.context, &mut encoder, &w2_ordinals);
            assert_eq!(cold_stream, retained, "K4: the cold encoder's class code equals the warm one's");
            let mut bits = retained_stream.iter().copied();
            let (cold_samples, cold_end, _) = decode_cells(&decoder_context, &mut decoder, &mut bits, &[], length, &decoder_state, next, length);
            assert!(bits.next().is_none(), "K4: the cold decoder ends with the window");
            assert_eq!(cold_samples, samples, "K4: the cold decoder's samples equal the warm decoder's");
            assert_eq!(cold_end, warm_end, "K4: the cold decoder's end state equals the warm decoder's");
            println!("K4: the encoder and the decoder, each saved and restored cold, encode and decode W2 exactly as the warm ones ({} class bits framed; every sample and the end state equal)", cold_stream.len());
        }
        (encoder, decoder) => println!(
            "K4: warm only; the restore refused, typed: encoder {:?}, decoder {:?}",
            encoder.err(),
            decoder.err()
        ),
    }

    // W2 fresh: the control mounted at rest with W2's own prefix and frame charged.
    let w2_fresh = encode_fresh(next, length, prefix);
    let (samples, _, _, _) = decode_fresh(&w2_fresh.stream, w2_opening.clone(), next, length, prefix);
    assert_eq!(samples, tone[next..next + length].to_vec(), "K1: W2 exactly from its fresh stream");
    assert_eq!(w2_fresh.index_bits, w2_indices.len(), "the same fibre in both arms");
    println!(
        "K3 W2 (ticks {next}..{}): retained D(W2 | Theta_W1) {} = framing {} + class {} ({} cells) + indices {}, holds {retained_holds}; fresh D(W2 | rest) {} = prefix L_tau {} + frame {} + framing {} + class {} + indices {}, holds {}",
        next + length,
        retained_stream.len(),
        retained.len() - retained_class,
        retained_class,
        length,
        w2_indices.len(),
        w2_fresh.stream.len(),
        w2_fresh.prefix_bits,
        w2_fresh.frame_bits,
        w2_fresh.framing_bits,
        w2_fresh.class_bits,
        w2_fresh.index_bits,
        w2_fresh.holds,
    );
}

/// **The retained field over consecutive windows against the per-window block code** (the tone record
/// §8, `n = 6` fixed before the run). On the clean F1 tone, section ring 1, with the tone record's common
/// ladder: `W1` is coded fresh (`D(W1)`, its prefix and frame charged), then each `W_k`, `k = 2 … 6`, is
/// coded by the encoder's and decoded by the decoder's retained runs (`D(W_k | Θ_(k−1))`), the decoder
/// opening each window on its own end state. Every sample of every window is asserted exact and every
/// stream exhausted. Reported per window and cumulatively, as exact series: `D`, the per-window block code
/// `S(W_k) = 1 + L_τ(W_k) + indices` (each `L_τ` computed from its own window), raw, and the whole-stream
/// near-return `1 + L_τ(W1 … W6) + indices`. The inequalities are reported, not asserted.
#[test]
fn the_retained_field_over_consecutive_windows_against_the_per_window_block_code() {
    use num_bigint::BigInt;
    let (settle, length, prefix, windows) = (120usize, 120usize, 28usize, 6usize);
    let end = settle + windows * length;
    let tone: Vec<BigInt> = clean_tone(end, 0).into_iter().map(BigInt::from).collect();
    let block = |start: usize, indices: usize| -> (usize, Option<(u64, u64)>) {
        let (_, near) = tone_window(start, length);
        match &near {
            Some(near) => (1 + near.bits().0 as usize + indices, Some(near.bits())),
            None => (1 + 3 * length + indices, None),
        }
    };
    // W1, fresh.
    let mut w1 = encode_fresh(settle, length, prefix);
    let (samples, mut decoder_run, decoder_context, mut decoder_state) =
        decode_fresh(&w1.stream, tone_state(settle), settle, length, prefix);
    assert_eq!(samples, tone[settle..settle + length].to_vec(), "W1 exactly");
    let (s1, near1) = block(settle, w1.index_bits);
    let (mut total_d, mut total_s, mut total_indices) = (w1.stream.len(), s1, w1.index_bits);
    println!(
        "§8 W1 (ticks {settle}..{}): D {} = prefix L_tau {} + frame {} + framing {} + class {} + indices {}, holds {}; S {s1} (L_tau {:?}); R {}; cumulative D {total_d}, S {total_s}",
        settle + length,
        w1.stream.len(),
        w1.prefix_bits,
        w1.frame_bits,
        w1.framing_bits,
        w1.class_bits,
        w1.index_bits,
        w1.holds,
        near1,
        6 * length,
    );
    // W2 … W6 from the retained runs.
    let (word, _) = tone_window(settle, windows * length);
    for k in 1..windows {
        let start = settle + k * length;
        let ordinals: Vec<usize> = word.symbols()[k * length..(k + 1) * length]
            .iter()
            .map(|s| w1.context.dictionary.iter().position(|&a| a == s.advance).expect("the window's advances are W1's dictionary's"))
            .collect();
        let opening = tone_state(start);
        assert_eq!(decoder_state, opening, "the decoder holds W{}'s opening", k + 1);
        let (framed, class_bits, holds) = encode_cells(&w1.context, &mut w1.run, &ordinals);
        let (indices, _) = tone_indices(&opening, start, length);
        let mut stream = framed.clone();
        stream.extend(&indices);
        let mut bits = stream.iter().copied();
        let (samples, state, _) = decode_cells(&decoder_context, &mut decoder_run, &mut bits, &[], length, &decoder_state, start, length);
        assert!(bits.next().is_none(), "W{}'s stream ends with the window", k + 1);
        assert_eq!(samples, tone[start..start + length].to_vec(), "W{} exactly from the retained field", k + 1);
        decoder_state = state;
        let (s_k, near_k) = block(start, indices.len());
        total_d += stream.len();
        total_s += s_k;
        total_indices += indices.len();
        println!(
            "§8 W{} (ticks {start}..{}): D {} = framing {} + class {} + indices {}, holds {holds}; S {s_k} (L_tau {:?}); R {}; cumulative D {total_d}, S {total_s}",
            k + 1,
            start + length,
            stream.len(),
            framed.len() - class_bits,
            class_bits,
            indices.len(),
            near_k,
            6 * length,
        );
    }
    let (_, whole) = tone_window(settle, windows * length);
    let whole_bits = whole.as_ref().map(|near| 1 + near.bits().0 as usize + total_indices);
    println!(
        "§8 over {windows} windows ({} ticks): cumulative D {total_d}; per-window S {total_s}; whole-stream near-return {:?} (L_tau {:?}); R {}",
        windows * length,
        whole_bits,
        whole.as_ref().map(|near| near.bits()),
        6 * windows * length,
    );
}

/// **A run on a retained constitution alone** (the tone record §10, arm B): the constitution-only
/// continuing state, written as text, read back and mounted at rest (the declared narrower remount), its
/// moment opened by ingesting `prefix` through the held chart. Every save or mount refusal is returned
/// typed.
fn mount_constitution_only(
    context: &ToneContext,
    theta: &holonics::hnn::Constitution,
    prefix: &[usize],
) -> Result<ToneRun, holonics::hnn::HnnError> {
    use holonics::hnn::constitution::{Constitution, ContinuingState};
    use holonics::hnn::{Current, Reference};
    let source = context.field.sources()[0];
    let state = ContinuingState::from_text(&theta.continuing_state(source)?.to_text())?;
    let reference = Reference::new(64, u64::MAX);
    let mut resident = reference.mount_continued(
        &context.field,
        &Current::at_rest(&context.field),
        Constitution::initial(&context.field, u64::MAX)?,
        &state,
    )?;
    let passage = Encoded::through(&context.encoding, &context.located, &context.field, &[prefix.to_vec()]).unwrap().remove(0);
    let (moment, _) = ingest_whole(&reference, &mut resident, None, &passage);
    let phases = resident.admitted()[0].clone();
    Ok(ToneRun { reference, resident, moment, phases })
}

/// **What the retained constitution alone enables** (the tone record §10). After `W1` is coded fresh and
/// decoded, three arms code and decode `W2` (ticks 240–360), each exactly from its stream, the common
/// ladder and what that arm's decoder holds:
/// - A, the whole retained field: the encoder's and decoder's runs continue, no prefix or frame sent;
/// - B, the retained constitution only: each side mounts `W1`'s constitution alone at rest, its moment
///   opened by `W2`'s prefix (sent by its near-return code), then the class code of the 92 continuation
///   cells; the chart is held, so no frame is sent;
/// - C, fresh: `W2`'s own prefix and frame charged, from rest.
/// Each arm's series and its elapsed nanoseconds since the test's start are printed as it ends; the
/// inequalities are reported, not asserted.
#[test]
fn the_retained_constitution_alone_against_the_whole_retained_field() {
    use holonics::hnn::dynamic_section::quadrant;
    use holonics::hnn::section_lock::NearReturn;
    use num_bigint::BigInt;
    let clock = std::time::Instant::now();
    let (settle, length, prefix) = (120usize, 120usize, 28usize);
    let next = settle + length;
    let tone: Vec<BigInt> = clean_tone(next, length).into_iter().map(BigInt::from).collect();
    let mut w1 = encode_fresh(settle, length, prefix);
    let (samples, mut decoder_run, decoder_context, decoder_state) = decode_fresh(&w1.stream, tone_state(settle), settle, length, prefix);
    assert_eq!(samples, tone[settle..next].to_vec(), "W1 exactly");
    let encoder_theta = w1.run.resident.constitution().clone();
    let decoder_theta = decoder_run.resident.constitution().clone();
    assert_eq!(encoder_theta, decoder_theta, "the decoder's constitution is the encoder's");
    println!("§10 W1 coded and decoded: D {} bits; elapsed {} ns", w1.stream.len(), clock.elapsed().as_nanos());
    let (word, _) = tone_window(settle, 2 * length);
    let ordinals: Vec<usize> = word.symbols()[length..]
        .iter()
        .map(|s| w1.context.dictionary.iter().position(|&a| a == s.advance).expect("W2's advances are W1's dictionary's"))
        .collect();
    let opening = tone_state(next);
    assert_eq!(decoder_state, opening);
    let (indices, _) = tone_indices(&opening, next, length);
    let expected = tone[next..next + length].to_vec();

    // B first, from the constitutions as W1 left them.
    let (_, prefix_near) = tone_window(next, prefix);
    let prefix_near = prefix_near.expect("W2's prefix near-return is admitted");
    match mount_constitution_only(&w1.context, &encoder_theta, &ordinals[..prefix]) {
        Ok(mut encoder) => {
            let (framed, class_bits, holds) = encode_cells(&w1.context, &mut encoder, &ordinals[prefix..]);
            let mut stream = prefix_near.code();
            let prefix_bits = stream.len();
            stream.extend(&framed);
            stream.extend(&indices);
            let mut bits = stream.iter().copied();
            let start_class = quadrant(&[decoder_state[1][0].clone(), decoder_state[0][0].clone()]).unwrap();
            let prefix_word = NearReturn::read(&mut bits, start_class, prefix).unwrap();
            let held: Vec<usize> = prefix_word
                .symbols()
                .iter()
                .map(|s| decoder_context.dictionary.iter().position(|&a| a == s.advance).expect("the prefix's advances are the held dictionary's"))
                .collect();
            let mut decoder = mount_constitution_only(&decoder_context, &decoder_theta, &held).expect("the decoder's remount is the encoder's");
            let before: Vec<usize> = held.iter().map(|&o| class_of_ordinal(&decoder_context, o)).collect();
            let (samples, _, _) = decode_cells(&decoder_context, &mut decoder, &mut bits, &before, length - prefix, &decoder_state, next, length);
            assert!(bits.next().is_none(), "B's stream ends with the window");
            assert_eq!(samples, expected, "E1: B decodes W2 exactly");
            println!(
                "§10 B, the retained constitution only: {} = prefix L_tau {prefix_bits} + framing {} + class {class_bits} (92 cells) + indices {}, holds {holds}; elapsed {} ns",
                stream.len(),
                framed.len() - class_bits,
                indices.len(),
                clock.elapsed().as_nanos()
            );
        }
        Err(refusal) => println!("§10 B not read: the constitution-only remount refused, typed: {refusal:?}"),
    }

    // A, the whole retained field.
    let (framed, class_bits, holds) = encode_cells(&w1.context, &mut w1.run, &ordinals);
    let mut stream = framed.clone();
    stream.extend(&indices);
    let mut bits = stream.iter().copied();
    let (samples, _, _) = decode_cells(&decoder_context, &mut decoder_run, &mut bits, &[], length, &decoder_state, next, length);
    assert!(bits.next().is_none(), "A's stream ends with the window");
    assert_eq!(samples, expected, "E1: A decodes W2 exactly");
    println!(
        "§10 A, the whole retained field: {} = framing {} + class {class_bits} (120 cells) + indices {}, holds {holds}; elapsed {} ns",
        stream.len(),
        framed.len() - class_bits,
        indices.len(),
        clock.elapsed().as_nanos()
    );

    // C, fresh.
    let fresh = encode_fresh(next, length, prefix);
    let (samples, _, _, _) = decode_fresh(&fresh.stream, opening.clone(), next, length, prefix);
    assert_eq!(samples, expected, "E1: C decodes W2 exactly");
    println!(
        "§10 C, fresh: {} = prefix L_tau {} + frame {} + framing {} + class {} (92 cells) + indices {}, holds {}; elapsed {} ns",
        fresh.stream.len(),
        fresh.prefix_bits,
        fresh.frame_bits,
        fresh.framing_bits,
        fresh.class_bits,
        fresh.index_bits,
        fresh.holds,
        clock.elapsed().as_nanos()
    );
}

/// The clean F1 tone through tick `shift`, then shifted by `by` samples: sample `n ≥ shift` is
/// `f1[(n + by) mod 7]`.
fn shifted_tone(total: usize, shift: usize, by: usize) -> Vec<i64> {
    let f1 = [-9i64, -9, -2, -2, 5, 5, 12];
    (0..total).map(|n| if n < shift { f1[n % 7] } else { f1[(n + by) % 7] }).collect()
}

/// **The retained field meets a shift in its source** (the dated record of October 10, §2–§3). The clean
/// tone shifts phase by 3 samples at tick 360. `W1` (fresh) and `W2` (retained) precede the shift;
/// `W3 … W6` follow it. The retained arm continues the encoder's and decoder's runs, coding each window
/// under `W1`'s chart and dictionary, and stops typed at the first window carrying an advance outside the
/// dictionary (H3). A fresh field codes each `W3 … W6` alone with its prefix and frame charged; the block
/// code `S` is read per window. Every coded window decodes exactly (H1); the series are printed with
/// elapsed nanoseconds per arm and window (H2); the claims are read from them, not asserted.
#[test]
fn the_retained_field_meets_a_shift_in_its_source() {
    use num_bigint::BigInt;
    let clock = std::time::Instant::now();
    let (settle, length, prefix, windows, shift, by) = (120usize, 120usize, 28usize, 6usize, 360usize, 3usize);
    let end = settle + windows * length;
    let tone = shifted_tone(end, shift, by);
    let samples_of = |a: usize, b: usize| -> Vec<BigInt> { tone[a..b].iter().map(|&x| BigInt::from(x)).collect() };
    let block = |start: usize, indices: usize| -> usize {
        match tone_window_of(&tone, start, length).1 {
            Some(near) => 1 + near.bits().0 as usize + indices,
            None => 1 + 3 * length + indices,
        }
    };
    let mut w1 = encode_fresh_of(&tone, settle, length, prefix);
    let (samples, mut decoder_run, decoder_context, mut decoder_state) = decode_fresh(&w1.stream, tone_state_of(&tone, settle), settle, length, prefix);
    assert_eq!(samples, samples_of(settle, settle + length), "H1: W1 exactly");
    println!("§shift W1 fresh: D {}; S {}; elapsed {} ns", w1.stream.len(), block(settle, w1.index_bits), clock.elapsed().as_nanos());
    let (word, _) = tone_window_of(&tone, settle, windows * length);
    let mut retained_alive = true;
    for k in 1..windows {
        let start = settle + k * length;
        let opening = tone_state_of(&tone, start);
        let (indices, _) = tone_indices_of(&tone, &opening, start, length);
        let s_k = block(start, indices.len());
        if retained_alive {
            let advances: Vec<i8> = word.symbols()[k * length..(k + 1) * length].iter().map(|s| s.advance).collect();
            let outside: Vec<(usize, i8)> = advances
                .iter()
                .enumerate()
                .filter(|(_, a)| !w1.context.dictionary.contains(a))
                .map(|(i, a)| (start + i, *a))
                .collect();
            if outside.is_empty() {
                let ordinals: Vec<usize> = advances.iter().map(|a| w1.context.dictionary.iter().position(|d| d == a).unwrap()).collect();
                assert_eq!(decoder_state, opening, "the decoder holds W{}'s opening", k + 1);
                let (framed, class_bits, holds) = encode_cells(&w1.context, &mut w1.run, &ordinals);
                let mut stream = framed.clone();
                stream.extend(&indices);
                let mut bits = stream.iter().copied();
                let (samples, state, _) = decode_cells(&decoder_context, &mut decoder_run, &mut bits, &[], length, &decoder_state, start, length);
                assert!(bits.next().is_none(), "W{}'s retained stream ends with the window", k + 1);
                assert_eq!(samples, samples_of(start, start + length), "H1: W{} exactly from the retained field", k + 1);
                decoder_state = state;
                println!(
                    "§shift W{} (ticks {start}..{}{}) retained: D {} = framing {} + class {class_bits} + indices {}, holds {holds}; S {s_k}; elapsed {} ns",
                    k + 1,
                    start + length,
                    if start >= shift { ", after the shift" } else { "" },
                    stream.len(),
                    framed.len() - class_bits,
                    indices.len(),
                    clock.elapsed().as_nanos()
                );
            } else {
                retained_alive = false;
                println!(
                    "§shift W{} (ticks {start}..{}) retained: REFUSED, typed: {} advance(s) outside W1's dictionary {:?}, first {:?}; the retained arm stops (H3)",
                    k + 1,
                    start + length,
                    outside.len(),
                    w1.context.dictionary,
                    &outside[..outside.len().min(4)]
                );
            }
        }
        if start >= shift {
            // The window's departures from W1's dictionary, read whatever the retained arm did.
            let window_word = tone_window_of(&tone, start, length).0;
            let outside = window_word.symbols().iter().filter(|s| !w1.context.dictionary.contains(&s.advance)).count();
            // The fresh control can found its chart only where the frame family carries its prefix's cycle (H3,
            // typed for the fresh arm as for the retained one).
            let (prefix_word, prefix_near) = tone_window_of(&tone, start, prefix);
            let mut dictionary: Vec<i8> = Vec::new();
            for symbol in prefix_word.symbols() {
                if !dictionary.contains(&symbol.advance) {
                    dictionary.push(symbol.advance);
                }
            }
            let carried = prefix_near.as_ref().is_some_and(|near| {
                let ordinals: Vec<usize> = prefix_word.symbols().iter().map(|s| dictionary.iter().position(|&a| a == s.advance).unwrap()).collect();
                let periodic: Vec<usize> = (0..prefix).map(|j| ordinals[j % near.period()]).collect();
                FrameFamily::pairs(9).unwrap().locate(dictionary.len(), &[periodic]).is_ok_and(|location| location.carrying().any(|(helix, _)| helix.periods() == [7, 2]))
            });
            println!(
                "§shift W{} (ticks {start}..{}) departures from W1's dictionary: {outside}; prefix dictionary {:?}; prefix near-return admitted: {}; frame [7, 2] carries its prefix: {carried}",
                k + 1,
                start + length,
                dictionary,
                prefix_near.is_some()
            );
            if !carried {
                println!("§shift W{} fresh: REFUSED, typed: no frame [7, 2] carries the prefix's cycle; S {s_k}", k + 1);
                continue;
            }
            let fresh = encode_fresh_of(&tone, start, length, prefix);
            let (samples, _, _, _) = decode_fresh(&fresh.stream, opening.clone(), start, length, prefix);
            assert_eq!(samples, samples_of(start, start + length), "H1: W{} exactly from its fresh stream", k + 1);
            println!(
                "§shift W{} fresh: D {} = prefix L_tau {} + frame {} + framing {} + class {} + indices {}, holds {}; S {s_k}; elapsed {} ns",
                k + 1,
                fresh.stream.len(),
                fresh.prefix_bits,
                fresh.frame_bits,
                fresh.framing_bits,
                fresh.class_bits,
                fresh.index_bits,
                fresh.holds,
                clock.elapsed().as_nanos()
            );
        }
    }
}

/// The departures of a window, `(position, advance)`, written as the near-return's defect code
/// (`section_lock::NearReturn::code`): `γ(|D| + 1)`, then each one's `γ(gap)` (from the previous one, the
/// first from `−1`) and its advance in 3 bits (`Δℓ + 2`).
fn write_departures(bits: &mut Vec<bool>, departures: &[(usize, i8)]) {
    gamma_push(bits, departures.len() + 1);
    let mut last: Option<usize> = None;
    for &(k, advance) in departures {
        gamma_push(bits, last.map_or(k + 1, |previous| k - previous));
        let value = (advance + 2) as u8;
        bits.extend((0..3).rev().map(|b| (value >> b) & 1 == 1));
        last = Some(k);
    }
}

/// The reader of [`write_departures`].
fn read_departures(bits: &mut impl Iterator<Item = bool>) -> Vec<(usize, i8)> {
    let count = gamma_pull(bits) - 1;
    let mut last: Option<usize> = None;
    (0..count)
        .map(|_| {
            let gap = gamma_pull(bits);
            let k = last.map_or(gap - 1, |previous| previous + gap);
            let value = (0..3).fold(0u8, |v, _| (v << 1) | u8::from(bits.next().unwrap()));
            last = Some(k);
            (k, value as i8 - 2)
        })
        .collect()
}

/// **Decode a window whose cokernel cells travel as a residual** (the shift record §8): the departures,
/// then the framed class code of the window's in-support cells replayed through the field, the section
/// symbols interleaved by position from the opening's class, then each tick's index and sample.
fn decode_with_residual(
    context: &ToneContext,
    run: &mut ToneRun,
    bits: &mut impl Iterator<Item = bool>,
    opening: &[Vec<holonics::ratio::Rat>; 2],
    start: usize,
    length: usize,
) -> (Vec<num_bigint::BigInt>, [Vec<holonics::ratio::Rat>; 2]) {
    use holonics::hnn::dynamic_section::{land, quadrant};
    use holonics::hnn::ring::ResonatorRemainders;
    use num_bigint::BigInt;
    let departures = read_departures(bits);
    let code_length = gamma_pull(bits) - 1;
    let class_bits: Vec<bool> = (0..code_length).map(|_| bits.next().unwrap()).collect();
    let point = class_bits.iter().fold((rat(0, 1), rat(1, 2)), |(value, unit), &bit| {
        (if bit { value + &unit } else { value }, unit / integer(2))
    }).0;
    let mut decoding = IntervalCode::new();
    let (decoded, _) = context.pass_on(run, length - departures.len(), &mut |_, masses| decoding.decode(masses, &point));
    let ordinal_of = context.classes();
    let mut cells = decoded.into_iter();
    let advances: Vec<i8> = (0..length)
        .map(|k| match departures.iter().find(|(d, _)| *d == k) {
            Some((_, advance)) => *advance,
            None => context.dictionary[ordinal_of[cells.next().unwrap()].unwrap()],
        })
        .collect();
    let mut class = quadrant(&[opening[1][0].clone(), opening[0][0].clone()]).unwrap();
    let mut landings = Vec::with_capacity(length);
    for advance in advances {
        let (_, landed) = land(class, advance).unwrap();
        landings.push(landed);
        class = landed;
    }
    let zero = ResonatorRemainders::default();
    let mut state = opening.clone();
    let mut samples = Vec::with_capacity(length);
    for k in 0..length {
        let n = start + k;
        let (lo, hi) = context
            .operands
            .drive_interval(n, 0, [&state[0], &state[1]], Some(landings[k]), None, &context.grain, context.range.clone())
            .unwrap();
        let width = (&hi - &lo).bits() as usize;
        let index = (0..width).fold(BigInt::from(0), |value, _| (value << 1) + BigInt::from(u8::from(bits.next().unwrap())));
        let sample = &lo + index;
        let step = context
            .operands
            .step(n, &[holonics::ratio::Rat::from_integer(sample.clone()), rat(0, 1)], [&state[0], &state[1]], &zero, None)
            .unwrap();
        assert_eq!(quadrant(&[step.state[1][0].clone(), step.state[0][0].clone()]), Some(landings[k]), "the landing at tick {n}");
        samples.push(sample);
        state = [step.state[0].clone(), step.state[1].clone()];
    }
    (samples, state)
}

/// **The frozen key carried through its cokernel** (the shift record §8). The clean tone shifts phase by 3
/// samples at tick 360. The retained arm (W1 fresh, then the encoder's and decoder's continuing runs) codes
/// every window `W2 … W6` under `W1`'s chart and key: cells inside the support pass through the field;
/// cokernel cells travel as a residual (the near-return's defect code) and do not enter the field. Every
/// sample decodes exactly (F1); each window prints its series, its departures and its class bits with the
/// elapsed nanoseconds since the test's start (F2 is read from them, not asserted).
#[test]
fn the_frozen_key_carried_through_its_cokernel() {
    use num_bigint::BigInt;
    let clock = std::time::Instant::now();
    let (settle, length, prefix, windows, shift, by) = (120usize, 120usize, 28usize, 6usize, 360usize, 3usize);
    let end = settle + windows * length;
    let tone = shifted_tone(end, shift, by);
    let samples_of = |a: usize, b: usize| -> Vec<BigInt> { tone[a..b].iter().map(|&x| BigInt::from(x)).collect() };
    let mut w1 = encode_fresh_of(&tone, settle, length, prefix);
    let (samples, mut decoder_run, decoder_context, mut decoder_state) = decode_fresh(&w1.stream, tone_state_of(&tone, settle), settle, length, prefix);
    assert_eq!(samples, samples_of(settle, settle + length), "F1: W1 exactly");
    println!("§frozen W1 fresh: D {}; elapsed {} ns", w1.stream.len(), clock.elapsed().as_nanos());
    let (word, _) = tone_window_of(&tone, settle, windows * length);
    for k in 1..windows {
        let start = settle + k * length;
        let opening = tone_state_of(&tone, start);
        assert_eq!(decoder_state, opening, "the decoder holds W{}'s opening", k + 1);
        let advances: Vec<i8> = word.symbols()[k * length..(k + 1) * length].iter().map(|s| s.advance).collect();
        let departures: Vec<(usize, i8)> = advances.iter().enumerate().filter(|(_, a)| !w1.context.dictionary.contains(a)).map(|(i, a)| (i, *a)).collect();
        let ordinals: Vec<usize> = advances
            .iter()
            .filter(|a| w1.context.dictionary.contains(a))
            .map(|a| w1.context.dictionary.iter().position(|d| d == a).unwrap())
            .collect();
        let mut stream = Vec::new();
        write_departures(&mut stream, &departures);
        let residual_bits = stream.len();
        let (framed, class_bits, holds) = encode_cells(&w1.context, &mut w1.run, &ordinals);
        stream.extend(&framed);
        let (indices, _) = tone_indices_of(&tone, &opening, start, length);
        stream.extend(&indices);
        let mut bits = stream.iter().copied();
        let (samples, state) = decode_with_residual(&decoder_context, &mut decoder_run, &mut bits, &decoder_state, start, length);
        assert!(bits.next().is_none(), "W{}'s stream ends with the window", k + 1);
        assert_eq!(samples, samples_of(start, start + length), "F1: W{} exactly", k + 1);
        decoder_state = state;
        println!(
            "§frozen W{} (ticks {start}..{}{}): D {} = residual {residual_bits} ({} departures) + framing {} + class {class_bits} ({} cells) + indices {}, holds {holds}; elapsed {} ns",
            k + 1,
            start + length,
            if start >= shift { ", after the shift" } else { "" },
            stream.len(),
            departures.len(),
            framed.len() - class_bits,
            ordinals.len(),
            indices.len(),
            clock.elapsed().as_nanos()
        );
    }
}

/// An exact rational as text: the value itself when it is short, otherwise the exact enclosure
/// `[⌊r⌋, ⌊r⌋ + 1)` with the size of the remainder's denominator.
fn exact_reading(r: &holonics::ratio::Rat) -> String {
    let text = r.to_string();
    if text.len() <= 64 {
        return text;
    }
    let floor = r.floor().to_integer();
    format!("[{}, {}) (denominator {} bits)", floor, &floor + 1, r.denom().bits())
}

/// **C1a: the port's booked power through the shift** (the departure record §5a, A1 and A6; developer
/// evidence). The shifted tone (3 samples at tick 360) is received whole by one continuing `WavePort`.
/// Every tick closes (A1 at the port), and the port's own `SectionReader` reproduces the lock reader's
/// advances. Each tick is read as attached (its advance in `W1`'s dictionary) or a departure. The booked
/// boundary work is printed exactly: per window over attached and departure ticks, the stored energy at
/// each window's end, and per tick at each departure and its two neighbours. Nothing about work is
/// asserted: A6 is a reading of the foil hypothesis, not its premise.
#[test]
fn the_port_books_its_power_through_the_shift() {
    use holonics::hnn::dynamic_section::SectionReader;
    use holonics::hnn::wave::{MatchedWave, WavePort};
    let clock = std::time::Instant::now();
    let (settle, length, prefix, windows, shift, by) = (120usize, 120usize, 28usize, 6usize, 360usize, 3usize);
    let end = settle + windows * length;
    let tone = shifted_tone(end, shift, by);
    let operands = section_ring(1);
    let wave = MatchedWave::new(operands.admittance().clone(), operands.hop().clone(), tone.iter().map(|&x| integer(x)).collect()).unwrap();
    let mut port = WavePort::at_rest(operands, 0).unwrap();
    let mut points = vec![port.phase_point()];
    let mut ticks = Vec::with_capacity(end);
    for received in port.receive(&wave).unwrap() {
        let tick = received.unwrap();
        assert!(tick.closes(), "A1: the port's tick {} closes", tick.tick);
        points.push([tick.step.state[1][0].clone(), tick.step.state[0][0].clone()]);
        ticks.push(tick);
    }
    let (word, _) = tone_window_of(&tone, settle, windows * length);
    let advances: Vec<i8> = word.symbols().iter().map(|s| s.advance).collect();
    let mut reader = SectionReader::at(points[settle].clone()).unwrap();
    for (k, advance) in advances.iter().enumerate() {
        let symbol = reader.advance(points[settle + k + 1].clone()).unwrap();
        assert_eq!(symbol.advance, *advance, "the port's own section reads tick {}", settle + k);
    }
    let mut dictionary: Vec<i8> = Vec::new();
    for advance in &advances[..prefix] {
        if !dictionary.contains(advance) {
            dictionary.push(*advance);
        }
    }
    println!("§port W1 dictionary {dictionary:?}; {} ticks, each closes; elapsed {} ns", ticks.len(), clock.elapsed().as_nanos());
    let zero = holonics::ratio::Rat::from_integer(0.into());
    for w in 0..windows {
        let (mut attached, mut departed) = (zero.clone(), zero.clone());
        let mut departures = Vec::new();
        for k in w * length..(w + 1) * length {
            let work = &ticks[settle + k].boundary_work;
            if dictionary.contains(&advances[k]) {
                attached += work;
            } else {
                departed += work;
                departures.push(settle + k);
            }
        }
        println!(
            "§port W{} (ticks {}..{}): attached {} ticks, work {}; departures {} at {:?}, work {}; stored energy at the end {}; elapsed {} ns",
            w + 1,
            settle + w * length,
            settle + (w + 1) * length,
            length - departures.len(),
            exact_reading(&attached),
            departures.len(),
            departures,
            exact_reading(&departed),
            exact_reading(&ticks[settle + (w + 1) * length - 1].step.after),
            clock.elapsed().as_nanos()
        );
        for &t in &departures {
            for n in [t - 1, t, t + 1] {
                let tick = &ticks[n];
                println!(
                    "§port   tick {n} advance {}{}: incident {} reflected {} work {}",
                    advances[n - settle],
                    if n == t { " (departure)" } else { "" },
                    exact_reading(&tick.incident_energy),
                    exact_reading(&tick.reflected_energy),
                    exact_reading(&tick.boundary_work)
                );
            }
        }
    }
}

/// **C1b: the location continued over the departures** (the departure record §5a; navigation's existing
/// owner, `TransportLocation`). The shifted passage from the settle over `C1B_WINDOWS` windows (default 6),
/// its advances read as classes in first-occurrence order (each departure's advance its own class), is
/// located on every two-ring frame of the declared bound with enough receiving cells. Per frame: its
/// fibre, the survivor counts at the end of `W1`'s prefix, just before the shift, after each class's first
/// occurrence and at the end, and, where one gauge class survives, each class's located advance in `ℤ/D`.
/// Elapsed nanoseconds per frame. Nothing is asserted.
#[test]
fn the_location_continued_over_the_departures() {
    use holonics::compression::keys::transport::{TransportFibre, TransportLocation};
    let clock = std::time::Instant::now();
    let windows: usize = std::env::var("C1B_WINDOWS").ok().and_then(|v| v.parse().ok()).unwrap_or(6);
    let (settle, length, prefix, shift, by) = (120usize, 120usize, 28usize, 360usize, 3usize);
    let tone = shifted_tone(settle + 6 * length, shift, by);
    let (word, _) = tone_window_of(&tone, settle, windows * length);
    let mut alphabet: Vec<i8> = Vec::new();
    let passage: Vec<usize> = word
        .symbols()
        .iter()
        .map(|s| match alphabet.iter().position(|a| *a == s.advance) {
            Some(ordinal) => ordinal,
            None => {
                alphabet.push(s.advance);
                alphabet.len() - 1
            }
        })
        .collect();
    let firsts: Vec<usize> = (0..alphabet.len()).map(|c| passage.iter().position(|&o| o == c).unwrap()).collect();
    println!(
        "§c1b passage {} emissions from tick {settle}; classes (advances) {alphabet:?} first at ticks {:?}; elapsed {} ns",
        passage.len(),
        firsts.iter().map(|f| settle + f).collect::<Vec<_>>(),
        clock.elapsed().as_nanos()
    );
    let mut marks: Vec<(String, usize)> = vec![("prefix end".into(), prefix)];
    if shift - settle <= passage.len() && shift > settle {
        marks.push(("before the shift".into(), shift - settle));
    }
    for (c, &f) in firsts.iter().enumerate().skip(1) {
        marks.push((format!("after class {c}'s first"), f + 1));
    }
    marks.push(("end".into(), passage.len()));
    let family = FrameFamily::pairs(9).unwrap();
    for helix in family.frames() {
        if alphabet.len() as u64 > helix.cells() {
            continue;
        }
        let started = clock.elapsed().as_nanos();
        let location = TransportLocation::locate(helix.clone(), alphabet.len(), &[passage.clone()]).unwrap();
        let curve = location.curve();
        let read: Vec<String> = marks
            .iter()
            .map(|(name, k)| {
                // A mark is a count of completed emissions; `curve[k - 1]` is the count after `k`.
                let count = &curve[k - 1];
                format!("{name} {}/{}", count.survivors, count.lifts)
            })
            .collect();
        let fibre = match location.fibre() {
            TransportFibre::Empty => "empty".to_string(),
            TransportFibre::Plural { classes } => format!("plural ({classes} gauge classes)"),
            TransportFibre::One(transport) => format!("one: advances {:?}", transport.advances()),
        };
        println!(
            "§c1b frame {:?} (D = {}, cells {}): {fibre}; survivors/lifts: {}; curve {} points; {} ns",
            helix.periods(),
            helix.period(),
            helix.cells(),
            read.join(", "),
            curve.len(),
            clock.elapsed().as_nanos() - started
        );
    }
}

/// **C1b′: the endpoints' key relation across the shift** (it relates the endpoints and does not locate the change time) (the departure record §9a; the existing owners
/// `TransportLocation` and `LocatedTransport::{keys, lifts, regenerate}`). On every frame that carries the
/// clean passage `W1`–`W2` with one gauge class, its located transport is kept fixed:
/// - the pre-shift key fibre is the keys regenerating the clean passage from the settle;
/// - the post-transient key fibre is the keys regenerating the passage from the first tick after the last
///   departure to the end, under the same transport (the passage's own loop closures locate it);
/// - the carried lift is the pre-shift key stepped, unshifted, to that tick.
/// The key change is `δ = key_post − carried (mod D)` for each pair, printed with the fibres' sizes, whether
/// the post key lies on the carried key's closed cycle, and how many cycle steps separate them. The transient
/// is read as patches: the ticks between the shift and the post key where the regenerated class differs
/// from the arrived advance (or the advance is no class). Nothing is asserted.
#[test]
fn the_key_change_located_at_the_shift() {
    use holonics::compression::keys::transport::{TransportFibre, TransportLocation};
    let clock = std::time::Instant::now();
    let (settle, length, windows, shift, by) = (120usize, 120usize, 6usize, 360usize, 3usize);
    let tone = shifted_tone(settle + windows * length, shift, by);
    let (word, _) = tone_window_of(&tone, settle, windows * length);
    let advances: Vec<i8> = word.symbols().iter().map(|s| s.advance).collect();
    let clean_end = shift - settle;
    let mut dictionary: Vec<i8> = Vec::new();
    for advance in &advances[..clean_end] {
        if !dictionary.contains(advance) {
            dictionary.push(*advance);
        }
    }
    let class_of = |a: &i8| dictionary.iter().position(|d| d == a);
    let clean: Vec<usize> = advances[..clean_end].iter().map(|a| class_of(a).unwrap()).collect();
    let last_departure = advances.iter().rposition(|a| class_of(a).is_none()).expect("the shift departs");
    let post_start = last_departure + 1;
    let post: Vec<usize> = advances[post_start..].iter().map(|a| class_of(a).expect("the post-transient passage is in the dictionary")).collect();
    println!(
        "§key dictionary {dictionary:?}; clean passage ticks {settle}..{shift}; post-transient passage ticks {}..{}; elapsed {} ns",
        settle + post_start,
        settle + advances.len(),
        clock.elapsed().as_nanos()
    );
    let family = FrameFamily::pairs(9).unwrap();
    for helix in family.frames() {
        if dictionary.len() as u64 > helix.cells() {
            continue;
        }
        let started = clock.elapsed().as_nanos();
        let location = TransportLocation::locate(helix.clone(), dictionary.len(), &[clean.clone()]).unwrap();
        let TransportFibre::One(transport) = location.fibre() else { continue };
        let period = helix.period();
        let pre = transport.keys(&clean);
        let post_keys = transport.keys(&post);
        let mut readings = Vec::new();
        for &key in &pre {
            let Some(unshifted) = transport.regenerate(key, post_start + 1) else { continue };
            let lifts = transport.lifts(key, &unshifted).unwrap();
            let carried = lifts[post_start];
            // The transient's patches: where the old transport's regenerated class differs from the arrival.
            let patches: Vec<(usize, i8)> = (clean_end..post_start)
                .filter(|&k| class_of(&advances[k]) != Some(unshifted[k]))
                .map(|k| (settle + k, advances[k]))
                .collect();
            for &key_post in &post_keys {
                let delta = (key_post + period - carried % period) % period;
                let mut lift = carried % period;
                let mut steps = None;
                for step in 0..period {
                    if lift == key_post {
                        steps = Some(step);
                        break;
                    }
                    let Some(class) = transport.emit(lift) else { break };
                    lift = (lift + transport.advances()[class]) % period;
                }
                readings.push(format!(
                    "pre key {key} carried to {carried} → post key {key_post}: δ = {delta} (mod {period}), on the carried cycle after {steps:?} steps; transient patches {patches:?}"
                ));
            }
        }
        println!(
            "§key frame {:?} (D = {period}): advances {:?}; pre fibre {} keys, post fibre {} keys; {}; {} ns",
            helix.periods(),
            transport.advances(),
            pre.len(),
            post_keys.len(),
            readings.join(" | "),
            clock.elapsed().as_nanos() - started
        );
    }
}

/// One exact reading in turns: its whole winding `⌊t⌋` and its open phase `t − ⌊t⌋`, both exact.
fn winding_and_phase(turns: &holonics::ratio::Rat) -> String {
    let whole = turns.floor();
    format!("{} + {}", whole.to_integer(), turns - &whole)
}

/// **R-clock: the station and joint clocks across the shift, and the map between them** (the departure
/// record §11, R-clock; the owners `Aeon/Clock/Reading.exactForm`, `Physics/Information/ClockJoin.join_iff_silent`).
/// The physical station reads each tick's advance `a` as `a/4` turns (`SectionReader`); the `[7, 2]` located
/// joint clock steps its lift `ℓ` by the arrived class's located advance `A` and reads `ℓ/14` turns. Both start
/// at the settle: `P = 0` quarter-turns, `ℓ` = the clean passage's key. The open-phase correction at a tick is
/// `φ = ℓ/14 − P/4`. Printed exactly:
/// - the cochain `A/14 − a/4` per class;
/// - on the clean passage, `φ` as a function `Φ` of the phase class `ℓ mod 14` (checked single-valued), the
///   candidate station-to-joint map `ℓ/14 = P/4 + Φ(ℓ mod 14)`;
/// - through the transient, `φ` at every tick while `ℓ` is determined (up to the first departure), with
///   `φ − Φ(ℓ mod 14)` where `ℓ mod 14` is on the clean orbit;
/// - at the post-transient tick, `ℓ ≡ post key (mod 14)` and each departure advances `ℓ` by less than one
///   period, so the departures' total is one of finitely many candidates. For each, the drift
///   `c = φ − Φ(post key)` is printed. A candidate with `c = 0` keeps the clocks joined by the same map, and
///   the departures' windings then follow from it. No candidate with `c = 0` is the obstruction, and its
///   non-integral jump is printed.
/// Nothing is asserted, and no winding is assigned.
#[test]
fn the_station_and_joint_clocks_across_the_shift() {
    use holonics::compression::keys::transport::{TransportFibre, TransportLocation};
    use holonics::ratio::Rat;
    use std::collections::BTreeMap;
    let clock = std::time::Instant::now();
    let (settle, length, windows, shift, by) = (120usize, 120usize, 6usize, 360usize, 3usize);
    let tone = shifted_tone(settle + windows * length, shift, by);
    let (word, _) = tone_window_of(&tone, settle, windows * length);
    let advances: Vec<i8> = word.symbols().iter().map(|s| s.advance).collect();
    let clean_end = shift - settle;
    let mut dictionary: Vec<i8> = Vec::new();
    for advance in &advances[..clean_end] {
        if !dictionary.contains(advance) {
            dictionary.push(*advance);
        }
    }
    let class_of = |a: &i8| dictionary.iter().position(|d| d == a);
    let clean: Vec<usize> = advances[..clean_end].iter().map(|a| class_of(a).unwrap()).collect();
    let helix = FrameFamily::pairs(9).unwrap().frames().iter().find(|h| h.periods() == [7, 2]).unwrap().clone();
    let period = helix.period() as i64;
    let location = TransportLocation::locate(helix, dictionary.len(), &[clean.clone()]).unwrap();
    let TransportFibre::One(transport) = location.fibre() else { panic!("[7, 2] carries the clean passage") };
    let located: Vec<i64> = transport.advances().iter().map(|&a| a as i64).collect();
    let turns = |numerator: i64, denominator: i64| Rat::new(numerator.into(), denominator.into());
    println!("§rclock dictionary {dictionary:?}, located advances {located:?} in ℤ/{period}; port read {} ns", clock.elapsed().as_nanos());
    for (class, advance) in dictionary.iter().enumerate() {
        println!(
            "§rclock cochain: class {class} (advance {advance}): {} − {} = {}",
            turns(located[class], period),
            turns(*advance as i64, 4),
            turns(located[class], period) - turns(*advance as i64, 4)
        );
    }
    // The physical boundary at every tick: the station's lift in quarter-turns from the settle.
    let mut running = 0i64;
    let mut station = vec![0i64];
    for a in &advances {
        running += *a as i64;
        station.push(running);
    }
    println!("§rclock station lift P at every tick from {settle} (quarter-turns, {} values): {station:?}", station.len());
    // The clean passage: the potential as a function of the phase class.
    let pre_key = transport.keys(&clean)[0] as i64;
    let mut clean_phi = Vec::with_capacity(clean_end);
    let (mut lift, mut physical) = (pre_key, 0i64);
    let mut profile: BTreeMap<i64, Rat> = BTreeMap::new();
    let mut single_valued = true;
    for k in 0..clean_end {
        let phi = turns(lift, period) - turns(physical, 4);
        clean_phi.push(phi.to_string());
        match profile.get(&lift.rem_euclid(period)) {
            Some(seen) if *seen != phi => single_valued = false,
            Some(_) => {}
            None => {
                profile.insert(lift.rem_euclid(period), phi);
            }
        }
        lift += located[clean[k]];
        physical += advances[k] as i64;
    }
    println!("§rclock clean passage: φ at every tick {settle}..{shift}: [{}]", clean_phi.join(", "));
    println!(
        "§rclock clean passage: Φ(ℓ mod {period}) on the orbit {:?}; single-valued: {single_valued}; at the shift ℓ = {lift}, P = {physical} quarter-turns",
        profile.iter().map(|(c, v)| format!("{c}: {v}")).collect::<Vec<_>>()
    );
    // The transient, tick by tick while the lift is determined.
    let first_departure = advances.iter().position(|a| class_of(a).is_none()).unwrap();
    let last_departure = advances.iter().rposition(|a| class_of(a).is_none()).unwrap();
    let post_start = last_departure + 1;
    let mut in_dictionary_after = 0i64;
    let mut departures = Vec::new();
    let mut physical_transient = 0i64;
    for k in clean_end..post_start {
        let determined = k < first_departure;
        if determined {
            let phi = turns(lift, period) - turns(physical, 4);
            let drift = profile.get(&lift.rem_euclid(period)).map(|f| format!("{}", &phi - f)).unwrap_or_else(|| "off the clean orbit".into());
            println!(
                "§rclock tick {} advance {}: ℓ = {lift} ({}), P = {physical} ({}), φ = {phi}, φ − Φ = {drift}",
                settle + k,
                advances[k],
                winding_and_phase(&turns(lift, period)),
                winding_and_phase(&turns(physical, 4))
            );
        } else {
            // The residual dependence: ℓ = (lift at the first departure) + located increments since + the
            // unlocated departures so far, each in [0, period).
            let known = lift + in_dictionary_after;
            let unlocated = departures.len();
            println!(
                "§rclock tick {} advance {}{}: ℓ = {known} + X_{unlocated} with X_{unlocated} ∈ [0, {}) unlocated ({} departure edges), P = {physical} ({}), φ = {} + X_{unlocated}/{period}",
                settle + k,
                advances[k],
                if class_of(&advances[k]).is_none() { " (departure)" } else { "" },
                unlocated as i64 * period,
                unlocated,
                winding_and_phase(&turns(physical, 4)),
                turns(known, period) - turns(physical, 4)
            );
        }
        match class_of(&advances[k]) {
            Some(class) if determined => lift += located[class],
            Some(class) => in_dictionary_after += located[class],
            None => departures.push((settle + k, advances[k])),
        }
        physical += advances[k] as i64;
        physical_transient += advances[k] as i64;
    }
    // At the post-transient tick: ℓ = lift + in_dictionary_after + X, X the departures' unlocated total.
    let post: Vec<usize> = advances[post_start..].iter().map(|a| class_of(a).unwrap()).collect();
    let post_key = transport.keys(&post)[0] as i64;
    let base = lift + in_dictionary_after;
    let x0 = (post_key - base).rem_euclid(period);
    let target = profile.get(&post_key).cloned();
    println!(
        "§rclock departures {} at {:?} (first at {}): joint increments unlocated; each in [0, {period}); physical over the transient {} quarter-turns; at tick {}: P = {physical}, post key {post_key}, Φ(post key) = {}",
        departures.len(),
        departures,
        settle + first_departure,
        physical_transient,
        settle + post_start,
        target.as_ref().map(|t| t.to_string()).unwrap_or_else(|| "off the clean orbit".into())
    );
    let mut joined = Vec::new();
    let mut x = x0;
    while x < departures.len() as i64 * period {
        let lift_post = base + x;
        let phi = turns(lift_post, period) - turns(physical, 4);
        let drift = target.as_ref().map(|t| &phi - t);
        println!(
            "§rclock candidate: departures' total X = {x}, ℓ = {lift_post} ({}), φ = {phi}, drift c = {}",
            winding_and_phase(&turns(lift_post, period)),
            drift.as_ref().map(|d| d.to_string()).unwrap_or_else(|| "undefined".into())
        );
        if drift.as_ref().is_some_and(|d| d == &Rat::from_integer(0.into())) {
            joined.push(x);
        }
        x += period;
    }
    println!("§rclock verdict: candidates with c = 0: {joined:?} (a single one keeps the clocks joined by the clean map; none is the obstruction)");
    // Per ring: the rekey's clock synchronization reads each ring's ticks, not only the joint lift. Ring g
    // ticks a_g(c) plus the carry in from ring g − 1 (`CarryHelix::step_digits`); its clock reads T_g/d_g turns.
    let periods: Vec<u64> = transport.helix().periods().to_vec();
    let digits_of: Vec<Vec<u64>> = (0..dictionary.len()).map(|c| transport.digits(c)).collect();
    let step = |tau: &[u64], t: &mut [i64], class_digits: &[u64]| -> Vec<u64> {
        let (stepped, carries) = transport.helix().step_digits(tau, class_digits);
        for g in 0..periods.len() {
            let carry_in = if g == 0 { 0 } else { carries[g - 1] };
            t[g] += (class_digits[g] + carry_in) as i64;
        }
        stepped
    };
    let mut tau = transport.helix().digits(pre_key as u64);
    let mut ticks = vec![0i64; periods.len()];
    let mut ring_profiles: Vec<BTreeMap<i64, Rat>> = vec![BTreeMap::new(); periods.len()];
    let mut ring_single = vec![true; periods.len()];
    let mut p_quarters = 0i64;
    for k in 0..clean_end {
        let class_key = transport.helix().of_digits(&tau) as i64;
        for g in 0..periods.len() {
            let phi = turns(ticks[g], periods[g] as i64) - turns(p_quarters, 4);
            match ring_profiles[g].get(&class_key) {
                Some(seen) if *seen != phi => ring_single[g] = false,
                Some(_) => {}
                None => {
                    ring_profiles[g].insert(class_key, phi);
                }
            }
        }
        tau = step(&tau, &mut ticks, &digits_of[clean[k]]);
        p_quarters += advances[k] as i64;
    }
    for g in 0..periods.len() {
        println!(
            "§rclock ring {g} (period {}): Φ_{g} on the clean orbit {:?}; single-valued: {}; at the shift T_{g} = {}",
            periods[g],
            ring_profiles[g].iter().map(|(c, v)| format!("{c}: {v}")).collect::<Vec<_>>(),
            ring_single[g],
            ticks[g]
        );
    }
    // Through the transient up to the first departure, then the departures' per-ring totals as candidates.
    let (tau_shift, ticks_shift) = (tau.clone(), ticks.clone());
    let mut tau_t = tau_shift.clone();
    let mut ticks_t = ticks_shift.clone();
    for k in clean_end..first_departure {
        tau_t = step(&tau_t, &mut ticks_t, &digits_of[class_of(&advances[k]).unwrap()]);
    }
    let after: Vec<usize> = (first_departure..post_start).filter_map(|k| class_of(&advances[k])).collect();
    let post_digits = transport.helix().digits(post_key as u64);
    for &x in &joined {
        let mut ring_joined = Vec::new();
        for s1 in 0..=(departures.len() as i64) {
            let s0 = x - (periods[0] as i64) * s1;
            if s0 < 0 || s0 > departures.len() as i64 * (periods[0] as i64 - 1) {
                continue;
            }
            // Totals across the transient: ring 0 ticks its digits; ring 1 ticks its digits and ring 0's wraps.
            let a0_in: i64 = (clean_end..post_start).filter_map(|k| class_of(&advances[k])).map(|c| digits_of[c][0] as i64).sum();
            let a1_in: i64 = (clean_end..post_start).filter_map(|k| class_of(&advances[k])).map(|c| digits_of[c][1] as i64).sum();
            let t0 = ticks_shift[0] + a0_in + s0;
            let wraps = (tau_shift[0] as i64 + a0_in + s0) / periods[0] as i64;
            let t1 = ticks_shift[1] + a1_in + s1 + wraps;
            // A ring's phase is its starting digit plus its absolute ticks, modulo its period.
            let start = transport.helix().digits(pre_key as u64);
            let consistent = (
                (start[0] as i64 + t0).rem_euclid(periods[0] as i64) as u64,
                (start[1] as i64 + t1).rem_euclid(periods[1] as i64) as u64,
            ) == (post_digits[0], post_digits[1]);
            let drifts: Vec<String> = [t0, t1]
                .iter()
                .enumerate()
                .map(|(g, &t)| {
                    ring_profiles[g]
                        .get(&post_key)
                        .map(|f| (turns(t, periods[g] as i64) - turns(physical, 4) - f).to_string())
                        .unwrap_or_else(|| "off the clean orbit".into())
                })
                .collect();
            println!(
                "§rclock per-ring candidate for X = {x}: departures' ring-0 total S0 = {s0}, ring-1 total S1 = {s1}; T_0 = {t0}, T_1 = {t1} (ring-0 wraps over the transient {wraps}); digits match the post key: {consistent}; drifts c_0 = {}, c_1 = {}",
                drifts[0], drifts[1]
            );
            if consistent && drifts.iter().all(|d| d == "0") {
                ring_joined.push((s0, s1));
            }
        }
        println!("§rclock per-ring verdict for X = {x}: joined splits (S0, S1) = {ring_joined:?}; in-dictionary transient classes after the first departure {:?}", after.len());
    }
    println!("§rclock elapsed {} ns", clock.elapsed().as_nanos());
}

/// **C1c: the departures located by the station join** (the departure record §13b; the owner
/// `LocatedTransport::station_join`). The clean passage locates the `[7, 2]` transport of `W1`'s classes. The
/// whole shifted passage from the settle is then read with the departures as new classes (first-occurrence
/// order) and each emission's station advance as the section's own quarter-turn advance. The join enumerates
/// the new classes' advances and keeps those under which the joint lift and the station stay joined on every
/// visited phase. Printed: the fibre, the potential on every visited phase, the new classes' advances with
/// their digits, and the defects of the untaken edges between visited phases (zero certified, nonzero an
/// obstruction). Nothing is fed and nothing is asserted.
#[test]
fn the_departures_located_by_the_station_join() {
    use holonics::compression::keys::transport::{StationFibre, TransportFibre, TransportLocation};
    let clock = std::time::Instant::now();
    let (settle, length, windows, shift, by) = (120usize, 120usize, 6usize, 360usize, 3usize);
    let tone = shifted_tone(settle + windows * length, shift, by);
    let (word, _) = tone_window_of(&tone, settle, windows * length);
    let advances: Vec<i8> = word.symbols().iter().map(|s| s.advance).collect();
    let clean_end = shift - settle;
    let mut alphabet: Vec<i8> = Vec::new();
    for advance in &advances[..clean_end] {
        if !alphabet.contains(advance) {
            alphabet.push(*advance);
        }
    }
    let known = alphabet.len();
    let passage: Vec<usize> = advances
        .iter()
        .map(|a| match alphabet.iter().position(|d| d == a) {
            Some(code) => code,
            None => {
                alphabet.push(*a);
                alphabet.len() - 1
            }
        })
        .collect();
    let helix = FrameFamily::pairs(9).unwrap().frames().iter().find(|h| h.periods() == [7, 2]).unwrap().clone();
    let clean: Vec<usize> = passage[..clean_end].to_vec();
    let location = TransportLocation::locate(helix, known, &[clean.clone()]).unwrap();
    let TransportFibre::One(transport) = location.fibre() else { panic!("[7, 2] carries the clean passage") };
    let key = transport.keys(&clean)[0];
    let station: Vec<i64> = advances.iter().map(|&a| a as i64).collect();
    // The enumeration's compute ceiling, 2^20 tuples: each tuple walks the passage once.
    let join = transport.station_join(key, &passage, &station, 4, 1 << 20).unwrap();
    println!(
        "§join passage {} emissions; classes (advances) {alphabet:?}, known {known}; key {key}; {} branches over ℤ/{}; port read and join {} ns",
        passage.len(),
        join.branched,
        transport.helix().period(),
        clock.elapsed().as_nanos()
    );
    match &join.fibre {
        StationFibre::One(tuple) => {
            for (i, a) in tuple.iter().enumerate() {
                println!(
                    "§join new class {} (advance {}): located A = {a}, digits {:?}",
                    known + i,
                    alphabet[known + i],
                    transport.helix().digits(*a)
                );
            }
            println!("§join potential ψ on every visited phase: {:?}", join.profile);
            let certified = join.defects.iter().filter(|d| d.2 == Some(0)).count();
            let obstructions: Vec<_> = join.defects.iter().filter(|d| d.2.is_some_and(|x| x != 0)).collect();
            let unresolved = join.defects.iter().filter(|d| d.2.is_none()).count();
            println!(
                "§join untaken edges between visited phases: {} read, {certified} certified (defect 0), {unresolved} unresolved, {} obstructions {:?}",
                join.defects.len(),
                obstructions.len(),
                obstructions
            );
        }
        other => println!("§join fibre {other:?}"),
    }
    // Causally: the fibre on every reached prefix from the first departure. A whole-passage read uses the
    // clean span after the transient (its future) and is a retrospective check; the consumer publishes only
    // at the first reached boundary where the fibre is one.
    // The consumer's carrier: one incremental state, fed each emission as it arrives; nothing of an
    // emission is kept after it is consumed. P2 compares its readings with the independent whole-tuple
    // enumeration's receipt (`STATION_JOIN.v1`).
    let first_departure = passage.iter().position(|&c| c >= known).unwrap();
    let mut published = None;
    let mut state = transport.open_station_join(key, 4, 1 << 20).unwrap();
    for k in 0..first_departure {
        state.push(passage[k], station[k]).unwrap();
    }
    for end in first_departure + 1..=passage.len().min(first_departure + 40) {
        let step = state.push(passage[end - 1], station[end - 1]).unwrap();
        let reached = state.reading();
        let reading = match &reached.fibre {
            StationFibre::One(tuple) => {
                if published.is_none() {
                    published = Some((settle + end, tuple.clone()));
                }
                let view = &state.survivors()[0];
                format!("one {tuple:?}; per-ring ticks from the settle {:?}, digits {:?}", view.ticks, view.digits)
            }
            StationFibre::Plural { solutions } => format!("plural ({solutions})"),
            StationFibre::Empty => "empty".to_string(),
        };
        println!(
            "§join reached through tick {} (domain {:?}): {reading}; step: {} survivors from parents {:?}, eliminated {:?}",
            settle + end - 1,
            reached.domain,
            step.parents.len(),
            step.parents,
            step.eliminated
        );
    }
    println!("§join first publication from a reached prefix: {published:?}; elapsed {} ns", clock.elapsed().as_nanos());
}

/// **C1c: the departures on the covering frames** (the departure record §9, §14; the owners
/// `TransportLocation`, `LocatedTransport::open_station_join`, `CarryHelix::cell`). On `[7, 2]` and its
/// coverings `[7, 6]`, `[7, 8]`: the clean passage's transport (and `A′ ≡ A mod 14` against `[7, 2]`); the
/// station join carried tick by tick to its causal publication over the whole domain; the published advances
/// modulo 14 against `[7, 2]`'s; then, with each class's advance (the old classes' located, the new classes'
/// published), the receiving cell of every emission through the publication, per class and per span (clean,
/// transient, after). A new class's label is the cell of its first emission, as the location reads it. Printed:
/// each class's cells, whether each class keeps one cell, whether the classes' cells are disjoint, and the
/// capacity (classes against the receiving ring's cells). An extension is admissible on a frame only where all
/// hold; otherwise the failing class and cells are its obstruction. Nothing is asserted.
#[test]
fn the_departures_on_the_covering_frames() {
    use holonics::compression::keys::transport::{StationFibre, TransportFibre, TransportLocation};
    use std::collections::{BTreeMap, BTreeSet};
    let clock = std::time::Instant::now();
    let (settle, length, windows, shift, by) = (120usize, 120usize, 6usize, 360usize, 3usize);
    let tone = shifted_tone(settle + windows * length, shift, by);
    let (word, _) = tone_window_of(&tone, settle, windows * length);
    let advances: Vec<i8> = word.symbols().iter().map(|s| s.advance).collect();
    let clean_end = shift - settle;
    let mut alphabet: Vec<i8> = Vec::new();
    for a in &advances[..clean_end] {
        if !alphabet.contains(a) {
            alphabet.push(*a);
        }
    }
    let known = alphabet.len();
    let passage: Vec<usize> = advances
        .iter()
        .map(|a| match alphabet.iter().position(|d| d == a) {
            Some(c) => c,
            None => {
                alphabet.push(*a);
                alphabet.len() - 1
            }
        })
        .collect();
    let station: Vec<i64> = advances.iter().map(|&a| a as i64).collect();
    let clean: Vec<usize> = passage[..clean_end].to_vec();
    let last_departure = passage.iter().rposition(|&c| c >= known).unwrap();
    let base: Option<Vec<u64>> = None;
    let mut base_advances = base;
    for periods in [[7u64, 2], [7, 6], [7, 8]] {
        let started = clock.elapsed().as_nanos();
        let helix = FrameFamily::pairs(9).unwrap().frames().iter().find(|h| h.periods() == periods).unwrap().clone();
        let period = helix.period();
        let location = TransportLocation::locate(helix.clone(), known, &[clean.clone()]).unwrap();
        let TransportFibre::One(transport) = location.fibre() else {
            println!("§cover frame {periods:?}: the clean passage is not carried");
            continue;
        };
        let old: Vec<u64> = transport.advances().to_vec();
        if base_advances.is_none() {
            base_advances = Some(old.clone());
        }
        let square: Vec<bool> = old.iter().zip(base_advances.as_ref().unwrap()).map(|(a, b)| a % 14 == *b).collect();
        let key = transport.keys(&clean)[0];
        let mut state = transport.open_station_join(key, 4, 1 << 20).unwrap();
        let mut published: Option<(usize, Vec<u64>)> = None;
        for (k, (&code, &s)) in passage.iter().zip(&station).enumerate() {
            state.push(code, s).unwrap();
            if k >= last_departure {
                if let StationFibre::One(tuple) = state.reading().fibre {
                    published = Some((settle + k + 1, tuple));
                    break;
                }
            }
        }
        let Some((boundary, tuple)) = published else {
            println!("§cover frame {periods:?} (D = {period}): old advances {old:?}, square mod 14 {square:?}; no publication over the whole domain; {} ns", clock.elapsed().as_nanos() - started);
            continue;
        };
        let advance_of = |c: usize| if c < known { old[c] } else { tuple[c - known] };
        // The receiving cell of every emission through the publication, per class and span.
        let mut cells: BTreeMap<usize, BTreeMap<&str, BTreeSet<u64>>> = BTreeMap::new();
        let mut lift = key;
        for (k, &code) in passage.iter().enumerate().take(boundary - settle) {
            let span = if k < clean_end { "clean" } else if k <= last_departure { "transient" } else { "after" };
            cells.entry(code).or_default().entry(span).or_default().insert(helix.cell(lift));
            lift = (lift + advance_of(code)) % period;
        }
        let per_class: Vec<(i8, BTreeSet<u64>)> = cells
            .iter()
            .map(|(&c, spans)| (alphabet[c], spans.values().flatten().copied().collect()))
            .collect();
        let one_cell: Vec<bool> = per_class.iter().map(|(_, cs)| cs.len() == 1).collect();
        let mut disjoint = true;
        for i in 0..per_class.len() {
            for j in i + 1..per_class.len() {
                if !per_class[i].1.is_disjoint(&per_class[j].1) {
                    disjoint = false;
                }
            }
        }
        println!(
            "§cover frame {periods:?} (D = {period}, cells {}): old advances {old:?}, square mod 14 {square:?}; published at boundary {boundary}: {tuple:?}, mod 14 {:?}; cells per class and span {:?}; one cell per class {one_cell:?}; disjoint {disjoint}; capacity {} classes on {} cells; {} ns",
            helix.cells(),
            tuple.iter().map(|a| a % 14).collect::<Vec<_>>(),
            cells.iter().map(|(&c, spans)| (alphabet[c], spans.clone())).collect::<Vec<_>>(),
            alphabet.len(),
            helix.cells(),
            clock.elapsed().as_nanos() - started
        );
    }
}

/// **B0: a forward-only residual passes the clock without a class** (the departure record §15, B0). After
/// `W1`'s fresh run on the shifted tone, a departure is passed with the digits of its located advance
/// (`A(2) = 12` on `[7, 2]`, digits `(5, 1)`, the station join's publication at 371, not fed by this test's
/// claim: it reads them from the owner). Checked: (i) a refused residual leaves the continuing state's text
/// unchanged; (ii) an admitted residual moves the lift by exactly the step's ticks; (iii) the register keeps
/// the residual's slot as an unread letter (`u` in its text); (iv) the next ordinary cell is refined,
/// released, compared, deposited and ingested on the field after it.
#[test]
fn a_forward_only_residual_passes_the_clock_without_a_class() {
    use holonics::compression::keys::transport::{StationFibre, TransportFibre, TransportLocation};
    let (settle, length, prefix, shift, by) = (120usize, 120usize, 28usize, 360usize, 3usize);
    let tone = shifted_tone(settle + 6 * length, shift, by);
    let mut w1 = encode_fresh_of(&tone, settle, length, prefix);
    // The departure's advance, read from the station join's causal publication over the clean passage
    // and the first departure's closures (§13c), never written in.
    let (word, _) = tone_window_of(&tone, settle, 6 * length);
    let advances: Vec<i8> = word.symbols().iter().map(|s| s.advance).collect();
    let clean_end = shift - settle;
    let mut alphabet: Vec<i8> = Vec::new();
    for a in &advances[..clean_end] {
        if !alphabet.contains(a) {
            alphabet.push(*a);
        }
    }
    let known = alphabet.len();
    let passage: Vec<usize> = advances
        .iter()
        .map(|a| match alphabet.iter().position(|d| d == a) {
            Some(c) => c,
            None => {
                alphabet.push(*a);
                alphabet.len() - 1
            }
        })
        .collect();
    let helix = FrameFamily::pairs(9).unwrap().frames().iter().find(|h| h.periods() == [7, 2]).unwrap().clone();
    let location = TransportLocation::locate(helix, known, &[passage[..clean_end].to_vec()]).unwrap();
    let TransportFibre::One(transport) = location.fibre() else { panic!("[7, 2] carries the clean passage") };
    let mut state = transport.open_station_join(transport.keys(&passage[..clean_end])[0], 4, 1 << 20).unwrap();
    let mut digits = None;
    for (&code, &a) in passage.iter().zip(&advances) {
        state.push(code, a as i64).unwrap();
        if let StationFibre::One(tuple) = state.reading().fibre {
            if !tuple.is_empty() {
                digits = Some(transport.helix().digits(tuple[0]));
                break;
            }
        }
    }
    let digits = digits.expect("the first departure's class is published");
    let source = w1.context.field.sources()[0];
    let text = |run: &ToneRun| run.resident.continuing_state(source).unwrap().to_text();
    // (i) A refused residual leaves the resident as it was.
    let before = text(&w1.run);
    assert!(w1.run.reference.pass_residual(&mut w1.run.resident, &w1.run.moment, &digits[..1]).is_err());
    assert!(w1.run.reference.pass_residual(&mut w1.run.resident, &w1.run.moment, &[7, 0]).is_err());
    assert_eq!(text(&w1.run), before, "(i) a refused residual leaves the continuing state unchanged");
    // (ii) The lift moves by exactly the step's ticks.
    let lift_before = w1.run.resident.current().lift().to_vec();
    let step = w1.run.reference.pass_residual(&mut w1.run.resident, &w1.run.moment, &digits).unwrap();
    let moved: Vec<_> = w1.run.resident.current().lift().iter().zip(&lift_before).map(|(a, b)| a - b).collect();
    assert_eq!(moved, step.ticks.iter().map(|&t| num_bigint::BigInt::from(t)).collect::<Vec<_>>(), "(ii) the lift moves by the step's ticks");
    // (iii) The register keeps the residual's slot as an unread letter.
    let after = text(&w1.run);
    let address_line = after.lines().find(|l| l.starts_with("address")).unwrap_or("").to_string();
    assert!(address_line.split_whitespace().any(|w| w == "u"), "(iii) the register holds the unread letter: {address_line}");
    // (iv) The next ordinary cell is met on the field after it.
    let (classes, held) = w1.context.pass_on(&mut w1.run, 1, &mut |_, _| 0);
    println!(
        "§b0 digits {digits:?}; step ticks {:?}, carry out {}; register {address_line}; next cell met: class {:?}, held {held}",
        step.ticks, step.carry_out, classes
    );
}

/// **The departures read in the landing chart and as the lifted-turn first moment** (the departure record §16).
/// The retained field of `W1`
/// continues over the shifted passage's cells up to the first departure (the in-dictionary substitution at
/// 363 met as an ordinary cell). At the first departure it releases its face before the tick (the prediction),
/// and the boundary decoder lands each class from the section's current class (`dynamic_section::land`). The
/// landing comparison against the actual landing is then read: finite with its covector, or the support
/// obstruction. For every departure, the support is printed structurally (which classes land at the observed
/// cell), independent of the masses. Nothing is asserted.
#[test]
fn the_departures_read_in_the_landing_chart() {
    use holonics::hnn::dynamic_section::land;
    use holonics::hnn::ratio::LandingComparison;
    use holonics::hnn::ExecutionPort;
    use holonics::receiver::release::{BeyondTolerance, DecisionRule, WithinTolerance};
    let (settle, length, prefix, shift, by) = (120usize, 120usize, 28usize, 360usize, 3usize);
    let tone = shifted_tone(settle + 6 * length, shift, by);
    let mut w1 = encode_fresh_of(&tone, settle, length, prefix);
    let (word, _) = tone_window_of(&tone, settle, 6 * length);
    let symbols = word.symbols().to_vec();
    let dictionary = w1.context.dictionary.clone();
    let ordinal_of = w1.context.classes();
    let first_departure = symbols.iter().position(|s| !dictionary.contains(&s.advance)).unwrap();
    for k in length..first_departure {
        let ordinal = dictionary.iter().position(|d| *d == symbols[k].advance).unwrap();
        let class = class_of_ordinal(&w1.context, ordinal);
        w1.context.pass_on(&mut w1.run, 1, &mut |_, _| class);
    }
    let releasing = DecisionRule::new("release at the grain", WithinTolerance::Release, BeyondTolerance::Hold);
    let (pending, _) = w1.run.reference.refine(&mut w1.run.resident, &w1.run.moment, &w1.run.phases).unwrap();
    let released = w1.run.reference.release(&mut w1.run.resident, &pending, &releasing).unwrap();
    let masses = released.forward.into_released().map(|faces| faces.faces[0].odometer_masses().unwrap());
    let symbol = &symbols[first_departure];
    let landings: Vec<usize> = ordinal_of
        .iter()
        .map(|o| land(symbol.class, dictionary[o.expect("a chart class of the prefix")]).unwrap().1 as usize)
        .collect();
    let observed = land(symbol.class, symbol.advance).unwrap().1 as usize;
    let advances_by_class: Vec<i8> = ordinal_of.iter().map(|o| dictionary[o.unwrap()]).collect();
    match &masses {
        Some(masses) => {
            let comparison = LandingComparison::compare(masses, &landings, observed).unwrap();
            // The lifted-turn first moment: the produced mean signed advance against the section's own advance.
            let signed: Vec<i64> = advances_by_class.iter().map(|&a| a as i64).collect();
            let moment = holonics::hnn::ratio::LiftedMomentComparison::compare(masses, &signed, symbol.advance as i64).unwrap();
            println!(
                "§landing lifted moment at tick {}: produced m = {} turns, observed o = {} turns, Φ = {}, natural-logit covector {:?}, support gap {}",
                settle + first_departure,
                moment.produced,
                moment.observed,
                moment.phi,
                moment.covector.iter().map(|c| c.to_string()).collect::<Vec<_>>(),
                moment.support_gap
            );
            println!(
                "§landing first departure at tick {} (advance {}, from class {}): produced masses {:?} over classes with advances {advances_by_class:?}; their landings {landings:?}; observed landing {observed}; comparison {comparison:?}",
                settle + first_departure,
                symbol.advance,
                symbol.class,
                masses.iter().map(|m| m.to_string()).collect::<Vec<_>>()
            );
        }
        None => println!("§landing first departure at tick {}: the release held (no face)", settle + first_departure),
    }
    for (k, s) in symbols.iter().enumerate().filter(|(_, s)| !dictionary.contains(&s.advance)) {
        let landed_by: Vec<i8> = dictionary.iter().filter(|&&d| land(s.class, d).unwrap().1 == land(s.class, s.advance).unwrap().1).copied().collect();
        println!(
            "§landing departure at tick {} (advance {}, from class {}): observed landing {}; classes landing there {landed_by:?}; {}",
            settle + k,
            s.advance,
            s.class,
            land(s.class, s.advance).unwrap().1,
            if landed_by.is_empty() { "support obstruction".to_string() } else { format!("finite, lifted difference {:?} quarter-turns", landed_by.iter().map(|d| s.advance - d).collect::<Vec<_>>()) }
        );
    }
}

/// **B0's guards** (the departure record §15, review of `78f715c2`): a residual whose step carries the last
/// ring out leaves the aeon awaiting its close, and the next residual is refused (`AeonAwaitingClose`), as an
/// ingest is; after the close, a closing crib longer than the contiguous encoded suffix since the last
/// residual (here none) is refused by `locate_keys`.
#[test]
fn a_residual_respects_the_aeon_and_never_enters_a_closing_crib() {
    use holonics::hnn::{ExecutionPort, HnnError};
    let (settle, length, prefix, shift, by) = (120usize, 120usize, 28usize, 360usize, 3usize);
    let tone = shifted_tone(settle + 6 * length, shift, by);
    let mut w1 = encode_fresh_of(&tone, settle, length, prefix);
    // The largest digits on [7, 2] carry ring 0 into ring 1 on every step; within two steps ring 1 carries out.
    let mut carried = false;
    for _ in 0..4 {
        let step = w1.run.reference.pass_residual(&mut w1.run.resident, &w1.run.moment, &[6, 1]).unwrap();
        if step.carry_out {
            carried = true;
            break;
        }
    }
    assert!(carried, "a residual carries the joint clock out");
    assert!(
        matches!(
            w1.run.reference.pass_residual(&mut w1.run.resident, &w1.run.moment, &[6, 1]),
            Err(HnnError::AeonAwaitingClose)
        ),
        "the next residual waits for the aeon's close"
    );
    let admitted = w1.run.resident.admitted().to_vec();
    w1.run.reference.close_aeon(&mut w1.run.resident, &admitted).unwrap();
    let crib = w1.context.cell(0);
    assert!(
        matches!(
            w1.run.reference.locate_keys(&mut w1.run.resident, &crib, 1),
            Err(HnnError::Shape { what: "a closing crib's cells against the closed aeon's", expected: 0, found: 1 })
        ),
        "a closing crib never spans the residual: the contiguous encoded suffix is empty"
    );
    println!("§guards a carrying residual left the aeon awaiting; the next residual and a spanning crib were refused");
}

/// **The producing carrier read at its pending ratio** (the departure record §17, the minimal first join).
/// After `W1`'s fresh run, the field refines a pending ratio; `Reference::receiving_carrier` reads the actual
/// Word's carrier `f_j = P^τ v_j` at each of its phases' epochs, with the commit it was read at. A second
/// pending ratio is refined, compared and deposited, so the constitution's commit moves, and the first
/// ratio's carrier read is then refused as no longer contemporary. Printed: the epochs, each carrier's width,
/// and the commits.
#[test]
fn the_producing_carrier_is_read_at_its_pending_ratio_and_refused_when_stale() {
    use holonics::hnn::ExecutionPort;
    let (settle, length, prefix, shift, by) = (120usize, 120usize, 28usize, 360usize, 3usize);
    let tone = shifted_tone(settle + 6 * length, shift, by);
    let mut w1 = encode_fresh_of(&tone, settle, length, prefix);
    let run = &mut w1.run;
    let (first, _) = run.reference.refine(&mut run.resident, &run.moment, &run.phases).unwrap();
    let carrier = run.reference.receiving_carrier(&run.resident, &first).unwrap();
    assert_eq!(carrier.epochs.len(), carrier.carriers.len());
    println!(
        "§carrier pending {:?} at commit {}: epochs {:?}, carrier widths {:?}",
        carrier.pending,
        carrier.commit,
        carrier.epochs,
        carrier.carriers.iter().map(Vec::len).collect::<Vec<_>>()
    );
    // A later comparison and deposit move the constitution's commit.
    w1.context.pass_on(run, 1, &mut |_, _| 0);
    let stale = run.reference.receiving_carrier(&run.resident, &first);
    println!("§carrier after a deposit: {stale:?}");
    assert!(stale.is_err(), "a carrier read from an earlier constitution is refused");
}

/// **K1–K3: the learned physical receiving relation at the first departure** (the departure record §17).
/// K1: on the shifted tone's port at every tick through the first departure, the identity-mode reader's
/// `E₀ yᵀ G y / 2` equals the port's stored energy exactly (`T₀ = U₀ = E₀ = 1`). K2–K3: the retained `W1`
/// field continues over the passage's cells to the first departure (363's substitution met as an ordinary
/// cell); it refines before tick 367 and its producing carrier `f` is read at that pending ratio; the port's
/// state after the departure is the observed reading `y`. From `W = 0` a certified step at the actual
/// curvature is taken: `Φ_after ≤ Φ − η a / 2` and `Φ_after < Φ`. The comparison needs no class. Printed:
/// `Φ`, `a`, `C`, `η` and `Φ_after`, exactly.
#[test]
fn the_learned_physical_relation_takes_a_certified_step_at_the_first_departure() {
    use holonics::hnn::ExecutionPort;
    use holonics::hnn::wave::{MatchedWave, ModalReader, PhysicalCarrier, PhysicalReceiving, WavePort};
    use holonics::ratio::Rat;
    let (settle, length, prefix, shift, by) = (120usize, 120usize, 28usize, 360usize, 3usize);
    let tone = shifted_tone(settle + 6 * length, shift, by);
    let (word, _) = tone_window_of(&tone, settle, 6 * length);
    let symbols = word.symbols().to_vec();
    let mut w1 = encode_fresh_of(&tone, settle, length, prefix);
    let dictionary = w1.context.dictionary.clone();
    let first_departure = symbols.iter().position(|s| !dictionary.contains(&s.advance)).unwrap();
    let departure_tick = settle + first_departure;
    // K1 on the port, tick by tick through the first departure.
    let operands = section_ring(1);
    let one = Rat::from_integer(1.into());
    let wave = MatchedWave::new(operands.admittance().clone(), operands.hop().clone(), tone[..=departure_tick].iter().map(|&x| integer(x)).collect()).unwrap();
    let mut port = WavePort::at_rest(operands, 0).unwrap();
    let reader = ModalReader::identity(&port, one.clone(), one.clone(), one.clone()).unwrap();
    let mut checked = 0usize;
    {
        let mut receiving = port.receive(&wave).unwrap();
        for received in receiving.by_ref() {
            let tick = received.unwrap();
            let state = [tick.step.state[0].as_slice(), tick.step.state[1].as_slice()];
            let y = reader.read(state).unwrap();
            assert_eq!(reader.energy_of(&y).unwrap(), tick.step.after, "K1 at tick {}", tick.tick);
            checked += 1;
        }
    }
    let observed = reader.read(port.state()).unwrap();
    // The field to the first departure, then its producing carrier at the pending ratio before the tick.
    for k in length..first_departure {
        let ordinal = dictionary.iter().position(|d| *d == symbols[k].advance).unwrap();
        let class = class_of_ordinal(&w1.context, ordinal);
        w1.context.pass_on(&mut w1.run, 1, &mut |_, _| class);
    }
    let run = &mut w1.run;
    let (pending, _) = run.reference.refine(&mut run.resident, &run.moment, &run.phases).unwrap();
    let carrier = run.reference.receiving_carrier(&run.resident, &pending).unwrap();
    let f = carrier.carriers[0].clone();
    let mut learned = PhysicalReceiving::at_rest(reader.width(), f.len());
    // The step is taken bound to the held producing read, within one call.
    let step = run
        .reference
        .step_physical_receiving(&run.resident, &pending, carrier.epochs[0], PhysicalCarrier::Anchor, &mut learned, &reader, &observed)
        .unwrap();
    // An epoch outside the pending ratio's phases is refused, and the relation is unchanged.
    let before = learned.clone();
    assert!(run.reference.step_physical_receiving(&run.resident, &pending, carrier.epochs[0] + 1_000, PhysicalCarrier::Anchor, &mut learned, &reader, &observed).is_err());
    assert_eq!(learned, before);
    // (4) Width refusals through the public step leave the relation unchanged.
    assert!(run.reference.step_physical_receiving(&run.resident, &pending, carrier.epochs[0], PhysicalCarrier::Anchor, &mut learned, &reader, &observed[1..]).is_err());
    assert_eq!(learned, before);
    let mut narrow = PhysicalReceiving::at_rest(reader.width(), f.len() + 1);
    let narrow_before = narrow.clone();
    assert!(run.reference.step_physical_receiving(&run.resident, &pending, carrier.epochs[0], PhysicalCarrier::Anchor, &mut narrow, &reader, &observed).is_err());
    assert_eq!(narrow, narrow_before);
    let mut tall = PhysicalReceiving::at_rest(reader.width() + 1, f.len());
    let tall_before = tall.clone();
    assert!(run.reference.step_physical_receiving(&run.resident, &pending, carrier.epochs[0], PhysicalCarrier::Anchor, &mut tall, &reader, &observed).is_err());
    assert_eq!(tall, tall_before);
    // The joint residue chart refuses a relation whose width is not the joint ring's cell count.
    let (_, cells) = carrier.joint_phase().unwrap();
    let mut short = PhysicalReceiving::at_rest(reader.width(), cells as usize - 1);
    let short_before = short.clone();
    assert!(run.reference.step_physical_receiving(&run.resident, &pending, carrier.epochs[0], PhysicalCarrier::JointResidue, &mut short, &reader, &observed).is_err());
    assert_eq!(short, short_before);
    // (2) A pending ratio of another occurrence, and a fork whose slots dropped their kept reads, are refused (G14:
    // a fork is a new occurrence; the origin's handle is admitted there only through its re-issue).
    let cloned = run.resident.fork().unwrap();
    assert!(matches!(
        run.reference.step_physical_receiving(&cloned, &pending, carrier.epochs[0], PhysicalCarrier::Anchor, &mut learned, &reader, &observed),
        Err(holonics::hnn::HnnError::UnknownHandle { .. } | holonics::hnn::HnnError::ForeignHandle { .. })
    ));
    let reissued = cloned.reissued(pending).unwrap();
    assert!(run.reference.step_physical_receiving(&cloned, &reissued, carrier.epochs[0], PhysicalCarrier::Anchor, &mut learned, &reader, &observed).is_err());
    assert_eq!(learned, before);
    let certified = step.step.clone().expect("a nonzero residual descends");
    assert!(step.phi_after <= &step.before.phi - &certified.step * &certified.alignment / integer(2), "K2: the certified decrease");
    assert!(step.phi_after < step.before.phi, "K2: Φ decreases on its sample");
    // (2) A pending ratio consumed by its comparison is refused before any deposit moves the commit, and a
    // second pending ratio whose kept read the actual deposit superseded is refused after it.
    {
        let (other, _) = run.reference.refine(&mut run.resident, &run.moment, &run.phases).unwrap();
        let other_epoch = run.reference.receiving_carrier(&run.resident, &other).unwrap().epochs[0];
        let target = w1.context.cell(0);
        let (staged, _) = run.reference.compare(&mut run.resident, pending, &target).unwrap();
        let after_step = learned.clone();
        assert!(run.reference.step_physical_receiving(&run.resident, &pending, carrier.epochs[0], PhysicalCarrier::Anchor, &mut learned, &reader, &observed).is_err());
        assert_eq!(learned, after_step);
        run.reference.deposit(&mut run.resident, staged).unwrap();
        assert!(run.reference.step_physical_receiving(&run.resident, &other, other_epoch, PhysicalCarrier::Anchor, &mut learned, &reader, &observed).is_err());
        assert_eq!(learned, after_step);
    }
    println!(
        "§wphys K1 held at {checked} ticks; departure tick {departure_tick}: carrier width {}, Φ = {}, a = {}, C = {}, η = 2^{} , Φ_after = {}",
        f.len(),
        step.before.phi,
        certified.alignment,
        certified.curvature,
        certified.exponent,
        step.phi_after
    );
}

/// **B1 and K4: one continuing field and one learned physical relation per surviving hypothesis** (the
/// departure record, the B1/K4 consumer, fixed before source). The station join on `[7, 2]` is fed every
/// emission as it arrives. Each of its survivors is a hypothetical continuing field: a whole `Resident`, cloned
/// at a branch with its parent's `W_phys`, and dropped when the join eliminates it. One recording-driven
/// `WavePort` advances once per tick, and its reading `y_t` is lent to every hypothesis (K1 at every tick).
/// Within tick `t`, each hypothesis refines and steps its own `W_phys` on its slot's joint phase in the residue
/// basis (`PhysicalCarrier::JointResidue`, K4's located cause) against `y_t`. Then the cell is met:
/// - an in-dictionary cell is released, compared, deposited and ingested;
/// - a departure's pending ratio is discarded, and the cell is passed by B0 with the digits of the hypothesis's
///   own located advance. The join's joint phase minus the field's is checked to be one gauge throughout.
///
/// Printed per tick and hypothesis: `Φ` before and after, as exact enclosures, with the elapsed milliseconds.
/// Also printed: each publication, and the surviving lineage's readings at the departures. `K4_THROUGH` declares
/// the read's end as a passage index (the development read declares a short one). K2 is asserted wherever a
/// step is taken. K4's acceptance, fixed before source, is asserted over the whole passage: below the zero relation
/// at no fewer than nine tenths of the ticks after the last publication.
#[test]
fn the_physical_relation_read_per_hypothesis_across_the_departures() {
    use holonics::compression::keys::transport::{StationFibre, TransportFibre, TransportLocation};
    use holonics::hnn::wave::{MatchedWave, ModalReader, PhysicalCarrier, PhysicalReceiving, WavePort};
    use holonics::hnn::{ExecutionPort, Handle};
    use holonics::ratio::Rat;
    use holonics::receiver::release::{BeyondTolerance, DecisionRule, WithinTolerance};
    // A hypothesis branches by a fork of its resident (G14: a new occurrence, re-issuing the moment it continues).
    struct Hypothesis {
        resident: holonics::hnn::Resident,
        moment: holonics::hnn::MomentId,
        relation: Option<PhysicalReceiving>,
        series: Vec<(usize, Rat, Rat, Rat)>,
        // The read's own receipt for its exterior analysis (the carrier, the reading and the field's joint phase per
        // tick), printed as `§k4dump` lines only when `K4_DUMP` is set. It is never consumed by the field.
        dump: Vec<String>,
    }
    let clock = std::time::Instant::now();
    let (settle, length, prefix, windows, shift, by) = (120usize, 120usize, 28usize, 6usize, 360usize, 3usize);
    let through: usize = std::env::var("K4_THROUGH").ok().map(|v| v.parse().unwrap()).unwrap_or(windows * length);
    let tone = shifted_tone(settle + windows * length, shift, by);
    let (word, _) = tone_window_of(&tone, settle, windows * length);
    let advances: Vec<i8> = word.symbols().iter().map(|s| s.advance).collect();
    let through = through.min(advances.len());
    let clean_end = shift - settle;
    let mut alphabet: Vec<i8> = Vec::new();
    for a in &advances[..clean_end] {
        if !alphabet.contains(a) {
            alphabet.push(*a);
        }
    }
    let known = alphabet.len();
    let passage: Vec<usize> = advances
        .iter()
        .map(|a| match alphabet.iter().position(|d| d == a) {
            Some(c) => c,
            None => {
                alphabet.push(*a);
                alphabet.len() - 1
            }
        })
        .collect();
    let station: Vec<i64> = advances.iter().map(|&a| a as i64).collect();
    let helix = FrameFamily::pairs(9).unwrap().frames().iter().find(|h| h.periods() == [7, 2]).unwrap().clone();
    let location = TransportLocation::locate(helix, known, &[passage[..clean_end].to_vec()]).unwrap();
    let TransportFibre::One(transport) = location.fibre() else { panic!("[7, 2] carries the clean passage") };
    let mut join = transport.open_station_join(transport.keys(&passage[..clean_end])[0], 4, 1 << 20).unwrap();
    // W1's cells were encoded fresh; the join meets them as emissions.
    let FreshWindow { context, run, .. } = encode_fresh_of(&tone, settle, length, prefix);
    let ToneRun { reference, resident, moment, phases } = run;
    for k in 0..length {
        join.push(passage[k], station[k]).unwrap();
    }
    let dictionary = context.dictionary.clone();
    for (k, &code) in passage.iter().enumerate() {
        assert_eq!(code >= known, !dictionary.contains(&advances[k]), "a departure is a class outside W1's dictionary");
    }
    // The one port, its one reader in declared units, and the recording that drives it.
    let operands = section_ring(1);
    let one = Rat::from_integer(1.into());
    let wave = MatchedWave::new(
        operands.admittance().clone(),
        operands.hop().clone(),
        tone[..settle + through].iter().map(|&x| integer(x)).collect(),
    )
    .unwrap();
    let mut port = WavePort::at_rest(operands, 0).unwrap();
    let reader = ModalReader::identity(&port, one.clone(), one.clone(), one).unwrap();
    let mut receiving = port.receive(&wave).unwrap();
    let mut read_tick = |t: usize| {
        let tick = receiving.next().expect("the port's tick").unwrap();
        assert_eq!(tick.tick, t, "the port's tick is the sample's index");
        let y = reader.read([tick.step.state[0].as_slice(), tick.step.state[1].as_slice()]).unwrap();
        assert_eq!(reader.energy_of(&y).unwrap(), tick.step.after, "K1 at tick {t}");
        y
    };
    for t in 0..settle + length {
        read_tick(t);
    }
    let releasing = DecisionRule::new("release at the grain", WithinTolerance::Release, BeyondTolerance::Hold);
    let fork = |h: &Hypothesis| -> Hypothesis {
        let resident = h.resident.fork().unwrap();
        let moment = resident.reissued(h.moment).unwrap();
        Hypothesis { resident, moment, relation: h.relation.clone(), series: h.series.clone(), dump: h.dump.clone() }
    };
    let mut hypotheses = vec![Hypothesis { resident, moment, relation: None, series: Vec::new(), dump: Vec::new() }];
    let dumping = std::env::var("K4_DUMP").ok();
    let joint = |lift: &[num_bigint::BigInt]| -> u64 {
        // The joint phase on [7, 2]: ring 0's phase plus 7 times ring 1's.
        let periods = transport.helix().periods();
        let mut phase = 0u64;
        let mut scale = 1u64;
        for (l, &p) in lift.iter().zip(periods) {
            let r = l % num_bigint::BigInt::from(p);
            let r: u64 = r.to_string().parse::<i64>().unwrap().rem_euclid(p as i64) as u64;
            phase += scale * r;
            scale *= p;
        }
        phase
    };
    let mut gauge: Option<u64> = None;
    let mut published: Option<Vec<u64>> = None;
    let mut last_publication = 0usize;
    println!("§k4 setup through tick {}: {} ms", settle + length - 1, clock.elapsed().as_millis());
    for k in length..through {
        let t = settle + k;
        let started = clock.elapsed().as_millis();
        let y = read_tick(t);
        // The zero relation's comparison: with `W = 0`, `Φ` is the port's stored energy in units of `E₀`.
        let rest = reader.energy_of(&y).unwrap();
        // Each hypothesis steps its own relation on its own producing carrier against the one reading.
        let mut pendings = Vec::with_capacity(hypotheses.len());
        let before = join.survivors();
        assert_eq!(before.len(), hypotheses.len(), "one hypothesis per survivor at tick {t}");
        for (i, h) in hypotheses.iter_mut().enumerate() {
            let (pending, _) = reference.refine(&mut h.resident, &h.moment, &phases).unwrap();
            let carrier = reference.receiving_carrier(&h.resident, &pending).unwrap();
            let cells = carrier.joint_phase().expect("the joint ring's cells within u64").1 as usize;
            let relation = h.relation.get_or_insert_with(|| PhysicalReceiving::at_rest(reader.width(), cells));
            let step = reference
                .step_physical_receiving(&h.resident, &pending, carrier.epochs[0], PhysicalCarrier::JointResidue, relation, &reader, &y)
                .unwrap();
            if let Some(certified) = &step.step {
                assert!(step.phi_after <= &step.before.phi - &certified.step * &certified.alignment / integer(2), "K2 at tick {t}");
            }
            println!(
                "§k4 tick {t} cell {k} {} hypothesis {i} {:?}: Φ {} against the zero relation's {}, step {}, Φ_after {}; {} ms",
                if passage[k] >= known { "departure" } else { "in-dictionary" },
                before[i].tuple,
                exact_reading(&step.before.phi),
                exact_reading(&rest),
                step.step.as_ref().map_or("none".to_string(), |c| format!("2^{}", c.exponent)),
                exact_reading(&step.phi_after),
                clock.elapsed().as_millis() - started
            );
            h.series.push((t, step.before.phi.clone(), step.phi_after.clone(), rest.clone()));
            if dumping.is_some() {
                let field_phase = joint(h.resident.current().lift());
                let carrier_text: Vec<String> = carrier.carriers[0].iter().map(|x| x.to_string()).collect();
                let reading_text: Vec<String> = y.iter().map(|x| x.to_string()).collect();
                h.dump.push(format!("{t} {field_phase} {} | {} | {}", passage[k], carrier_text.join(" "), reading_text.join(" ")));
            }
            pendings.push(pending);
        }
        // The emission meets the join; survivors branch at a first arrival and are dropped when eliminated.
        let code = passage[k];
        let joined = join.push(code, station[k]).unwrap();
        let after = join.survivors();
        let departure = code >= known;
        let mut children = vec![0usize; hypotheses.len()];
        for &p in &joined.parents {
            children[p] += 1;
        }
        assert!(departure || children.iter().all(|&c| c <= 1), "branching happens only at a departure");
        let mut parents: Vec<Option<Hypothesis>> = hypotheses.into_iter().map(Some).collect();
        let mut next = Vec::with_capacity(joined.parents.len());
        for (i, &p) in joined.parents.iter().enumerate() {
            children[p] -= 1;
            let mut child = if children[p] == 0 { parents[p].take().unwrap() } else { fork(parents[p].as_ref().unwrap()) };
            let pending = child.resident.reissued(pendings[p]).unwrap();
            if departure {
                reference.discard(&mut child.resident, Handle::Pending(pending)).unwrap();
                let advance = after[i].tuple[code - known];
                let digits = transport.helix().digits(advance);
                let phases_before: Vec<String> = child
                    .resident
                    .current()
                    .lift()
                    .iter()
                    .zip(transport.helix().periods())
                    .map(|(l, &p)| (l % num_bigint::BigInt::from(p)).to_string())
                    .collect();
                // The two clocks' full phase transport: the join's joint phase minus the field's, before the step.
                let join_phase = before[p].digits[0] + 7 * before[p].digits[1];
                let offset = (join_phase + 14 - joint(child.resident.current().lift())) % 14;
                assert_eq!(*gauge.get_or_insert(offset), offset, "one joint gauge between the join's clock and the field's at tick {t}");
                let passed = reference.pass_residual(&mut child.resident, &child.moment, &digits).unwrap();
                let increments: Vec<u128> = after[i].ticks.iter().zip(&before[p].ticks).map(|(a, b)| a - b).collect();
                // Both clocks take the full located advance; each ring's carry follows from that clock's own phase,
                // so the per-ring ticks agree only where the two phases carry alike.
                let after_offset = (after[i].digits[0] + 7 * after[i].digits[1] + 14 - joint(child.resident.current().lift())) % 14;
                assert_eq!(after_offset, offset, "the joint gauge is kept through the departure at tick {t}");
                println!(
                    "§k4 departure tick {t} hypothesis {i} A {advance} digits {digits:?}: field ticks {:?} from ring phases {phases_before:?}; join increments {increments:?} from digits {:?}",
                    passed.ticks, before[p].digits
                );
                if passed.carry_out {
                    let admitted = child.resident.admitted().to_vec();
                    reference.close_aeon(&mut child.resident, &admitted).unwrap();
                }
            } else {
                let ordinal = dictionary.iter().position(|d| *d == advances[k]).unwrap();
                let target = context.cell(ordinal);
                reference.release(&mut child.resident, &pending, &releasing).unwrap();
                let (staged, _) = reference.compare(&mut child.resident, pending, &target).unwrap();
                reference.deposit(&mut child.resident, staged).unwrap();
                ingest_whole(&reference, &mut child.resident, Some(child.moment), &target);
            }
            next.push(child);
        }
        if !joined.eliminated.is_empty() || joined.parents.len() != children.len() {
            println!("§k4 tick {t}: {} hypotheses from parents {:?}, eliminated {:?}", next.len(), joined.parents, joined.eliminated);
        }
        hypotheses = next;
        assert!(!hypotheses.is_empty(), "the join keeps a survivor at tick {t}");
        println!("§k4 tick {t} met by {} hypotheses; {} ms", hypotheses.len(), clock.elapsed().as_millis() - started);
        if let StationFibre::One(tuple) = join.reading().fibre {
            if !tuple.is_empty() && published.as_ref() != Some(&tuple) {
                println!("§k4 publication through tick {t}: {tuple:?}; its lineage's series is the field's");
                published = Some(tuple);
                last_publication = t;
            }
        }
    }
    let field = &hypotheses[0];
    let departures: Vec<usize> = (length..through).filter(|&k| passage[k] >= known).map(|k| settle + k).collect();
    for (t, phi, after, rest) in field.series.iter().filter(|(t, ..)| departures.contains(t) || *t + 1 == settle + through) {
        println!("§k4 lineage at tick {t}: Φ {} against the zero relation's {}, Φ_after {}", exact_reading(phi), exact_reading(rest), exact_reading(after));
    }
    // The discriminating reading: on the tick it has not yet stepped on, does the learned relation compare below
    // the zero relation? Counted per span (before the first departure, the departures, after the last).
    let first = departures.first().copied().unwrap_or(usize::MAX);
    let last = departures.last().copied().unwrap_or(0);
    for (span, keep) in [
        ("before the first departure", Box::new(move |t: usize| t < first) as Box<dyn Fn(usize) -> bool>),
        ("at the departures", Box::new({
            let d = departures.clone();
            move |t: usize| d.contains(&t)
        })),
        ("between the departures, in-dictionary", Box::new({
            let d = departures.clone();
            move |t: usize| t > first && t < last && !d.contains(&t)
        })),
        ("after the last departure", Box::new(move |t: usize| t > last)),
    ] {
        let (mut below, mut equal, mut above) = (0usize, 0usize, 0usize);
        for (t, phi, _, rest) in field.series.iter().filter(|(t, ..)| keep(*t)) {
            let _ = t;
            match phi.cmp(rest) {
                std::cmp::Ordering::Less => below += 1,
                std::cmp::Ordering::Equal => equal += 1,
                std::cmp::Ordering::Greater => above += 1,
            }
        }
        println!("§k4 lineage {span}: Φ below the zero relation's at {below} ticks, equal at {equal}, above at {above}");
    }
    // The acceptance, fixed before source: below the zero relation at no fewer than nine tenths of the ticks after
    // the last publication (407 of 452 over the whole passage).
    let after_publication: Vec<_> = field.series.iter().filter(|(t, ..)| *t > last_publication).collect();
    let below = after_publication.iter().filter(|(_, phi, _, rest)| phi < rest).count();
    println!(
        "§k4 acceptance: below the zero relation at {below} of the {} ticks after the last publication (through tick {last_publication})",
        after_publication.len()
    );
    if through == windows * length {
        assert!(10 * below >= 9 * after_publication.len(), "K4: the relation on the joint residue carrier compares below the zero relation");
    }
    if dumping.is_some() {
        for line in &field.dump {
            println!("§k4dump {line}");
        }
    }
    println!("§k4 joint gauge, the join's phase minus the field's: {gauge:?} (mod 14)");
    println!(
        "§k4 read through tick {}: {} hypotheses at the end, published {published:?}; elapsed {} ms",
        settle + through - 1,
        hypotheses.len(),
        clock.elapsed().as_millis()
    );
}
