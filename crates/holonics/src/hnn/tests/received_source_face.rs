//! A source-only exact read face enters the same native Word crossing and opening receipt.
use super::support::{contact, encoded, small_field_of};
use crate::hnn::HnnError;
use crate::hnn::constitution::{CAMPAIGN_ONE_BUDGET, Constitution};
use crate::hnn::field::{ConstitutionRead, Current, Field};
use crate::hnn::moment::{PairPort, SourceMoment};
use crate::hnn::propagation::Operands;
use crate::hnn::word::{Absorption, ExactSourceReadFace, PowerForm, Word, WordOpening};
use crate::ratio::linear::ExactRatMatrix;
use crate::ratio::{Rat, integer};
use num_traits::Zero;

// Self-contained copy of the frozen scalar realization from
// `.local/fluid-output-identification/run/final-p-only-identification.txt`
// (upstream receipt SHA-256: 5f5c21fffd7f74c9cda9e3827b106eb952515ebe56ee368feaf2c9a7d21c6e6e).
// Keeping the fixture here makes this test patch independently buildable.
const LEARNED_MODEL: &str = "\
b = 0, 215/391, 476/775, 78048/152881
c = 1, 0, 0, 0
S0 = 0,1,0,0; 0,0,0,1; 98454/3740305,-2299537/3740305,20601/24131,2681869/3740305; -5799961/28305663,11407615/28305663,-3844000/28305663,8691923/9435221
S1 = 0,0,1,0; 966527/226445304,-15633847/28305663,13834828/28305663,210189/193048; -185459/56104575,-13795136/11220915,77773786/56104575,16126404/18701525; -2011414769/11067514233,392501120/11067514233,1642139833/11067514233,9200525/9435221
";

fn field() -> Field {
    small_field_of(&[4, 3], vec![contact(0, 1, 3, 0)], 1, 4)
}

fn material(field: &Field) -> Constitution {
    Constitution::initial(field, CAMPAIGN_ONE_BUDGET).unwrap()
}

fn matrix_line(model: &str, name: &str) -> ExactRatMatrix {
    let value = model
        .lines()
        .find_map(|line| line.strip_prefix(&format!("{name} = ")))
        .unwrap_or_else(|| panic!("missing learned map {name}"));
    ExactRatMatrix::new(
        value
            .split(';')
            .map(|row| {
                row.split(',')
                    .map(|entry| entry.trim().parse::<Rat>().unwrap())
                    .collect()
            })
            .collect(),
    )
    .unwrap()
}

fn vector_line(model: &str, name: &str) -> Vec<Rat> {
    model
        .lines()
        .find_map(|line| line.strip_prefix(&format!("{name} = ")))
        .unwrap_or_else(|| panic!("missing learned vector {name}"))
        .split(',')
        .map(|entry| entry.trim().parse::<Rat>().unwrap())
        .collect()
}

/// The learned scalar realization's live source coordinate, advanced exactly by its learned map.
struct LearnedLinearSource {
    maps: [ExactRatMatrix; 2],
    current: Vec<Rat>,
}

impl LearnedLinearSource {
    fn from_local_model() -> Self {
        Self {
            maps: [
                matrix_line(LEARNED_MODEL, "S0"),
                matrix_line(LEARNED_MODEL, "S1"),
            ],
            current: vector_line(LEARNED_MODEL, "b"),
        }
    }

    fn advance(&mut self, action: usize) {
        self.current = self.maps[action].apply(&self.current).unwrap();
    }
}

fn left_decoder(port: &ExactRatMatrix) -> ExactRatMatrix {
    let transpose = port.transpose().unwrap();
    transpose
        .multiply(port)
        .unwrap()
        .inverse()
        .unwrap()
        .multiply(&transpose)
        .unwrap()
}

fn exact_dot(left: &[Rat], right: &[Rat]) -> Rat {
    left.iter()
        .zip(right)
        .map(|(left, right)| left * right)
        .sum()
}

fn material_with_nonzero_pair(field: &Field) -> (Constitution, Constitution) {
    let base = material(field);
    let initial_pair = base.pair_port(0, 1).unwrap();
    let (rank, width, alphabet) = (initial_pair.rank(), field.ring(0).width(), field.alphabet());
    let outputs = (0..rank)
        .map(|rho| {
            (0..width)
                .map(|row| {
                    if row == rho % width {
                        integer(1)
                    } else {
                        integer(0)
                    }
                })
                .collect()
        })
        .collect();
    let reads = (0..rank)
        .map(|_| vec![integer(1); alphabet])
        .collect::<Vec<_>>();
    let pair = PairPort::new(outputs, reads.clone(), reads.clone()).unwrap();
    let with_pair = base.clone().with_pair(0, 1, pair).unwrap();
    let zero_outputs = (0..rank).map(|_| vec![integer(0); width]).collect();
    let count_only_pair = PairPort::new(zero_outputs, reads.clone(), reads).unwrap();
    let count_only = base.with_pair(0, 1, count_only_pair).unwrap();
    (with_pair, count_only)
}

#[test]
fn source_moment_and_admitted_read_face_have_the_same_exact_word_opening() {
    let field = field();
    let material = material(&field);
    let mut current = Current::at_rest(&field);
    let mut moment = SourceMoment::open(&field, &current);
    moment
        .ingest(&field, &mut current, &encoded(&field, &[0]))
        .unwrap();

    let legacy_storage = moment.open_storage(&field, &material, &current).unwrap();
    assert!(
        legacy_storage
            .iter()
            .enumerate()
            .all(|(ring, wave)| { field.is_source(ring) || wave.iter().all(Zero::is_zero) })
    );
    let port = material.source_port(0).unwrap();
    let decoder = left_decoder(port);
    let coordinates = decoder.apply(&legacy_storage[0]).unwrap();
    assert_eq!(port.apply(&coordinates).unwrap(), legacy_storage[0]);

    let face = ExactSourceReadFace::admit(&field, &material, 0, coordinates).unwrap();
    assert_eq!(
        face.decoder().multiply(port).unwrap(),
        ExactRatMatrix::identity(4).unwrap()
    );

    // The upstream scalar receiver composed with D is a covector on the physical read face;
    // applying E recovers the exact scalar covector, without a phase-gradient term.
    let scalar = ExactRatMatrix::new(vec![vector_line(LEARNED_MODEL, "c")]).unwrap();
    assert_eq!(
        scalar
            .multiply(face.decoder())
            .unwrap()
            .multiply(port)
            .unwrap(),
        scalar
    );

    let (mut legacy, legacy_receipt) =
        Word::open_exact_received(&field, &material, &current, &moment, &WordOpening::Rest)
            .unwrap();
    let (mut through_face, face_receipt) =
        Word::open_exact_received_from_face(&field, &material, &current, &face, &WordOpening::Rest)
            .unwrap();
    assert_eq!(legacy.change().unwrap(), through_face.change().unwrap());
    assert_eq!(legacy_receipt, face_receipt);
    assert!(legacy_receipt.closes());

    let legacy_tick = legacy.tick().unwrap();
    let face_tick = through_face.tick().unwrap();
    assert!(legacy_tick.closes());
    assert!(face_tick.closes());
    assert_eq!(legacy.change().unwrap(), through_face.change().unwrap());
    assert_eq!(
        legacy.reception_end().unwrap(),
        through_face.reception_end().unwrap()
    );
}

#[test]
fn learned_current_opens_on_the_actual_received_crossing_and_preserves_its_clock() {
    let field = field();
    let material = material(&field);
    let mut learned = LearnedLinearSource::from_local_model();
    learned.advance(0);
    learned.advance(1);
    assert_eq!(learned.current[0], "7277/13175".parse::<Rat>().unwrap());
    assert_ne!(learned.current, vector_line(LEARNED_MODEL, "b"));

    let face = ExactSourceReadFace::admit(&field, &material, 0, learned.current.clone()).unwrap();
    let mut current = Current::at_rest(&field);
    let mut moment = SourceMoment::open(&field, &current);
    moment
        .ingest(&field, &mut current, &encoded(&field, &[0]))
        .unwrap();
    let before_current_lift = current.lift().to_vec();
    let (mut producing, source_receipt) =
        Word::open_exact_received(&field, &material, &current, &moment, &WordOpening::Rest)
            .unwrap();
    assert!(source_receipt.closes());
    producing.tick().unwrap();
    let carry = producing.reception_end().unwrap();
    assert_eq!(carry.ticks, 1);

    let operands = Operands::exact_at_cut(&field, &material, &current).unwrap();
    let conductances: Vec<Rat> = operands
        .contacts()
        .iter()
        .map(|contact| contact.conductance().clone())
        .collect();
    let capacities: Vec<&ExactRatMatrix> = operands
        .contacts()
        .iter()
        .map(|contact| contact.forms().0)
        .collect();
    let resonators: Vec<Option<&ExactRatMatrix>> = operands
        .resonators()
        .iter()
        .map(|resonator| resonator.as_ref().map(|r| r.material().forms().0))
        .collect();
    let crossed = carry
        .crossed(&conductances, &capacities, &resonators)
        .unwrap();
    assert!(
        crossed
            .storage
            .iter()
            .skip(1)
            .flatten()
            .any(|x| !x.is_zero())
            || crossed
                .arrivals
                .iter()
                .flatten()
                .flatten()
                .any(|x| !x.is_zero())
            || crossed
                .states
                .iter()
                .flatten()
                .flatten()
                .any(|x| !x.is_zero()),
        "the fixture must carry a nonzero interior across the crossing"
    );

    let opening = WordOpening::Received {
        carry: carry.clone(),
        absorption: Absorption::Nothing,
    };
    let (mut received, receipt) =
        Word::open_exact_received_from_face(&field, &material, &current, &face, &opening).unwrap();
    assert_eq!(received.opened_at(), carry.ticks);
    assert_eq!(current.lift(), before_current_lift);

    let source_port = material.source_port(0).unwrap();
    let expected_source = source_port.apply(&learned.current).unwrap();
    let mut expected = crossed.clone();
    for &ring in field.sources() {
        expected.storage[ring] = vec![Rat::zero(); field.ring(ring).width()];
    }
    expected.storage[0] = expected_source.clone();
    assert_eq!(received.change().unwrap(), expected);

    let form = PowerForm::read(&field, &material, &current).unwrap();
    assert_eq!(receipt.imposed, form.ring_power(0, &expected_source));
    assert!(receipt.closes());

    let tick = received.tick().unwrap();
    assert!(tick.closes());
    assert_eq!(received.opened_at(), carry.ticks);
    assert_eq!(received.ticks(), 1);
    assert_eq!(current.lift(), before_current_lift);
}

struct PortOverride<'a> {
    base: &'a Constitution,
    source_port: Option<ExactRatMatrix>,
}

impl ConstitutionRead for PortOverride<'_> {
    fn standing(&self, ring: usize) -> &[Rat] {
        self.base.standing(ring)
    }
    fn passive_factor(&self, ring: usize) -> &ExactRatMatrix {
        self.base.passive_factor(ring)
    }
    fn contrast_port(&self, ring: usize) -> &ExactRatMatrix {
        self.base.contrast_port(ring)
    }
    fn slices(&self, ring: usize) -> &[(Vec<Rat>, Vec<Rat>)] {
        self.base.slices(ring)
    }
    fn source_port(&self, ring: usize) -> Option<&ExactRatMatrix> {
        if ring == 0 {
            self.source_port.as_ref()
        } else {
            self.base.source_port(ring)
        }
    }
    fn pair_port(&self, ring: usize, offset: usize) -> Option<&crate::hnn::moment::PairPort> {
        self.base.pair_port(ring, offset)
    }
    fn contact_storage(&self, contact: usize) -> &ExactRatMatrix {
        self.base.contact_storage(contact)
    }
    fn contact_stiffness(&self, contact: usize) -> &ExactRatMatrix {
        self.base.contact_stiffness(contact)
    }
    fn contact_dissipation(&self, contact: usize) -> &ExactRatMatrix {
        self.base.contact_dissipation(contact)
    }
    fn receiving_map(&self, ring: usize) -> Option<&ExactRatMatrix> {
        self.base.receiving_map(ring)
    }
    fn landmarks(&self, ring: usize) -> Option<&crate::compression::landmark::context::Landmarks> {
        self.base.landmarks(ring)
    }
    fn population(&self, ring: usize) -> Option<&crate::receiver::population::PortPopulation> {
        self.base.population(ring)
    }
}

#[test]
fn read_face_refuses_wrong_extent_singular_ports_non_sources_and_stale_material() {
    let field = field();
    let material = material(&field);
    let learned = LearnedLinearSource::from_local_model();

    assert!(matches!(
        ExactSourceReadFace::admit(&field, &material, 0, vec![integer(1); 3]),
        Err(HnnError::Shape {
            what: "source read-face coordinates",
            expected: 4,
            found: 3,
        })
    ));
    assert!(matches!(
        ExactSourceReadFace::admit(&field, &material, 1, learned.current.clone()),
        Err(HnnError::Unadmitted {
            reason: "an exact source read face names a declared source ring",
        })
    ));

    let malformed = PortOverride {
        base: &material,
        source_port: Some(ExactRatMatrix::identity(4).unwrap()),
    };
    assert!(matches!(
        ExactSourceReadFace::admit(&field, &malformed, 0, learned.current.clone()),
        Err(HnnError::Shape {
            what: "source read-face material port E_g",
            ..
        })
    ));
    let dependent = ExactRatMatrix::shaped(
        field.ring(0).width(),
        field.alphabet(),
        (0..field.ring(0).width())
            .map(|_| vec![integer(1); field.alphabet()])
            .collect(),
    )
    .unwrap();
    let singular = PortOverride {
        base: &material,
        source_port: Some(dependent),
    };
    assert!(matches!(
        ExactSourceReadFace::admit(&field, &singular, 0, learned.current.clone()),
        Err(HnnError::Linear(_))
    ));

    let face = ExactSourceReadFace::admit(&field, &material, 0, learned.current).unwrap();
    let changed_port = material
        .source_port(0)
        .unwrap()
        .scaled(&crate::ratio::rat(1, 3));
    let stale = material
        .clone()
        .with_ports(0, None, Some(changed_port), None)
        .unwrap();
    let current = Current::at_rest(&field);
    assert!(matches!(
        Word::open_exact_received_from_face(&field, &stale, &current, &face, &WordOpening::Rest),
        Err(HnnError::Unadmitted {
            reason: "the exact source read face must be admitted on the current material port",
        })
    ));

    let fresh = ExactSourceReadFace::admit(&field, &stale, 0, face.coordinates().to_vec()).unwrap();
    assert_eq!(
        fresh
            .decoder()
            .multiply(stale.source_port(0).unwrap())
            .unwrap(),
        ExactRatMatrix::identity(4).unwrap()
    );

    let mut current = Current::at_rest(&field);
    let mut moment = SourceMoment::open(&field, &current);
    moment
        .ingest(&field, &mut current, &encoded(&field, &[0]))
        .unwrap();
    let before_lift = current.lift().to_vec();
    let (mut producing, _) =
        Word::open_exact_received(&field, &material, &current, &moment, &WordOpening::Rest)
            .unwrap();
    producing.tick().unwrap();
    let carry = producing.reception_end().unwrap();
    let before_stale_open = current.clone();
    let carry_before_stale_open = carry.clone();
    let stale_opening = WordOpening::Received {
        carry: carry.clone(),
        absorption: Absorption::Nothing,
    };
    assert!(matches!(
        Word::open_exact_received_with_carrier(
            &field,
            &stale,
            &current,
            &moment,
            Some(&face),
            &stale_opening,
        ),
        Err(HnnError::Unadmitted {
            reason: "the exact source read face must be admitted on the current material port",
        })
    ));
    assert_eq!(current, before_stale_open);
    assert_eq!(carry, carry_before_stale_open);
    let (stale_fallback, stale_fallback_receipt) = Word::open_exact_received_with_carrier(
        &field,
        &stale,
        &current,
        &moment,
        None,
        &stale_opening,
    )
    .unwrap();
    let (stale_legacy, stale_legacy_receipt) =
        Word::open_exact_received(&field, &stale, &current, &moment, &stale_opening).unwrap();
    assert_eq!(
        stale_fallback.change().unwrap(),
        stale_legacy.change().unwrap()
    );
    assert_eq!(stale_fallback.opened_at(), stale_legacy.opened_at());
    assert!(stale_fallback_receipt.closes());
    assert!(stale_legacy_receipt.closes());
    assert_eq!(current, before_stale_open);
    let operands = Operands::exact_at_cut(&field, &stale, &current).unwrap();
    let conductances: Vec<Rat> = operands
        .contacts()
        .iter()
        .map(|contact| contact.conductance().clone())
        .collect();
    let capacities: Vec<&ExactRatMatrix> = operands
        .contacts()
        .iter()
        .map(|contact| contact.forms().0)
        .collect();
    let resonators: Vec<Option<&ExactRatMatrix>> = operands
        .resonators()
        .iter()
        .map(|resonator| {
            resonator
                .as_ref()
                .map(|resonator| resonator.material().forms().0)
        })
        .collect();
    let crossed = carry
        .crossed(&conductances, &capacities, &resonators)
        .unwrap();
    let (fresh_word, fresh_receipt) = Word::open_exact_received_from_face(
        &field,
        &stale,
        &current,
        &fresh,
        &WordOpening::Received {
            carry: carry.clone(),
            absorption: Absorption::Nothing,
        },
    )
    .unwrap();
    let expected_source = stale
        .source_port(0)
        .unwrap()
        .apply(fresh.coordinates())
        .unwrap();
    let mut expected = crossed;
    for &ring in field.sources() {
        expected.storage[ring] = vec![Rat::zero(); field.ring(ring).width()];
    }
    expected.storage[0] = expected_source;
    assert_eq!(fresh_word.change().unwrap(), expected);
    assert_eq!(fresh_word.opened_at(), carry.ticks);
    assert!(fresh_receipt.closes());
    assert_eq!(current.lift(), before_lift);
}

#[test]
fn combined_source_moment_and_same_port_carrier_decode_work_and_fallback_exactly() {
    let field = field();
    let (material, count_only_material) = material_with_nonzero_pair(&field);
    let mut current = Current::at_rest(&field);
    let mut moment = SourceMoment::open(&field, &current);
    moment
        .ingest(&field, &mut current, &encoded(&field, &[0, 1]))
        .unwrap();
    assert_ne!(
        current.lift()[0],
        0.into(),
        "the SourceMoment baseline has a nonzero phase lift"
    );
    assert!(
        moment
            .offset_table(&field, 0, 1)
            .unwrap()
            .is_some_and(|table| table.counts.iter().any(|count| *count != 0))
    );

    // The baseline is the complete current SourceMoment read, including its nonzero pair
    // response and phase lift. The new carrier uses the seam's explicit unrotated E_g x chart.
    let baseline = moment.open_storage(&field, &material, &current).unwrap();
    let count_only = moment
        .open_storage(&field, &count_only_material, &current)
        .unwrap();
    assert_ne!(
        baseline[0], count_only[0],
        "the fixture's pair response is nonzero"
    );

    let port = material.source_port(0).unwrap();
    let coordinates = (0..field.alphabet())
        .find_map(|column| {
            let mut basis = vec![Rat::zero(); field.alphabet()];
            basis[column] = integer(1);
            let carrier_wave = port.apply(&basis).unwrap();
            (!exact_dot(&baseline[0], &carrier_wave).is_zero()).then_some(basis)
        })
        .expect("a source chart direction has a nonzero power cross term");
    let carrier = port.apply(&coordinates).unwrap();
    let face = ExactSourceReadFace::admit(&field, &material, 0, coordinates.clone()).unwrap();
    assert_ne!(
        carrier,
        field.ring(0).rotate(&carrier, &current.lift()[0]),
        "this fixture distinguishes the admitted unrotated carrier from an added phase law"
    );

    let mut combined = baseline.clone();
    for (value, addend) in combined[0].iter_mut().zip(&carrier) {
        *value += addend;
    }
    let residual: Vec<Rat> = combined[0]
        .iter()
        .zip(&baseline[0])
        .map(|(combined, baseline)| combined - baseline)
        .collect();
    assert_eq!(face.decoder().apply(&residual).unwrap(), coordinates);
    let baseline_decoded = face.decoder().apply(&baseline[0]).unwrap();
    assert!(baseline_decoded.iter().any(|value| !value.is_zero()));
    let combined_decoded = face.decoder().apply(&combined[0]).unwrap();
    assert_eq!(
        combined_decoded,
        baseline_decoded
            .iter()
            .zip(&coordinates)
            .map(|(baseline, carrier)| baseline + carrier)
            .collect::<Vec<_>>()
    );
    assert_ne!(
        combined_decoded, coordinates,
        "decoding must subtract the baseline first"
    );

    let before_lift = current.lift().to_vec();
    let (mut producer, producer_receipt) =
        Word::open_exact_received(&field, &material, &current, &moment, &WordOpening::Rest)
            .unwrap();
    assert!(producer_receipt.closes());
    producer.tick().unwrap();
    let carry = producer.reception_end().unwrap();
    let opening = WordOpening::Received {
        carry: carry.clone(),
        absorption: Absorption::Nothing,
    };
    let (mut carrier_word, carrier_receipt) = Word::open_exact_received_with_carrier(
        &field,
        &material,
        &current,
        &moment,
        Some(&face),
        &opening,
    )
    .unwrap();
    let (mut fallback_word, fallback_receipt) = Word::open_exact_received_with_carrier(
        &field, &material, &current, &moment, None, &opening,
    )
    .unwrap();
    let (mut legacy_word, legacy_receipt) =
        Word::open_exact_received(&field, &material, &current, &moment, &opening).unwrap();

    let operands = Operands::exact_at_cut(&field, &material, &current).unwrap();
    let conductances: Vec<Rat> = operands
        .contacts()
        .iter()
        .map(|contact| contact.conductance().clone())
        .collect();
    let capacities: Vec<&ExactRatMatrix> = operands
        .contacts()
        .iter()
        .map(|contact| contact.forms().0)
        .collect();
    let resonators: Vec<Option<&ExactRatMatrix>> = operands
        .resonators()
        .iter()
        .map(|resonator| resonator.as_ref().map(|r| r.material().forms().0))
        .collect();
    let crossed = carry
        .crossed(&conductances, &capacities, &resonators)
        .unwrap();
    let mut expected = crossed.clone();
    for &ring in field.sources() {
        expected.storage[ring] = vec![Rat::zero(); field.ring(ring).width()];
    }
    expected.storage[0] = combined[0].clone();
    assert_eq!(carrier_word.change().unwrap(), expected);
    assert_eq!(carrier_word.opened_at(), carry.ticks);
    assert_eq!(current.lift(), &before_lift);

    let form = PowerForm::read(&field, &material, &current).unwrap();
    let combined_power = form.ring_power(0, &combined[0]);
    let baseline_power = form.ring_power(0, &baseline[0]);
    let carrier_power = form.ring_power(0, &carrier);
    let cross = &combined_power - &baseline_power - &carrier_power;
    let expected_cross =
        field.step() / integer(2) * field.ring(0).admittance() * exact_dot(&baseline[0], &carrier);
    assert_eq!(cross, expected_cross);
    assert!(
        !cross.is_zero(),
        "the fixture exercises the combined quadratic cross term"
    );
    assert_eq!(carrier_receipt.imposed, combined_power);
    assert_ne!(
        carrier_receipt.imposed,
        &baseline_power + &carrier_power,
        "work must be computed from one combined injection, not added as separate powers"
    );
    assert!(carrier_receipt.closes());

    assert_eq!(
        fallback_word.change().unwrap(),
        legacy_word.change().unwrap()
    );
    assert_eq!(fallback_receipt, legacy_receipt);
    assert!(fallback_receipt.closes());
    assert_eq!(fallback_receipt.imposed, form.ring_power(0, &baseline[0]));
    assert_eq!(fallback_word.opened_at(), carry.ticks);
    assert!(carrier_word.tick().unwrap().closes());
    assert!(fallback_word.tick().unwrap().closes());
    assert!(legacy_word.tick().unwrap().closes());
    assert_eq!(
        fallback_word.reception_end().unwrap(),
        legacy_word.reception_end().unwrap()
    );
    assert_eq!(current.lift(), &before_lift);
}
