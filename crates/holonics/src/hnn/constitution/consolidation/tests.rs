use super::*;
use crate::ratio::integer;

#[test]
fn bounded_receiving_family_explicitly_holds_confidence_before_any_resplit() {
    let at=rule(4);
    let mut bounded=scalar(integer(3),rat(1,97),0,at);
    coarsening::start_native_map(&mut bounded,&BudgetedCarry::new(at.lattice,2),&at).unwrap();
    bounded.begin_receiving_release(at.lattice,1,at.lattice).unwrap();
    let before=bounded.clone();
    let locus=ConfidenceLocus {locus:LinearLocus::Receiving(1),law:&bounded,rule:at,
        prior_scale:0,samples:&[],effort:None};
    assert!(matches!(precision(&locus,PrecisionRole::Donor),Err(ConsolidationHold::UnsupportedNormalLaw)));
    assert!(matches!(precision(&locus,PrecisionRole::Recipient),Err(ConsolidationHold::UnsupportedNormalLaw)));
    assert_eq!(bounded,before);
}

fn rule(exponent: u32) -> ChartRule {
    ChartRule::new(Lattice::new(exponent), 16)
}

fn law(gram: Vec<Vec<Rat>>, remainder: Vec<Vec<Rat>>, scale: u32, at: ChartRule) -> NormalLaw {
    let n = gram.len();
    let mut law = NormalLaw::with_receiving_prior(ExactRatMatrix::zero(2, n).unwrap(), scale);
    law.gram = gram;
    for (i, row) in remainder.iter().enumerate() {
        for (j, value) in row.iter().enumerate() {
            if !value.is_zero() {
                law.gram_carry.0.insert(i * n + j, value.clone());
            }
        }
    }
    law.chart = law.chart.reduced(&law.gram, &at).unwrap().0;
    law
}

fn scalar(gram: Rat, remainder: Rat, scale: u32, at: ChartRule) -> NormalLaw {
    law(vec![vec![gram]], vec![vec![remainder]], scale, at)
}

fn sample(feature: Vec<Rat>, rows: usize) -> Sample {
    Sample {
        weight: Rat::one(),
        feature,
        covector: vec![Rat::zero(); rows],
        masses: None,
    }
}

fn passive(d: Rat) -> ContactConstitution {
    ContactConstitution::new(
        ExactRatMatrix::zero(1, 1).unwrap(),
        ExactRatMatrix::zero(1, 1).unwrap(),
        ExactRatMatrix::from_diagonal(vec![d]).unwrap(),
    )
    .unwrap()
}

fn effort() -> AttainedEffort {
    AttainedEffort {
        original_alignment: Rat::one(),
        applied_rate: Rat::one(),
        odometer_defect: rat(1, 16),
    }
}

fn contact(fraction: Rat) -> AttainedContact {
    AttainedContact {
        contact: 0,
        source_ring: 0,
        sink_ring: 1,
        outgoing_energy: [Rat::one(), Rat::one()],
        source_work: fraction.clone(),
        sink_work: fraction,
        heat: Rat::zero(),
        solve_defect: Rat::zero(),
        split_defect: Rat::zero(),
        interval: Default::default(),
    }
    .accounted_nonstoring()
}

fn input<'a>(
    ring: usize,
    law: &'a NormalLaw,
    at: ChartRule,
    samples: &'a [Sample],
    attained: Option<&'a AttainedEffort>,
) -> ConfidenceLocus<'a> {
    ConfidenceLocus {
        locus: LinearLocus::Receiving(ring),
        law,
        rule: at,
        prior_scale: law.prior_scale(),
        samples,
        effort: attained,
    }
}

fn pair(
    source: &NormalLaw,
    sink: &NormalLaw,
    at: ChartRule,
    samples: &[Sample],
    attained: &AttainedContact,
) -> ConfidenceExchange {
    let e = effort();
    prepare_confidence_exchange(
        input(0, source, at, samples, Some(&e)),
        input(1, sink, at, samples, Some(&e)),
        &passive(Rat::zero()),
        Some(attained),
        u64::MAX,
    )
}

fn prepared(result: ConfidenceExchange) -> (Box<[NormalLaw; 2]>, Box<ConfidenceExchangeReading>) {
    match result {
        ConfidenceExchange::Prepared { laws, reading } => (laws, reading),
        other => panic!("expected prepared exchange: {other:?}"),
    }
}

// Form retained confidence through the same native numerical sample deposit,
// rather than assign a Gram or fabricate a donor's current comparison.
fn previously_observed(locus: LinearLocus, at: ChartRule, feature: Rat) -> NormalLaw {
    let map = ExactRatMatrix::zero(2, 1).unwrap();
    let founding = match locus {
        LinearLocus::Receiving(_) => NormalLaw::with_receiving_prior(map, 0),
        _ => NormalLaw::with_prior(map),
    };
    let previous = [sample(vec![feature], 2)];
    let mut carry = BudgetedCarry::new(at.lattice(), 1);
    founding
        .deposited(&previous, &Rat::zero(), &at, &mut carry)
        .unwrap()
        .0
}

fn native_resistive_interval(source: Rat, sink: Rat) -> AttainedContact {
    use crate::hnn::propagation::{ContactOperands, ExponentReading, transit};
    let zero = ExactRatMatrix::zero(1, 1).unwrap();
    // ContactOperands takes FACTORS. F=[1,1] gives D=F F^T=2 exactly,
    // hence the declared conductance-one nonstoring transmission is 1/2.
    let d = ExactRatMatrix::shaped(1, 2, vec![vec![Rat::one(), Rat::one()]]).unwrap();
    assert_eq!(
        gram(&d).unwrap(),
        ExactRatMatrix::from_diagonal(vec![rat(2, 1)]).unwrap()
    );
    let exponent = ExponentReading {
        quadrance: Rat::zero(),
        exponent: Rat::zero(),
        carry: BigInt::zero(),
        phase: 0,
    };
    let operands = ContactOperands::new(
        (0, 1),
        (vec![0], vec![0]),
        exponent,
        Rat::one(),
        &Rat::one(),
        &zero,
        &zero,
        &d,
    )
    .unwrap();
    let passed = transit(
        &operands,
        &Rat::one(),
        &[source],
        &[sink],
        &[Rat::zero()],
        &[Rat::zero()],
    )
    .unwrap();
    let energy = |wave: &[Rat]| wave.iter().map(|v| v * v).sum::<Rat>() * rat(1, 4);
    AttainedContact {
        contact: 0,
        source_ring: 0,
        sink_ring: 1,
        outgoing_energy: [energy(&passed.channel_in.0), energy(&passed.channel_in.1)],
        source_work: energy(&passed.channel_in.0) - energy(&passed.channel_out.0),
        sink_work: energy(&passed.channel_out.1) - energy(&passed.channel_in.1),
        heat: passed.dissipation,
        solve_defect: Rat::zero(),
        split_defect: Rat::zero(),
        interval: Default::default(),
    }
    .accounted_nonstoring()
}

fn reason(result: ConfidenceExchange) -> ConsolidationHold {
    match result {
        ConfidenceExchange::Held { reason, .. } => reason,
        other => panic!("expected held exchange: {other:?}"),
    }
}

fn full(law: &NormalLaw) -> Vec<Vec<Rat>> {
    let n = law.gram.len();
    (0..n)
        .map(|i| {
            (0..n)
                .map(|j| &law.gram[i][j] + law.gram_carry.at(i * n + j))
                .collect()
        })
        .collect()
}

#[test]
fn actual_pair_conserves_dimensionless_confidence_and_preserves_all_other_material() {
    let at = rule(4);
    let mut source = scalar(rat(5, 1), Rat::zero(), 0, at);
    let mut sink = scalar(rat(3, 1), Rat::zero(), 0, at);
    source.map_carry.0.insert(0, rat(1, 64));
    sink.map_carry.0.insert(1, rat(-1, 64));
    let samples = vec![sample(vec![Rat::one()], 2)];
    let (next, read) = prepared(pair(&source, &sink, at, &samples, &contact(Rat::one())));
    assert_eq!(read.transferred, rat(2, 1));
    assert_eq!(read.confidence_before, [rat(4, 1), rat(2, 1)]);
    assert_eq!(read.confidence_after, [rat(2, 1), rat(4, 1)]);
    assert_eq!(
        read.confidence_before.iter().sum::<Rat>(),
        read.confidence_after.iter().sum()
    );
    assert_eq!(full(&next[0]), vec![vec![rat(3, 1)]]);
    assert_eq!(full(&next[1]), vec![vec![rat(5, 1)]]);
    for (old, new) in [&source, &sink].iter().zip(next.iter()) {
        assert_eq!(old.map, new.map);
        assert_eq!(old.map_carry, new.map_carry);
        assert_eq!(old.phase, new.phase);
        assert_eq!(old.located, new.located);
        assert_eq!(old.carrier, new.carrier);
        assert!(new.chart.certificate() <= &at.target());
    }
    assert_eq!(read.work.observation_terms, 2);
    assert_eq!(read.work.chart_attempts, 2);
    assert!(read.work.reading_ratio_bits > 0);
    assert_eq!(
        read.work.pair_bits_after,
        Some(next.iter().map(|law| law.carrier_bits().total()).sum())
    );
}

#[test]
fn full_gram_remainder_survives_the_coarse_split_without_a_fine_release() {
    let at = rule(0);
    let source = scalar(rat(2, 1), rat(1, 4), 0, at);
    let sink = scalar(Rat::one(), Rat::zero(), 0, at);
    let samples = vec![sample(vec![Rat::one()], 2)];
    let (next, read) = prepared(pair(&source, &sink, at, &samples, &contact(Rat::one())));
    assert_eq!(read.confidence_before[0], rat(5, 4));
    assert_eq!(read.transferred, rat(5, 8));
    assert_eq!(full(&next[0]), vec![vec![rat(13, 8)]]);
    assert_ne!(full(&next[0]), vec![vec![rat(7, 4)]]);
    assert_eq!(next[0].gram[0][0], rat(2, 1));
    assert_eq!(next[0].gram_carry.at(0), rat(-3, 8));
    // Arbitrary rational remainder is preserved, rather than forced onto gamma's fine mesh.
    let third = scalar(rat(2, 1), rat(1, 3), 0, at);
    let (next, _) = prepared(pair(&third, &sink, at, &samples, &contact(Rat::one())));
    assert_eq!(full(&next[0]), vec![vec![rat(5, 3)]]);
    assert_eq!(next[0].gram_carry.at(0), rat(-1, 3));
}

#[test]
fn normalized_mass_respects_the_actual_prior_and_observation_direction() {
    let at = rule(5);
    let source = scalar(rat(5, 1), Rat::zero(), 0, at);
    let sink = scalar(rat(3, 1), Rat::zero(), 0, at);
    let scaled_source = scalar(rat(20, 1), Rat::zero(), 2, at);
    let scaled_sink = scalar(rat(12, 1), Rat::zero(), 2, at);
    let ordinary = vec![sample(vec![Rat::one()], 2)];
    let scaled = vec![sample(vec![rat(2, 1)], 2)];
    let (_, left) = prepared(pair(&source, &sink, at, &ordinary, &contact(Rat::one())));
    let (_, right) = prepared(pair(
        &scaled_source,
        &scaled_sink,
        at,
        &scaled,
        &contact(Rat::one()),
    ));
    assert_eq!(left.confidence_before, right.confidence_before);
    assert_eq!(left.confidence_after, right.confidence_after);
    assert_eq!(left.observation_mass, right.observation_mass);
    let source = law(
        vec![vec![rat(3, 1), Rat::zero()], vec![Rat::zero(), rat(3, 1)]],
        vec![vec![Rat::zero(); 2]; 2],
        0,
        at,
    );
    let sink = NormalLaw::with_receiving_prior(ExactRatMatrix::zero(2, 2).unwrap(), 0);
    let directional = vec![sample(vec![Rat::one(), Rat::zero()], 2)];
    let (next, read) = prepared(pair(&source, &sink, at, &directional, &contact(Rat::one())));
    assert_eq!(read.transferred, rat(2, 1));
    assert_eq!(
        full(&next[1]),
        vec![vec![rat(3, 1), Rat::zero()], vec![Rat::zero(), Rat::one()]]
    );
}

#[test]
fn genuine_observation_is_consumed_once_after_policy_and_later_learning_changes() {
    let at = rule(0);
    let source = scalar(rat(2, 1), rat(1, 4), 0, at);
    let sink = scalar(Rat::one(), Rat::zero(), 0, at);
    let arrived = vec![sample(vec![Rat::one()], 2)];
    let (next, read) = prepared(pair(&source, &sink, at, &arrived, &contact(Rat::one())));
    let mut total = Rat::zero();
    let mut released = Rat::zero();
    for law in next.iter() {
        let mut carry = BudgetedCarry::new(at.lattice(), 1);
        let (deposited, _) = law
            .deposited(&arrived, &Rat::zero(), &at, &mut carry)
            .unwrap();
        total += full(&deposited)[0][0].clone() - Rat::one();
        released += carry
            .released()
            .into_iter()
            .filter(|(carrier, _, _)| *carrier == Carrier::Gram)
            .map(|(_, _, value)| value)
            .sum::<Rat>();
    }
    assert_eq!(
        total,
        read.confidence_before.iter().sum::<Rat>() + read.observation_mass.iter().sum::<Rat>()
            - released
    );
    let future = vec![Sample {
        weight: Rat::one(),
        feature: vec![rat(1, 2)],
        covector: vec![Rat::one(), Rat::zero()],
        masses: None,
    }];
    // A declared finer future distinguishes the two actual carried statistics;
    // grain-zero chart representatives can lawfully select the same direction.
    let future_rule = rule(8);
    let mut before_carry = BudgetedCarry::new(future_rule.lattice(), 1);
    let mut after_carry = BudgetedCarry::new(future_rule.lattice(), 1);
    let old = source
        .prepare(&future, &future_rule, &mut before_carry)
        .unwrap()
        .unwrap();
    let new = next[0]
        .prepare(&future, &future_rule, &mut after_carry)
        .unwrap()
        .unwrap();
    assert_ne!(old.law.gram, new.law.gram);
    assert_ne!(old.unit, new.unit);
    // Present map is equal; the exact next requested learning direction is different.
    assert_eq!(source.map, next[0].map);
}

#[test]
fn no_donor_evidence_holds_but_a_uniform_correlated_comparison_still_learns() {
    let at = rule(8);
    let law = NormalLaw::with_receiving_prior(ExactRatMatrix::zero(4, 1).unwrap(), 0);
    // Uniform p=(1/2,1/2): both surprises and entropy are one bit. Genuine
    // feature-correlated q-p returns do not vanish, so S-H=0 cannot gate learning.
    let samples = vec![
        Sample {
            weight: Rat::one(),
            feature: vec![Rat::one()],
            covector: vec![rat(1, 2), Rat::zero(), rat(-1, 2), Rat::zero()],
            masses: None,
        },
        Sample {
            weight: Rat::one(),
            feature: vec![rat(-1, 1)],
            covector: vec![rat(-1, 2), Rat::zero(), rat(1, 2), Rat::zero()],
            masses: None,
        },
    ];
    let result = prepare_confidence_exchange(
        input(0, &law, at, &samples, None),
        input(1, &law, at, &samples, None),
        &passive(Rat::zero()),
        Some(&contact(Rat::one())),
        u64::MAX,
    );
    assert_eq!(
        reason(result),
        ConsolidationHold::NonpositiveDonorConfidence
    );
    let mut carry = BudgetedCarry::new(at.lattice(), 1);
    let (learned, _) = law
        .deposited(&samples, &Rat::one(), &at, &mut carry)
        .unwrap();
    assert_eq!(learned.gram[0][0], rat(3, 1));
    assert_ne!(learned.map, law.map);
    assert_eq!(samples[0].weight, Rat::one());
    assert_eq!(samples[1].covector[0], rat(-1, 2));
}

#[test]
fn actual_contact_fraction_keeps_defects_and_rejects_unattained_exchange() {
    let at = rule(4);
    let source = scalar(rat(5, 1), Rat::zero(), 0, at);
    let sink = scalar(Rat::one(), Rat::zero(), 0, at);
    let samples = vec![sample(vec![Rat::one()], 2)];
    let mut reading = contact(rat(1, 2));
    reading.source_work = rat(3, 4);
    reading.heat = rat(1, 2);
    reading.solve_defect = rat(1, 8);
    reading.split_defect = rat(1, 8);
    reading = reading.accounted_nonstoring();
    let e = effort();
    let (_, read) = prepared(prepare_confidence_exchange(
        input(0, &source, at, &samples, Some(&e)),
        input(1, &sink, at, &samples, Some(&e)),
        &passive(Rat::one()),
        Some(&reading),
        u64::MAX,
    ));
    assert_eq!(read.fraction, rat(1, 4));
    assert_eq!(read.transferred, rat(4, 5));
    assert_eq!(read.contact, reading);
    reading.split_defect = Rat::zero();
    assert_eq!(
        reason(pair(&source, &sink, at, &samples, &reading)),
        ConsolidationHold::ContactBalance
    );
    for (out, supply, receive) in [
        (Rat::zero(), Rat::one(), Rat::one()),
        (Rat::one(), Rat::one(), Rat::zero()),
        (Rat::one(), rat(-1, 1), rat(-1, 1)),
        (Rat::one(), rat(1, 2), rat(3, 4)),
        (Rat::one(), rat(2, 1), rat(2, 1)),
    ] {
        let mut reading = contact(Rat::one());
        reading.outgoing_energy[0] = out;
        reading.source_work = supply;
        reading.sink_work = receive;
        assert_eq!(
            reason(pair(&source, &sink, at, &samples, &reading)),
            ConsolidationHold::ContactBalance
        );
    }
    let e = effort();
    let mut reverse = contact(Rat::one());
    reverse.source_ring = 1;
    reverse.sink_ring = 0;
    let (_, read) = prepared(prepare_confidence_exchange(
        input(1, &source, at, &samples, Some(&e)),
        input(0, &sink, at, &samples, Some(&e)),
        &passive(Rat::zero()),
        Some(&reverse),
        u64::MAX,
    ));
    assert_eq!(read.rings, [1, 0]);
}

#[test]
fn passive_material_prior_and_complete_precision_are_admitted_exactly() {
    let at = rule(4);
    let source = scalar(rat(5, 1), Rat::zero(), 0, at);
    let sink = scalar(Rat::one(), Rat::zero(), 0, at);
    let samples = vec![sample(vec![Rat::one()], 2)];
    let e = effort();
    let attained = contact(Rat::one());
    for material in [
        passive(rat(-1, 1)),
        ContactConstitution::new(
            ExactRatMatrix::from_diagonal(vec![integer(-1)]).unwrap(),
            ExactRatMatrix::zero(1, 1).unwrap(),
            ExactRatMatrix::identity(1).unwrap(),
        )
        .unwrap(),
        ContactConstitution::new(
            ExactRatMatrix::zero(1, 1).unwrap(),
            ExactRatMatrix::from_diagonal(vec![integer(-1)]).unwrap(),
            ExactRatMatrix::identity(1).unwrap(),
        )
        .unwrap(),
    ] {
        assert_eq!(
            reason(prepare_confidence_exchange(
                input(0, &source, at, &samples, Some(&e)),
                input(1, &sink, at, &samples, Some(&e)),
                &material,
                Some(&attained),
                u64::MAX
            )),
            ConsolidationHold::NonpassiveContact
        );
    }
    let mut foreign = input(0, &source, at, &samples, Some(&e));
    foreign.prior_scale = 1;
    assert_eq!(
        reason(prepare_confidence_exchange(
            foreign,
            input(1, &sink, at, &samples, Some(&e)),
            &passive(Rat::zero()),
            Some(&attained),
            u64::MAX
        )),
        ConsolidationHold::ForeignPrior
    );
    let mut invalid = source.clone();
    invalid.gram_carry.0.insert(0, rat(1, 32));
    // Upper endpoint is excluded by the declared half-open coarse cell.
    assert_eq!(
        reason(pair(&invalid, &sink, at, &samples, &attained)),
        ConsolidationHold::InvalidPrecision
    );
    let zero = scalar(Rat::one(), Rat::zero(), 0, at);
    assert_eq!(
        reason(pair(&zero, &sink, at, &samples, &attained)),
        ConsolidationHold::NonpositiveDonorConfidence
    );
    // Deliberately malformed precision is tested without issuing its invalid chart.
    let mut bad = zero.clone();
    bad.gram[0][0] = rat(1, 2);
    assert_eq!(
        reason(pair(&bad, &sink, at, &samples, &attained)),
        ConsolidationHold::InvalidPrecision
    );
    assert_eq!(
        reason(pair(&source, &sink, at, &[], &attained)),
        ConsolidationHold::NoRecipientObservation
    );
    let mut negative = samples.clone();
    negative[0].weight = rat(-1, 1);
    assert_eq!(
        reason(pair(&source, &sink, at, &negative, &attained)),
        ConsolidationHold::InvalidObservation
    );
    let source_port = NormalLaw::with_prior(ExactRatMatrix::zero(2, 1).unwrap());
    assert_eq!(
        reason(pair(&source_port, &sink, at, &samples, &attained)),
        ConsolidationHold::UnsupportedNormalLaw
    );
    let mut codec = source.clone();
    codec.map_codec =
        coarsening::read_map_codec(&mut "map-codec 16 2 1 4 1/16".lines(), &codec.map).unwrap();
    // A valid installed codec is supported, but its excluded positive half-cell
    // endpoint is not. The confidence action cannot bless malformed Map carry.
    codec.map_carry.0.insert(0, rat(1, 32));
    assert_eq!(
        reason(pair(&codec, &sink, at, &samples, &attained)),
        ConsolidationHold::UnsupportedNormalLaw
    );
    let mut paired = NormalLaw::with_receiving_prior(ExactRatMatrix::zero(2, 2).unwrap(), 0);
    paired.symmetry = PortSymmetry::from_parts(vec![0, 1], vec![Some(1), Some(0)], &[0]);
    let pair_samples = vec![sample(vec![Rat::one(), Rat::zero()], 2)];
    assert_eq!(
        reason(pair(&paired, &paired, at, &pair_samples, &attained)),
        ConsolidationHold::UnsupportedNormalLaw
    );
}

#[test]
fn installed_map_codec_and_signed_map_carry_survive_confidence_exchange_exactly() {
    let at = rule(4);
    let mut source = scalar(rat(5, 1), Rat::zero(), 0, at);
    let mut sink = scalar(Rat::one(), Rat::zero(), 0, at);
    for law in [&mut source, &mut sink] {
        law.map = ExactRatMatrix::new(vec![vec![rat(1, 16)], vec![rat(-1, 16)]]).unwrap();
        law.map_carry.0.insert(0, rat(1, 64));
        law.map_carry.0.insert(1, rat(-1, 64));
        law.map_codec =
            coarsening::read_map_codec(&mut "map-codec 16 2 1 4 1/16".lines(), &law.map).unwrap();
        coarsening::admit_restored_map_codec(law).unwrap();
    }
    let before = [source.clone(), sink.clone()];
    let samples = [sample(vec![Rat::one()], 2)];
    let (laws, reading) = prepared(pair(&source, &sink, at, &samples, &contact(rat(1, 2))));
    assert!(reading.transferred.is_positive());
    assert_eq!(reading.transferred, rat(4, 3));
    assert_eq!(full(&laws[0]), vec![vec![rat(11, 3)]]);
    assert_eq!(full(&laws[1]), vec![vec![rat(7, 3)]]);
    for (old, new) in before.iter().zip(laws.iter()) {
        assert_eq!(old.map, new.map);
        assert_eq!(old.map_carry, new.map_carry);
        assert_eq!(old.map_codec, new.map_codec);
        assert_eq!(old.phase, new.phase);
        assert_eq!(old.located, new.located);
        assert_eq!(old.prior_scale(), new.prior_scale());
        assert_ne!(old.gram, new.gram);
        assert!(new.chart.certificate() <= &at.target());
        coarsening::admit_restored_map_codec(new).unwrap();
    }
    // The same representation admission rejects malformed Map geometry/carry;
    // a confidence renewal does not bless it or partly change the valid donor.
    for malformed in 0..4 {
        let mut invalid = sink.clone();
        match malformed {
            0 => {
                invalid.map_carry.0.insert(0, rat(1, 32));
            }
            1 => {
                invalid.map_carry.0.insert(0, rat(-3, 64));
            }
            2 => {
                invalid.map =
                    ExactRatMatrix::new(vec![vec![rat(1, 32)], vec![rat(-1, 16)]]).unwrap();
            }
            _ => {
                invalid.map_carry.0.insert(2, rat(1, 64));
            }
        }
        assert!(invalid.map_codec.is_some());
        let untouched = [source.clone(), invalid.clone()];
        assert_eq!(
            reason(pair(&source, &invalid, at, &samples, &contact(rat(1, 2)))),
            ConsolidationHold::UnsupportedNormalLaw
        );
        assert_eq!([source.clone(), invalid], untouched);
    }
}

#[test]
fn absent_or_foreign_contact_holds_and_optional_effort_does_not_gate_exchange() {
    let at = rule(4);
    let source = scalar(rat(5, 1), Rat::zero(), 0, at);
    let sink = scalar(Rat::one(), Rat::zero(), 0, at);
    let samples = vec![sample(vec![Rat::one()], 2)];
    let e = effort();
    let material = passive(Rat::zero());
    assert_eq!(
        reason(prepare_confidence_exchange(
            input(0, &source, at, &samples, Some(&e)),
            input(1, &sink, at, &samples, Some(&e)),
            &material,
            None,
            u64::MAX
        )),
        ConsolidationHold::MissingContact
    );
    let mut foreign = contact(Rat::one());
    foreign.source_ring = 4;
    assert_eq!(
        reason(pair(&source, &sink, at, &samples, &foreign)),
        ConsolidationHold::ForeignPair
    );
    for (alignment, rate, defect) in [
        (Rat::zero(), Rat::one(), Rat::zero()),
        (Rat::one(), Rat::zero(), Rat::zero()),
    ] {
        let diagnostic = AttainedEffort {
            original_alignment: alignment,
            applied_rate: rate,
            odometer_defect: defect,
        };
        let (_, read) = prepared(prepare_confidence_exchange(
            input(0, &source, at, &[], None),
            input(1, &sink, at, &samples, Some(&diagnostic)),
            &material,
            Some(&contact(Rat::one())),
            u64::MAX,
        ));
        assert_eq!(read.effort, [None, Some(diagnostic)]);
        assert_eq!(read.observation_mass, [Rat::zero(), Rat::one()]);
        assert_eq!(read.transferred, rat(2, 1));
    }
}

#[test]
fn native_nonstoring_transit_supplies_the_fraction_to_the_actual_normal_policy() {
    use crate::hnn::propagation::{ContactOperands, ExponentReading, transit};
    let zero = ExactRatMatrix::zero(1, 1).unwrap();
    let exponent = ExponentReading {
        quadrance: Rat::zero(),
        exponent: Rat::zero(),
        carry: BigInt::zero(),
        phase: 0,
    };
    let material = ContactOperands::new(
        (0, 1),
        (vec![0], vec![0]),
        exponent,
        Rat::one(),
        &Rat::one(),
        &zero,
        &zero,
        &zero,
    )
    .unwrap();
    let passed = transit(
        &material,
        &Rat::one(),
        &[rat(2, 1)],
        &[Rat::one()],
        &[Rat::zero()],
        &[Rat::zero()],
    )
    .unwrap();
    let energy = |wave: &[Rat]| wave.iter().map(|v| v * v).sum::<Rat>() * rat(1, 4);
    let attained = AttainedContact {
        contact: 0,
        source_ring: 0,
        sink_ring: 1,
        outgoing_energy: [energy(&passed.channel_in.0), energy(&passed.channel_in.1)],
        source_work: energy(&passed.channel_in.0) - energy(&passed.channel_out.0),
        sink_work: energy(&passed.channel_out.1) - energy(&passed.channel_in.1),
        heat: passed.dissipation,
        solve_defect: Rat::zero(),
        split_defect: Rat::zero(),
        interval: Default::default(),
    }
    .accounted_nonstoring();
    assert_eq!(attained.source_work, rat(3, 4));
    assert_eq!(attained.sink_work, rat(3, 4));
    let at = rule(4);
    let source = scalar(rat(5, 1), Rat::zero(), 0, at);
    let sink = scalar(Rat::one(), Rat::zero(), 0, at);
    let samples = vec![sample(vec![Rat::one()], 2)];
    let e = effort();
    let (laws, read) = prepared(prepare_confidence_exchange(
        input(0, &source, at, &samples, Some(&e)),
        input(1, &sink, at, &samples, Some(&e)),
        &passive(Rat::zero()),
        Some(&attained),
        u64::MAX,
    ));
    assert_eq!(read.fraction, rat(3, 4));
    assert_eq!(read.transferred, rat(12, 7));
    assert_eq!(full(&laws[0]), vec![vec![rat(23, 7)]]);
    assert_eq!(full(&laws[1]), vec![vec![rat(19, 7)]]);
}

#[test]
fn native_stored_transit_supplies_positive_charging_work_without_spending_its_storage() {
    use crate::hnn::propagation::{ContactOperands, ExponentReading, transit};
    use crate::ratio::linear::vector::dot;
    let factor = ExactRatMatrix::identity(1).unwrap();
    let operands = ContactOperands::new(
        (0, 1),
        (vec![0], vec![0]),
        ExponentReading {
            quadrance: Rat::zero(),
            exponent: Rat::zero(),
            carry: BigInt::zero(),
            phase: 0,
        },
        Rat::one(),
        &Rat::one(),
        &factor,
        &factor,
        &factor,
    )
    .unwrap();
    let passed = transit(
        &operands,
        &Rat::one(),
        &[integer(2)],
        &[Rat::zero()],
        &[Rat::zero()],
        &[Rat::zero()],
    )
    .unwrap();
    let energy = |wave: &[Rat]| wave.iter().map(|v| v * v).sum::<Rat>() / integer(4);
    let (c, k, d) = operands.forms();
    let mut interval = ContactInterval::default();
    interval
        .record(ContactWorkTick {
            outgoing_energy: [energy(&passed.channel_in.0), energy(&passed.channel_in.1)],
            port_work: [
                energy(&passed.channel_in.0) - energy(&passed.channel_out.0),
                energy(&passed.channel_out.1) - energy(&passed.channel_in.1),
            ],
            storage_change: [
                dot(&passed.rate, &c.apply(&passed.rate).unwrap()) / integer(2),
                dot(
                    &passed.displacement,
                    &k.apply(&passed.displacement).unwrap(),
                ) / integer(2),
            ],
            heat: dot(&passed.midpoint, &d.apply(&passed.midpoint).unwrap()),
            solve_defect: Rat::zero(),
            split_defect: Rat::zero(),
        })
        .unwrap();
    assert!(interval.storage_change().is_positive());
    assert!(interval.charging_work[0].is_positive());
    assert_eq!(interval.charging_work[0], interval.sink_work());
    assert_eq!(interval.releasing_ticks, 0);
    let attained = AttainedContact {
        contact: 0,
        source_ring: 0,
        sink_ring: 1,
        outgoing_energy: interval.outgoing_energy.clone(),
        source_work: interval.source_work(),
        sink_work: interval.sink_work(),
        heat: interval.heat.clone(),
        solve_defect: interval.solve_defect.clone(),
        split_defect: interval.split_defect.clone(),
        interval,
    };
    let at = rule(4);
    let source = previously_observed(LinearLocus::Receiving(0), at, integer(2));
    let sink = NormalLaw::with_receiving_prior(ExactRatMatrix::zero(2, 1).unwrap(), 0);
    let observation = [sample(vec![Rat::one()], 2)];
    let material = ContactConstitution::new(c.clone(), k.clone(), d.clone()).unwrap();
    let (_, read) = prepared(prepare_confidence_exchange(
        input(0, &source, at, &[], None),
        input(1, &sink, at, &observation, None),
        &material,
        Some(&attained),
        u64::MAX,
    ));
    assert!(read.transferred.is_positive());
    assert_eq!(
        read.fraction,
        &attained.interval.charging_work[0] / &attained.outgoing_energy[0]
    );
    assert_eq!(
        &read.confidence_before[0] + &read.confidence_before[1],
        &read.confidence_after[0] + &read.confidence_after[1]
    );
    assert!(read.transferred <= &read.confidence_before[0] / integer(2));
}

#[test]
fn one_observer_cold_sink_uses_prior_donor_evidence_and_consumes_actual_sample_once() {
    let at = rule(4);
    let source = previously_observed(LinearLocus::Receiving(0), at, rat(2, 1));
    let sink = NormalLaw::with_receiving_prior(ExactRatMatrix::zero(2, 1).unwrap(), 0);
    let arrived = [sample(vec![Rat::one()], 2)];
    let contact = native_resistive_interval(rat(2, 1), Rat::zero());
    assert_eq!(contact.outgoing_energy, [Rat::one(), Rat::zero()]);
    assert_eq!(contact.source_work, rat(3, 4));
    assert_eq!(contact.sink_work, rat(1, 4));
    let (next, read) = prepared(prepare_confidence_exchange(
        input(0, &source, at, &[], None),
        input(1, &sink, at, &arrived, None),
        &passive(rat(2, 1)),
        Some(&contact),
        u64::MAX,
    ));
    assert_eq!(
        read.loci,
        [LinearLocus::Receiving(0), LinearLocus::Receiving(1)]
    );
    assert_eq!(read.effort, [None, None]);
    assert_eq!(read.confidence_before, [rat(4, 1), Rat::zero()]);
    assert_eq!(read.observation_mass, [Rat::zero(), Rat::one()]);
    assert_eq!(read.work.observation_terms, 1);
    assert_eq!(read.transferred, rat(4, 5));
    assert_eq!(full(&next[0]), vec![vec![rat(21, 5)]]);
    assert_eq!(full(&next[1]), vec![vec![rat(9, 5)]]);
    assert_eq!(source.map, next[0].map);
    assert_eq!(source.map_carry, next[0].map_carry);
    assert_eq!(source.phase, next[0].phase);
    assert_eq!(source.located, next[0].located);
    let mut carry = BudgetedCarry::new(at.lattice(), 1);
    let (learned, _) = next[1]
        .deposited(&arrived, &Rat::zero(), &at, &mut carry)
        .unwrap();
    let released: Rat = carry
        .released()
        .into_iter()
        .filter(|(carrier, _, _)| *carrier == Carrier::Gram)
        .map(|(_, _, value)| value)
        .sum();
    let total = full(&next[0])[0][0].clone() + full(&learned)[0][0].clone() - rat(2, 1);
    assert_eq!(total, rat(4, 1) + Rat::one() - released);
}

#[test]
fn unsampled_source_or_contrast_donor_uses_its_registered_evidenced_normal_locus() {
    let at = rule(4);
    let sink = NormalLaw::with_receiving_prior(ExactRatMatrix::zero(2, 1).unwrap(), 0);
    let arrived = [sample(vec![Rat::one()], 2)];
    for donor_locus in [LinearLocus::SourcePort(0), LinearLocus::Contrast(0)] {
        let source = previously_observed(donor_locus, at, Rat::one());
        let source_input = ConfidenceLocus {
            locus: donor_locus,
            law: &source,
            rule: at,
            prior_scale: 0,
            samples: &[],
            effort: None,
        };
        let (next, read) = prepared(prepare_confidence_exchange(
            source_input,
            input(1, &sink, at, &arrived, None),
            &passive(Rat::zero()),
            Some(&contact(Rat::one())),
            u64::MAX,
        ));
        assert_eq!(read.loci, [donor_locus, LinearLocus::Receiving(1)]);
        assert_eq!(read.transferred, rat(1, 2));
        assert_eq!(full(&next[0]), vec![vec![rat(3, 2)]]);
        assert_eq!(source.map, next[0].map);
        assert_eq!(source.map_carry, next[0].map_carry);
        assert_eq!(source.phase, next[0].phase);
        assert_eq!(source.located, next[0].located);
    }
    let source = previously_observed(LinearLocus::SourcePort(0), at, Rat::one());
    let wrong_sink = ConfidenceLocus {
        locus: LinearLocus::Contrast(1),
        law: &sink,
        rule: at,
        prior_scale: 0,
        samples: &arrived,
        effort: None,
    };
    assert_eq!(
        reason(prepare_confidence_exchange(
            ConfidenceLocus {
                locus: LinearLocus::SourcePort(0),
                law: &source,
                rule: at,
                prior_scale: 0,
                samples: &[],
                effort: None
            },
            wrong_sink,
            &passive(Rat::zero()),
            Some(&contact(Rat::one())),
            u64::MAX
        )),
        ConsolidationHold::RecipientNotReceiving
    );
}

#[test]
fn measured_contact_transfer_retains_relative_phase_and_has_common_phase_invariance() {
    let at = rule(4);
    let source = previously_observed(LinearLocus::Receiving(0), at, rat(2, 1));
    let sink = NormalLaw::with_receiving_prior(ExactRatMatrix::zero(2, 1).unwrap(), 0);
    let arrived = [sample(vec![Rat::one()], 2)];
    let aligned = native_resistive_interval(rat(2, 1), Rat::one());
    let opposed = native_resistive_interval(rat(2, 1), rat(-1, 1));
    assert_eq!(aligned.outgoing_energy, opposed.outgoing_energy);
    assert_eq!(aligned.sink_work, rat(5, 16));
    assert_eq!(opposed.sink_work, rat(-3, 16));
    let apply = |reading: &AttainedContact| {
        prepare_confidence_exchange(
            input(0, &source, at, &[], None),
            input(1, &sink, at, &arrived, None),
            &passive(rat(2, 1)),
            Some(reading),
            u64::MAX,
        )
    };
    let (_, read) = prepared(apply(&aligned));
    assert_eq!(read.fraction, rat(5, 16));
    assert_eq!(reason(apply(&opposed)), ConsolidationHold::NoChargingWork);
    let common_half_turn = native_resistive_interval(rat(-2, 1), rat(-1, 1));
    assert_eq!(aligned, common_half_turn);
    let (_, common) = prepared(apply(&common_half_turn));
    assert_eq!(read.transferred, common.transferred);
}

#[test]
fn recipient_native_carried_precision_may_have_indefinite_excess() {
    let at = rule(4);
    let founding = NormalLaw::with_receiving_prior(ExactRatMatrix::zero(2, 2).unwrap(), 0);
    // Native bounded Gram deposition releases each entry separately. This
    // genuine numerical feature produces a positive complete precision whose
    // excess is indefinite; no Gram or released part is supplied as evidence.
    // Retain the formerly admitted fixture as an explicit rejected domain:
    // its rounded Gram is positive, but below the unchanged read margin.
    let below_margin = [sample(vec![rat(1, 3), rat(1, 4)], 2)];
    assert!(matches!(
        founding.deposited(
            &below_margin,
            &Rat::zero(),
            &at,
            &mut BudgetedCarry::new(at.lattice(), 1)
        ),
        Err(HnnError::Unadmitted {
            reason: "a solved Gram at its ChartRule read margin"
        })
    ));
    let previous = [sample(vec![rat(1, 4), rat(1, 5)], 2)];
    let mut carry = BudgetedCarry::new(at.lattice(), 1);
    let sink = founding
        .deposited(&previous, &Rat::zero(), &at, &mut carry)
        .unwrap()
        .0;
    assert_eq!(
        full(&sink),
        vec![vec![rat(17, 16), rat(1, 16)], vec![rat(1, 16), rat(33, 32)]]
    );
    at.admit_gram_margin(&sink.gram).unwrap();
    let excess = vec![vec![rat(1, 16), rat(1, 16)], vec![rat(1, 16), rat(1, 32)]];
    assert_eq!(
        &excess[0][0] * &excess[1][1] - &excess[0][1] * &excess[1][0],
        rat(-1, 512)
    );
    assert_eq!(
        inertia(&SymmetricForm::from_rows(excess).unwrap()).negative,
        1
    );
    assert_eq!(
        inertia(&SymmetricForm::from_rows(full(&sink)).unwrap()).positive,
        2
    );
    let source = previously_observed(LinearLocus::SourcePort(0), at, rat(2, 1));
    let current = [sample(vec![Rat::one(), Rat::zero()], 2)];
    let attained = contact(rat(1, 2));
    let (next, reading) = prepared(prepare_confidence_exchange(
        ConfidenceLocus {
            locus: LinearLocus::SourcePort(0),
            ..input(0, &source, at, &[], None)
        },
        input(1, &sink, at, &current, None),
        &passive(Rat::zero()),
        Some(&attained),
        u64::MAX,
    ));
    assert_eq!(reading.confidence_before, [rat(4, 1), rat(3, 32)]);
    assert_eq!(reading.transferred, rat(4, 3));
    assert_eq!(
        full(&next[1]),
        vec![
            vec![rat(115, 48), rat(1, 16)],
            vec![rat(1, 16), rat(33, 32)]
        ]
    );
    assert_eq!(next[1].map, sink.map);
    assert_eq!(next[1].map_carry, sink.map_carry);
    assert_eq!(next[1].phase, sink.phase);
    assert_eq!(next[1].located, sink.located);
    assert_eq!(
        reading.confidence_before.iter().sum::<Rat>(),
        reading.confidence_after.iter().sum()
    );
    // The same native carrier is not an admitted donor under the unchanged
    // donor excess-PSD contract, even though its trace is positive.
    let recipient = [sample(vec![Rat::one()], 2)];
    assert_eq!(
        reason(prepare_confidence_exchange(
            input(0, &sink, at, &[], None),
            input(1, &source, at, &recipient, None),
            &passive(Rat::zero()),
            Some(&attained),
            u64::MAX,
        )),
        ConsolidationHold::InvalidPrecision
    );
    // Corrupt precision is not rescued by the new recipient observation.
    let mut singular = sink.clone();
    singular.gram = vec![vec![Rat::zero(); 2]; 2];
    singular.gram_carry.0.clear();
    assert_eq!(
        reason(prepare_confidence_exchange(
            ConfidenceLocus {
                locus: LinearLocus::SourcePort(0),
                ..input(0, &source, at, &[], None)
            },
            input(1, &singular, at, &current, None),
            &passive(Rat::zero()),
            Some(&attained),
            u64::MAX,
        )),
        ConsolidationHold::InvalidPrecision
    );
}

#[test]
fn rounded_gram_chart_and_pair_budget_hold_without_a_partial_successor() {
    let at = rule(0);
    // Full donor excess is PSD (zero on the all-ones vector). Its halved full
    // Gram is positive, but the actual rounded H' has diagonal 2/offdiag -1,
    // hence a zero eigenvalue. The policy must hold rather than change grain.
    let gram: Vec<Vec<Rat>> = (0..3)
        .map(|i| {
            (0..3)
                .map(|j| if i == j { rat(3, 1) } else { rat(-1, 1) })
                .collect()
        })
        .collect();
    let carry: Vec<Vec<Rat>> = (0..3)
        .map(|i| {
            (0..3)
                .map(|j| if i == j { rat(1, 25) } else { rat(-1, 50) })
                .collect()
        })
        .collect();
    let source = law(gram, carry, 0, at);
    let sink = NormalLaw::with_receiving_prior(ExactRatMatrix::zero(2, 3).unwrap(), 0);
    let samples = vec![sample(vec![Rat::one(), Rat::zero(), Rat::zero()], 2)];
    let original = source.clone();
    assert_eq!(
        reason(pair(&source, &sink, at, &samples, &contact(Rat::one()))),
        ConsolidationHold::RoundedGramNotPositive
    );
    assert_eq!(source, original);
    let source = scalar(rat(5, 1), Rat::zero(), 0, at);
    let sink = scalar(Rat::one(), Rat::zero(), 0, at);
    let samples = vec![sample(vec![Rat::one()], 2)];
    // A wide requested numerical chart is now represented with its decoder, not refused
    // at the old primitive width. Every chart still owes the actual target certificate.
    let wide_rule = rule(256);
    let (wide, _) = prepared(pair(
        &source,
        &sink,
        wide_rule,
        &samples,
        &contact(Rat::one()),
    ));
    for law in wide.iter() {
        assert!(law.chart.certificate() <= &wide_rule.target());
    }
    // Full source H >= I, but halving its excess and rounding gives [[1,1],[1,2]]:
    // positive definite yet below ChartRule's required 31/32 margin. This is a
    // genuine chart admission refusal, independent of an integer word width.
    let margin_source = law(
        vec![vec![rat(2, 1), rat(1, 1)], vec![rat(1, 1), rat(4, 1)]],
        vec![vec![rat(-1, 5), rat(1, 5)], vec![rat(1, 5), rat(-1, 5)]],
        0,
        at,
    );
    let margin_sink = NormalLaw::with_receiving_prior(ExactRatMatrix::zero(2, 2).unwrap(), 0);
    let margin_samples = vec![sample(vec![Rat::one(), Rat::zero()], 2)];
    let original_margin = margin_source.clone();
    assert_eq!(
        reason(pair(
            &margin_source,
            &margin_sink,
            at,
            &margin_samples,
            &contact(Rat::one())
        )),
        ConsolidationHold::ChartUnavailable
    );
    assert_eq!(margin_source, original_margin);
    let e = effort();
    let result = prepare_confidence_exchange(
        input(0, &source, at, &samples, Some(&e)),
        input(1, &sink, at, &samples, Some(&e)),
        &passive(Rat::zero()),
        Some(&contact(Rat::one())),
        0,
    );
    match result {
        ConfidenceExchange::Held {
            reason: ConsolidationHold::PairBudget,
            work,
        } => {
            assert_eq!(work.chart_attempts, 2);
            assert!(work.pair_bits_after.unwrap() > 0);
        }
        other => panic!("expected charged pair budget hold: {other:?}"),
    }
}
