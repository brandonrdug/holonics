use super::*;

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
    }
}

fn input<'a>(
    ring: usize,
    law: &'a NormalLaw,
    at: ChartRule,
    samples: &'a [Sample],
    attained: Option<&'a AttainedEffort>,
) -> ConfidenceLocus<'a> {
    ConfidenceLocus {
        ring,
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
    let mut before_carry = BudgetedCarry::new(at.lattice(), 1);
    let mut after_carry = BudgetedCarry::new(at.lattice(), 1);
    let old = source
        .prepare(&future, &at, &mut before_carry)
        .unwrap()
        .unwrap();
    let new = next[0]
        .prepare(&future, &at, &mut after_carry)
        .unwrap()
        .unwrap();
    assert_ne!(old.law.gram, new.law.gram);
    assert_ne!(old.unit, new.unit);
    // Present map is equal; the exact next requested learning direction is different.
    assert_eq!(source.map, next[0].map);
}

#[test]
fn missing_effort_holds_exchange_but_a_uniform_correlated_comparison_still_learns() {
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
        ConsolidationHold::MissingOrNonpositiveEffort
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
fn actual_contact_fraction_keeps_defects_and_rejects_unattained_or_uphill_exchange() {
    let at = rule(4);
    let source = scalar(rat(5, 1), Rat::zero(), 0, at);
    let sink = scalar(Rat::one(), Rat::zero(), 0, at);
    let samples = vec![sample(vec![Rat::one()], 2)];
    let mut reading = contact(rat(1, 2));
    reading.source_work = rat(3, 4);
    reading.heat = rat(1, 2);
    reading.solve_defect = rat(1, 8);
    reading.split_defect = rat(1, 8);
    let e = effort();
    let (_, read) = prepared(prepare_confidence_exchange(
        input(0, &source, at, &samples, Some(&e)),
        input(1, &sink, at, &samples, Some(&e)),
        &passive(Rat::one()),
        Some(&reading),
        u64::MAX,
    ));
    assert_eq!(read.fraction, rat(1, 2));
    assert_eq!(read.transferred, rat(4, 3));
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
            ConsolidationHold::InvalidTransmission
        );
    }
    let mut uphill = contact(Rat::one());
    uphill.outgoing_energy[1] = rat(2, 1);
    assert_eq!(
        reason(pair(&source, &sink, at, &samples, &uphill)),
        ConsolidationHold::UphillPermission
    );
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
fn nonstoring_material_prior_and_complete_precision_are_admitted_exactly() {
    let at = rule(4);
    let source = scalar(rat(5, 1), Rat::zero(), 0, at);
    let sink = scalar(Rat::one(), Rat::zero(), 0, at);
    let samples = vec![sample(vec![Rat::one()], 2)];
    let e = effort();
    let attained = contact(Rat::one());
    for material in [
        passive(rat(-1, 1)),
        ContactConstitution::new(
            ExactRatMatrix::identity(1).unwrap(),
            ExactRatMatrix::zero(1, 1).unwrap(),
            ExactRatMatrix::identity(1).unwrap(),
        )
        .unwrap(),
        ContactConstitution::new(
            ExactRatMatrix::zero(1, 1).unwrap(),
            ExactRatMatrix::identity(1).unwrap(),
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
            ConsolidationHold::StoringOrActiveContact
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
    let bad = scalar(rat(1, 2), Rat::zero(), 0, at);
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
        ConsolidationHold::UnsupportedReceivingLaw
    );
    let mut codec = source.clone();
    codec.map_codec =
        coarsening::read_map_codec(&mut "map-codec 16 2 1 4 1/16".lines(), &codec.map).unwrap();
    assert_eq!(
        reason(pair(&codec, &sink, at, &samples, &attained)),
        ConsolidationHold::UnsupportedReceivingLaw
    );
    let mut paired = NormalLaw::with_receiving_prior(ExactRatMatrix::zero(2, 2).unwrap(), 0);
    paired.symmetry = PortSymmetry::from_parts(vec![0, 1], vec![Some(1), Some(0)], &[0]);
    let pair_samples = vec![sample(vec![Rat::one(), Rat::zero()], 2)];
    assert_eq!(
        reason(pair(&paired, &paired, at, &pair_samples, &attained)),
        ConsolidationHold::UnsupportedReceivingLaw
    );
}

#[test]
fn absent_foreign_and_nonpositive_attained_readings_hold_only_the_exchange() {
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
        (rat(-1, 1), Rat::one(), Rat::zero()),
        (Rat::one(), Rat::zero(), Rat::zero()),
        (Rat::one(), Rat::one(), rat(-1, 1)),
    ] {
        let wrong = AttainedEffort {
            original_alignment: alignment,
            applied_rate: rate,
            odometer_defect: defect,
        };
        assert_eq!(
            reason(prepare_confidence_exchange(
                input(0, &source, at, &samples, Some(&wrong)),
                input(1, &sink, at, &samples, Some(&e)),
                &material,
                Some(&contact(Rat::one())),
                u64::MAX
            )),
            ConsolidationHold::MissingOrNonpositiveEffort
        );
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
    };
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
    assert_eq!(
        reason(pair(
            &source,
            &sink,
            rule(256),
            &samples,
            &contact(Rat::one())
        )),
        ConsolidationHold::ChartUnavailable
    );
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
