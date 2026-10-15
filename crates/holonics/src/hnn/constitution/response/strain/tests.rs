use super::*;
use crate::hnn::propagation::Operands;

fn fixture() -> (Field, Constitution) {
    let field = crate::hnn::tests::learning::chain();
    let theta = Constitution::initial(&field, 1 << 40).unwrap();
    (field, theta)
}

fn load(
    theta: &Constitution,
    updates: &[(usize, Vec<Rat>)],
) -> (
    Constitution,
    Vec<LocalFamilyResponse>,
    Option<LocalStandingReading>,
    Option<StandingProposal>,
    Vec<(Locus, Carrier, usize, Rat)>,
) {
    let mut next = theta.clone();
    let mut reads = updates
        .iter()
        .map(|(g, d)| LocalFamilyResponse {
            locus: Locus::Standing(*g),
            family: Family::Standing,
            quadrance: squared(d),
            original_alignment: squared(d),
            metric_timing: LocalMetricTiming::OriginalPreparation,
            odometer_defect: None,
            requested_step: Rat::one(),
            applied_step: Rat::zero(),
            requested_delta: d.clone(),
            actual_delta: Vec::new(),
            disposition: LocalResponseDisposition::StatisticsOnly,
        })
        .collect::<Vec<_>>();
    let mut strokes = updates
        .iter()
        .map(|(g, _)| {
            let l = Locus::Standing(*g);
            (
                l,
                BudgetedCarry::new(theta.lattice(l).unwrap(), theta.clock(l) + 1),
            )
        })
        .collect();
    let (read, proposal) = theta
        .load_local_standings(&mut next, &mut reads, &mut strokes, None)
        .unwrap();
    let released = strokes
        .iter()
        .flat_map(|(l, s)| s.released().into_iter().map(|(c, i, e)| (*l, c, i, e)))
        .collect();
    (next, reads, read, proposal, released)
}

fn classes(field: &Field, theta: &Constitution) -> Vec<Vec<bool>> {
    Operands::at_cut(field, theta, &Current::at_rest(field))
        .unwrap()
        .rings()
        .iter()
        .map(|r| r.sheets().to_vec())
        .collect()
}

#[test]
fn signed_subthreshold_load_cancels_in_the_existing_carried_standing() {
    let (field, theta) = fixture();
    let ring = 2;
    let u = theta.lattice(Locus::Standing(ring)).unwrap().unit();
    let mut d = vec![Rat::zero(); field.ring(ring).width()];
    d[0] = -&u / integer(2);
    let (loaded, _, read, proposal, _) = load(&theta, &[(ring, d.clone())]);
    assert!(proposal.is_none());
    assert_eq!(read.unwrap().decision, LocalStandingDecision::Loaded);
    assert_eq!(loaded.rings[ring].standing, theta.rings[ring].standing);
    assert_eq!(
        loaded.carries[&(Locus::Standing(ring), Carrier::Standing)].remainder(0),
        d[0]
    );
    assert_eq!(classes(&field, &loaded), classes(&field, &theta));
    assert_eq!(loaded.clock(Locus::Standing(ring)), 1);
    d[0] = -&d[0];
    let (cancelled, _, _, proposal, _) = load(&loaded, &[(ring, d)]);
    assert!(proposal.is_none());
    assert_eq!(cancelled.rings[ring].standing, theta.rings[ring].standing);
    assert!(
        cancelled
            .carries
            .get(&(Locus::Standing(ring), Carrier::Standing))
            .is_none_or(|c| c.0.is_empty())
    );
    assert_eq!(classes(&field, &cancelled), classes(&field, &theta));
}

#[test]
fn subthreshold_strain_survives_supported_cold_state_and_zero_request() {
    let (field, theta) = fixture();
    let ring = 2;
    let mut d = vec![Rat::zero(); field.ring(ring).width()];
    d[0] = -theta.lattice(Locus::Standing(ring)).unwrap().unit() / integer(2);
    let (loaded, _, _, _, _) = load(&theta, &[(ring, d)]);
    let saved = loaded.continuing_state(0).unwrap();
    let text = saved.to_text();
    let decoded = ContinuingState::from_text(&text).unwrap();
    let cold = theta.clone().continued(&decoded).unwrap();
    assert_eq!(cold, loaded);
    assert_eq!(cold.continuing_state(0).unwrap().to_text(), text);
    let (quiet, _, read, proposal, _) = load(
        &cold,
        &[(ring, vec![Rat::zero(); field.ring(ring).width()])],
    );
    assert_eq!(quiet, cold);
    assert!(read.is_none() && proposal.is_none());
}

#[test]
fn joint_carried_endpoint_keeps_every_chart_row_or_defers_the_crossing() {
    let (field, theta) = fixture();
    // Independent directed native-chart controls: two touched rings, both signs,
    // one full field chart. No receiver/target answer enters this arithmetic law.
    for direction in [Rat::one(), -Rat::one()] {
        let updates = [
            (0, vec![direction.clone(); field.ring(0).width()]),
            (2, vec![-direction; field.ring(2).width()]),
        ];
        let (held, _, read, proposal, _) = load(&theta, &updates);
        let read = read.unwrap();
        assert!(read.endpoint_evaluations <= 2);
        assert!(crossings(&theta.standing_contrasts(), &held.standing_contrasts()).is_empty());
        if let Some(proposal) = proposal {
            assert_eq!(read.decision, LocalStandingDecision::Held);
            assert!(!read.crossings.is_empty());
            let turned = held.local_standing_endpoint(&proposal).unwrap();
            assert_eq!(turned.commit(), held.commit());
            assert!(
                !crossings(&theta.standing_contrasts(), &turned.standing_contrasts()).is_empty()
            );
            // Merely forming an offered endpoint cannot alter admitted strain.
            assert_eq!(classes(&field, &held), classes(&field, &theta));
        }
    }
}

#[test]
fn passive_d_work_is_zero_and_its_actual_next_tick_changes() {
    use crate::hnn::ring::{ResonatorMaterial, ResonatorOperands, ResonatorRemainders};
    use crate::hnn::word::{EndChange, PowerForm};
    let (field, theta) = fixture();
    let ring = 0;
    let n = field.ring(ring).width();
    let identity = ExactRatMatrix::identity(n).unwrap();
    let material =
        ResonatorMaterial::new(identity.clone(), identity.clone(), identity, None).unwrap();
    let theta = theta.with_ring_resonator(&field, ring, material).unwrap();
    let mut gains = theta.rings[ring]
        .resonator
        .as_ref()
        .unwrap()
        .gains()
        .to_vec();
    gains[2] = rat(3, 2);
    let mut next = theta.clone();
    next.rings[ring].resonator = Some(
        theta.rings[ring]
            .resonator
            .as_ref()
            .unwrap()
            .with_gains(gains)
            .unwrap(),
    );
    let change = EndChange {
        storage: field
            .rings()
            .iter()
            .map(|r| vec![Rat::zero(); r.width()])
            .collect(),
        arrivals: field
            .contacts()
            .iter()
            .map(|c| {
                let (a, b) = c.ends();
                [
                    vec![Rat::zero(); field.ring(a).width()],
                    vec![Rat::zero(); field.ring(b).width()],
                ]
            })
            .collect(),
        states: field
            .contacts()
            .iter()
            .map(|c| [vec![Rat::zero(); c.width()], vec![Rat::zero(); c.width()]])
            .collect(),
        resonators: (0..field.rings().len())
            .map(|g| (g == ring).then(|| [vec![Rat::one(); n], vec![Rat::one(); n]]))
            .collect(),
        resonator_phases: (0..field.rings().len())
            .map(|g| (g == ring).then_some(0))
            .collect(),
    };
    let current = Current::at_rest(&field);
    let mut reads = vec![LocalFamilyResponse {
        locus: Locus::Resonator(ring),
        family: Family::Resonator(2),
        quadrance: Rat::one(),
        original_alignment: Rat::one(),
        metric_timing: LocalMetricTiming::OriginalPreparation,
        odometer_defect: None,
        requested_step: Rat::one(),
        applied_step: Rat::one(),
        requested_delta: vec![rat(1, 2)],
        actual_delta: vec![],
        disposition: LocalResponseDisposition::Applied,
    }];
    let work = theta
        .admit_local_resonator_d(
            &mut next,
            &mut reads,
            &mut BTreeMap::new(),
            &BTreeMap::new(),
            &field,
            &current,
            Some(&change),
        )
        .unwrap();
    assert_eq!(work[0].storage_work, Some(Rat::zero()));
    assert_eq!(work[0].disposition, LocalResponseDisposition::Applied);
    assert_eq!(
        PowerForm::read(&field, &theta, &current)
            .unwrap()
            .deposition_work(&PowerForm::read(&field, &next, &current).unwrap(), &change)
            .unwrap(),
        Rat::zero()
    );
    let quiet = vec![Rat::zero(); n];
    let drive = vec![Rat::one(); n];
    let step = |m: &ResonatorMaterial| {
        ResonatorOperands::at_cut(ring, m, field.ring(ring).admittance(), field.step(), None)
            .unwrap()
            .step(
                0,
                &drive,
                [&quiet, &quiet],
                &ResonatorRemainders::default(),
                None,
            )
            .unwrap()
    };
    let old = step(theta.rings[ring].resonator.as_ref().unwrap());
    let new = step(next.rings[ring].resonator.as_ref().unwrap());
    assert_ne!(old.rate, new.rate);
    assert_eq!(
        next.rings[ring].resonator.as_ref().unwrap().forms().2,
        &ExactRatMatrix::identity(n).unwrap().scaled(&rat(9, 4))
    );
    assert_ne!(old.output, new.output);
    // A missing held continuation refuses only D, preserving admitted old gain.
    let mut rejected = next.clone();
    let before = theta.rings[ring].resonator.clone();
    let work = theta
        .admit_local_resonator_d(
            &mut rejected,
            &mut reads,
            &mut BTreeMap::new(),
            &BTreeMap::new(),
            &field,
            &current,
            None,
        )
        .unwrap();
    assert!(matches!(
        work[0].disposition,
        LocalResponseDisposition::Reflected { .. }
    ));
    assert_eq!(rejected.rings[ring].resonator, before);
}

#[test]
fn all_released_nonzero_loads_advance_the_native_clock_and_keep_the_kraft_bound() {
    let (field, mut theta) = fixture();
    let ring = 2;
    let locus = Locus::Standing(ring);
    let lattice = theta.lattice(locus).unwrap();
    let count = 8u64;
    // Smaller than half EVERY fine unit in this declared finite clock range.
    // This is a mechanism input, independent of any prediction or target.
    let delta = -Lattice::new(lattice.exponent() + gamma_length(count)).unit() / integer(4);
    let mut released = Rat::zero();
    for m in 1..=count {
        let mut d = vec![Rat::zero(); field.ring(ring).width()];
        d[0] = delta.clone();
        let (next, _, read, proposal, released_parts) = load(&theta, &[(ring, d)]);
        assert_eq!(next.clock(locus), m);
        assert_eq!(next.rings[ring].standing, theta.rings[ring].standing);
        assert!(
            next.carries
                .get(&(locus, Carrier::Standing))
                .is_none_or(|c| c.0.is_empty())
        );
        assert_eq!(read.unwrap().decision, LocalStandingDecision::Loaded);
        assert!(proposal.is_none());
        let actual = released_parts
            .iter()
            .filter(|(l, c, ..)| *l == locus && *c == Carrier::Standing)
            .map(|(_, _, _, e)| e.clone())
            .sum::<Rat>();
        assert_eq!(actual, delta);
        released += actual;
        assert!(released.abs() < lattice.unit() / integer(2));
        theta = next;
    }
}

#[test]
fn declared_two_amplitude_impulse_reaches_the_existing_node_without_forcing_a_verdict() {
    let (field, founding) = fixture();
    let mut theta = crate::hnn::tests::learning::generic(&field, 9);
    use crate::hnn::field::ConstitutionRead;
    for g in 0..field.rings().len() {
        theta = theta
            .with_ports(g, Some(founding.standing(g).to_vec()), None, None)
            .unwrap();
    }
    let before = theta.standing_contrasts();
    let ring = 2;
    let rho = 0;
    assert!(before[ring][rho].is_positive());
    let mut d = vec![Rat::zero(); field.ring(ring).width()];
    // The chart's own diagonal is -I: two amplitudes pass THIS node exactly.
    d[rho] = integer(2) * &before[ring][rho];
    assert!(
        theta
            .lattice(Locus::Standing(ring))
            .unwrap()
            .contains(&d[rho])
    );
    let (held, _, read, proposal, _) = load(&theta, &[(ring, d)]);
    let proposal = proposal.expect("the declared input demonstrably crosses the node");
    assert!(read.unwrap().crossings.contains(&(ring, rho)));
    assert!(crossings(&before, &held.standing_contrasts()).is_empty());
    let turned = held.local_standing_endpoint(&proposal).unwrap();
    assert_eq!(turned.standing_contrasts()[ring][rho], -&before[ring][rho]);
    let old = Operands::at_cut(&field, &held, &Current::at_rest(&field)).unwrap();
    let new = Operands::at_cut(&field, &turned, &Current::at_rest(&field)).unwrap();
    assert_ne!(old.rings()[ring].element(), new.rings()[ring].element());
    assert_eq!(
        held.commit(),
        turned.commit(),
        "forming a proposal is not publication"
    );
    // A consuming verdict belongs exclusively to the ORIGINAL comparison gate;
    // this arithmetic control supplies neither a teacher nor a code ordering.
}
