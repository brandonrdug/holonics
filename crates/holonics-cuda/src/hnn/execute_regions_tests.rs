//! Complete independent Word regions against their own singleton execution.
use super::*;
use crate::hnn::moment::ResidentMoment;
use crate::hnn::publication::Loci;
use crate::hnn::store::Pair;
use holonics::compression::landmark::context::{BaseMeasure, StopPrior};
use holonics::geometry::{RatVec3, screw::ScrewGenerator};
use holonics::hnn::constitution::CAMPAIGN_ONE_BUDGET;
use holonics::hnn::field::{ContactDeclaration, CribDeclaration, ReceiverDeclaration};
use holonics::hnn::{
    ChartKey, Constitution, Encoded, FieldDeclaration, ReceivingPhases, RingDeclaration,
};
use holonics::holarchy::terrain::KnownTruth;
use holonics::ratio::{integer, rat};

fn field() -> Field {
    let ring = || RingDeclaration {
        period: 2,
        screw: ScrewGenerator::new(RatVec3::from_i64(0, 0, 1), RatVec3::zero()),
        placements: (0..2)
            .map(|node| FieldDeclaration::quarter_turn(node, 2))
            .collect(),
        lock: vec![0],
        reflector: vec![0, 1],
        admittance: integer(2),
        initial: 0,
    };
    // This is the EXISTING lattice Word's supported h=G=1 port control,
    // not a replacement of the recorded physical pressure fixture.
    Field::declare(
        FieldDeclaration {
            rings: vec![ring(), ring()],
            contacts: vec![ContactDeclaration {
                from: 0,
                to: 1,
                channel: vec![(0, 0)],
                admittance: integer(1),
                exponent: integer(0),
            }],
            loops: vec![],
            sources: vec![0],
            offsets: vec![],
            alphabet: 2,
            step: integer(1),
            exponent_grain: 1,
            receivers: vec![ReceiverDeclaration {
                ring: 1,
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
    .unwrap()
}

fn plan(
    field: &Field,
    theta: &Constitution,
    publication: &Publication<'_>,
    current: &Current,
    source: &SourceMoment,
    snapshot: &MomentSnapshot<'_>,
) -> WordPlan {
    let phases = ReceivingPhases::declare(field, theta, current, &field.receivers()[0]).unwrap();
    let opens = SourceOpen::of(field, source).unwrap();
    let resonators = publication.loci.resonator_operands(field).unwrap();
    WordPlan::form(
        field,
        current,
        publication,
        &phases,
        snapshot,
        &opens,
        &resonators,
    )
    .unwrap()
}

fn refine(
    store: &mut ChartStore<'_>,
    field: &Field,
    publication: &Publication<'_>,
    plan: &WordPlan,
) -> Refined {
    let loci = &publication.loci;
    let operators = plan
        .contacts
        .iter()
        .enumerate()
        .map(|(a, contact)| {
            loci.contact_operator(a, &contact.carry, &contact.conductance, field.step())
                .unwrap()
        })
        .collect::<Vec<_>>();
    let mut pairs = loci
        .rings
        .iter()
        .enumerate()
        .map(|(g, ring)| Pair {
            key: ChartKey::Ring(g),
            matrix: &ring.operator,
            words: &ring.operator_words,
        })
        .collect::<Vec<_>>();
    for (a, operator) in operators.iter().enumerate() {
        pairs.push(Pair {
            key: ChartKey::Contact {
                contact: a,
                carry: plan.contacts[a].carry.clone(),
            },
            matrix: &operator.operator,
            words: &operator.words,
        });
    }
    store.refine(&pairs).unwrap()
}

fn run_distinct_regions(refuse_acknowledgement: bool) {
    let card = Card::open(0).unwrap();
    let field = field();
    let theta = Constitution::initial(&field, CAMPAIGN_ONE_BUDGET).unwrap();
    let publication =
        Rc::new(Publication::publish(&card, Loci::of(&field, &theta).unwrap(), None).unwrap());
    let mut currents = Vec::new();
    let mut sources = Vec::new();
    let mut snapshots = Vec::new();
    for (seed, length) in [(3, 3), (7, 6)] {
        let mut current = Current::at_rest(&field);
        let mut source = SourceMoment::open(&field, &current);
        let mut resident = ResidentMoment::open(&card, &field, &current).unwrap();
        let truth = KnownTruth::uniform(field.alphabet(), seed, 1, length).unwrap();
        let encoded = Encoded::identity(&truth, &field).unwrap().remove(0);
        source.ingest(&field, &mut current, &encoded).unwrap();
        resident.ingest(&encoded).unwrap();
        currents.push(current);
        sources.push(source);
        snapshots.push(resident.snapshot().unwrap());
    }
    let mut stores = (0..sources.len())
        .map(|_| ChartStore::new(&card, field.word_lattice().unwrap()).unwrap())
        .collect::<Vec<_>>();
    let mut refined = Vec::new();
    for (i, store) in stores.iter_mut().enumerate() {
        let p = plan(
            &field,
            &theta,
            &publication,
            &currents[i],
            &sources[i],
            &snapshots[i],
        );
        refined.push(refine(store, &field, &publication, &p));
    }
    let mut expected = Vec::new();
    let mut native = Vec::new();
    for i in 0..sources.len() {
        let phases =
            ReceivingPhases::declare(&field, &theta, &currents[i], &field.receivers()[0]).unwrap();
        let mut charts = holonics::hnn::chart::Charts::new();
        let mut host = holonics::hnn::Word::open_charted(
            &field,
            &theta,
            &currents[i],
            &sources[i],
            &mut charts,
        )
        .unwrap();
        let anchors = host.forward(&phases).unwrap();
        native.push((anchors, host.reception_end().unwrap().change));
        let p = plan(
            &field,
            &theta,
            &publication,
            &currents[i],
            &sources[i],
            &snapshots[i],
        );
        let (word, _) = ResidentWord::forward(
            &card,
            p,
            Rc::clone(&publication),
            &snapshots[i],
            &stores[i],
            &refined[i],
            None,
        )
        .unwrap();
        expected.push(format!("{:?}", word.record));
    }
    assert_ne!(
        expected[0], expected[1],
        "the independently admitted source passages must differ"
    );
    let prepared = (0..sources.len())
        .map(|i| {
            let p = plan(
                &field,
                &theta,
                &publication,
                &currents[i],
                &sources[i],
                &snapshots[i],
            );
            PreparedWord::new(
                &card,
                p,
                Rc::clone(&publication),
                &snapshots[i],
                &stores[i],
                &refined[i],
                None,
            )
            .unwrap()
        })
        .collect();
    let queued = PreparedWords::new(prepared).unwrap().launch().unwrap();
    if refuse_acknowledgement {
        // Fault injection at the real device-status boundary, after genuine
        // complete execution. This tests cohort acknowledgement atomicity,
        // not an arithmetic or middle-stage failure claim.
        let refused = &queued.words[1];
        let status = [1u32, 3u32, 0u32]
            .into_iter()
            .flat_map(u32::to_ne_bytes)
            .collect::<Vec<_>>();
        card.write(&refused.buffer, refused.layout.at(WL_STATUS), &status)
            .unwrap();
        assert!(matches!(
            queued.acknowledge(),
            Err(HnnError::Carrier { .. })
        ));
        return;
    }
    let actual = queued.acknowledge().unwrap();
    assert_eq!(actual.len(), expected.len());
    for (((word, launch), expected), (anchors, change)) in
        actual.into_iter().zip(expected).zip(native)
    {
        assert_eq!(format!("{:?}", word.record), expected);
        assert_eq!(
            crate::hnn::readout::anchors(&word.plan, &word.record),
            anchors
        );
        assert_eq!(
            crate::hnn::readout::crossing(&word.plan, &word.record),
            change
        );
        assert_eq!(launch.forward.grid.x, 2);
        assert!(matches!(
            launch.forward.realization,
            crate::hnn::card::Realization::IndependentWords { words: 2, .. }
        ));
    }
}

#[test]
#[ignore = "requires an NVIDIA GPU and the single native lease"]
fn gpu_distinct_complete_word_regions_equal_their_own_serial_words() {
    run_distinct_regions(false);
}

#[test]
#[ignore = "requires an NVIDIA GPU and the single native lease"]
fn gpu_refused_member_prevents_any_cohort_acknowledgement() {
    run_distinct_regions(true);
}
