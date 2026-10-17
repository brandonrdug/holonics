//! The opt-in navigator carrier is a separate exact NormalLaw on the existing source locus.

use super::learning::{OPEN_BUDGET, chain, chain_reach, moment, phases};
use super::support::encoded;
use crate::hnn::HnnError;
use crate::hnn::constitution::{
    Carrier, Constitution, ContinuingState, LinearLocus, LinearStep, Locus, Sample, text_residue,
};
use crate::hnn::field::{ConstitutionRead, Current, Field};
use crate::hnn::moment::{PairPort, SourceMoment};
use crate::hnn::port::Deposit;
use crate::hnn::propagation::Operands;
use crate::hnn::ratio::{HolonRatio, target_phases};
use crate::hnn::word::{Absorption, ExactNavigatorReadFace, PowerForm, Word, WordOpening};
use crate::ratio::linear::ExactRatMatrix;
use crate::ratio::{Rat, integer, rat};
use num_traits::{One, Zero};

fn identity_port(physical_width: usize) -> ExactRatMatrix {
    // The previous scalar realization has four coordinates; this fixture embeds them in the
    // first four coordinates of the field's realified source ring.
    ExactRatMatrix::shaped(
        physical_width,
        4,
        (0..physical_width)
            .map(|row| {
                (0..4)
                    .map(|column| {
                        if row == column {
                            Rat::one()
                        } else {
                            Rat::zero()
                        }
                    })
                    .collect()
            })
            .collect(),
    )
    .unwrap()
}

fn selector(width: usize, index: usize) -> ExactRatMatrix {
    let mut row = vec![Rat::zero(); width];
    row[index] = Rat::one();
    ExactRatMatrix::new(vec![row]).unwrap()
}

fn state_selector(index: usize) -> Vec<Rat> {
    let mut row = vec![Rat::zero(); 4];
    row[index] = Rat::one();
    row
}

fn material_with_nonzero_pair_response(
    field: &Field,
    base: Constitution,
) -> (Constitution, Constitution) {
    let initial = base.pair_port(0, 1).unwrap();
    let rank = initial.rank();
    let width = field.ring(0).width();
    let alphabet = field.alphabet();
    let outputs = (0..rank)
        .map(|row| {
            (0..width)
                .map(|column| {
                    if column == row % width {
                        Rat::one()
                    } else {
                        Rat::zero()
                    }
                })
                .collect()
        })
        .collect();
    let reads = (0..rank)
        .map(|_| vec![integer(1); alphabet])
        .collect::<Vec<_>>();
    let with_pair = base
        .clone()
        .with_pair(
            0,
            1,
            PairPort::new(outputs, reads.clone(), reads.clone()).unwrap(),
        )
        .unwrap();
    let zero_outputs = (0..rank).map(|_| vec![Rat::zero(); width]).collect();
    let count_only = base
        .with_pair(
            0,
            1,
            PairPort::new(zero_outputs, reads.clone(), reads).unwrap(),
        )
        .unwrap();
    (with_pair, count_only)
}

fn opening_with_nav<'a>(
    field: &'a Field,
    material: &Constitution,
    current: &Current,
    source: &SourceMoment,
    coordinates: Vec<Rat>,
    targets: &[usize],
) -> (
    crate::hnn::word::SourceOpeningReceipt,
    Vec<Rat>,
    crate::hnn::port::WordReturn,
) {
    let index = coordinates
        .iter()
        .position(|value| !value.is_zero())
        .expect("the fixture's learned opening has a nonzero coordinate");
    let decoder = selector(field.ring(0).width(), index);
    let scalar = state_selector(index);
    let face =
        ExactNavigatorReadFace::admit(field, material, 0, coordinates.clone(), decoder, scalar)
            .unwrap();
    let (mut word, receipt) = Word::open_exact_received_with_navigator_face(
        field,
        material,
        current,
        source,
        &face,
        &WordOpening::Rest,
    )
    .unwrap();
    assert!(receipt.closes());

    let phases = phases(field, material, current);
    let anchors = word.forward(&phases).unwrap();
    let reads: Vec<_> = anchors
        .iter()
        .map(|anchor| phases.read(field, material, anchor).unwrap())
        .collect();
    let faces = crate::hnn::ratio::Faces::of_reads(&reads, phases.grain()).unwrap();
    // The reverse pass below is the actual Word adjoint; this is not a source-gradient shortcut.
    let target = target_phases(
        field,
        current.lift(),
        field.receivers()[0].ring,
        &encoded(field, targets),
    )
    .unwrap();
    let covector = HolonRatio::compare(faces, targets, &target)
        .unwrap()
        .covector()
        .unwrap();
    let back = word
        .pull_back(
            &covector,
            material.receiving_map(field.receivers()[0].ring).unwrap(),
            &phases,
        )
        .unwrap();
    let reached = back.opening[0].clone();
    (receipt, reached, back)
}

fn rank_two_port(physical_width: usize) -> ExactRatMatrix {
    ExactRatMatrix::shaped(
        physical_width,
        4,
        (0..physical_width)
            .map(|row| {
                (0..4)
                    .map(|column| match (row, column) {
                        (0, 0) | (1, 1) => integer(1),
                        _ => Rat::zero(),
                    })
                    .collect()
            })
            .collect(),
    )
    .unwrap()
}

#[test]
fn independent_navigator_law_is_opt_in_and_retains_its_founding_identity() {
    let field = chain();
    let base = Constitution::initial(&field, OPEN_BUDGET).unwrap();
    let source_before = base.source_law(0).unwrap().map().clone();
    let initial = identity_port(field.ring(0).width());
    let material = base
        .clone()
        .with_navigator_port(0, initial.clone())
        .unwrap();

    assert!(base.navigator_law(0).is_none());
    assert_eq!(material.navigator_law(0).unwrap().map(), &initial);
    assert_eq!(material.source_law(0).unwrap().map(), &source_before);
    assert!(
        material
            .clone()
            .with_navigator_port(0, initial.clone())
            .is_err()
    );
    let mut off_lattice_rows = initial.to_rows();
    off_lattice_rows[0][0] = rat(1, 3);
    assert!(
        base.clone()
            .with_navigator_port(0, ExactRatMatrix::new(off_lattice_rows).unwrap())
            .is_err()
    );
    assert!(matches!(
        base.clone().with_navigator_port(1, initial.clone()),
        Err(HnnError::MissingSourcePort { ring: 1 })
    ));
    assert!(matches!(
        base.clone().with_navigator_port(3, initial.clone()),
        Err(HnnError::RingOutside { ring: 3, rings: 3 })
    ));

    let current_material = material.clone();
    let state = current_material.continuing_state(0).unwrap();
    let text = state.to_text();
    assert!(text.starts_with("schema 3\n"));
    // A schema-2 legacy-shaped state with a valid recomputed check is refused by the schema gate
    // itself, rather than failing early as damaged text.
    let schema_two = text.replacen("schema 3\n", "schema 2\n", 1);
    let check_at = schema_two.rfind("\ncheck ").unwrap();
    let body = &schema_two[..check_at + 1];
    let legacy_text = format!("{body}check {} {}\nend\n", body.len(), text_residue(body));
    assert!(matches!(
        ContinuingState::from_text(&legacy_text),
        Err(HnnError::ContinuingState {
            what: "the explicit state schema (version 3 required)"
        })
    ));

    let restored = base
        .clone()
        .with_navigator_port(0, initial.clone())
        .unwrap()
        .continued(&ContinuingState::from_text(&state.to_text()).unwrap())
        .unwrap();
    assert_eq!(restored.navigator_law(0), current_material.navigator_law(0));
    assert_eq!(restored.source_law(0).unwrap().map(), &source_before);

    let mut changed_rows = initial.to_rows();
    changed_rows[0][0] = integer(2);
    let changed_prior = ExactRatMatrix::new(changed_rows).unwrap();
    let other = base.clone().with_navigator_port(0, changed_prior).unwrap();
    assert_ne!(
        other.material_identity(),
        current_material.material_identity()
    );
    assert!(other.continued(&state).is_err());

    let mut released = current_material.clone();
    released
        .release(&std::collections::BTreeSet::from([Locus::SourcePort(0)]))
        .unwrap();
    assert!(released.released().contains(&Locus::SourcePort(0)));
    assert_eq!(
        released.navigator_law(0).unwrap().map(),
        &ExactRatMatrix::zero(initial.rows(), initial.columns(),).unwrap()
    );
    assert_eq!(released.navigator_founding(0), Some(&initial));
    assert!(released.on_lattice());
    assert!(!released.held().contains(&Locus::SourcePort(0)));
    assert!(
        !released
            .carried_remainders()
            .iter()
            .any(|(locus, carrier, _, _)| {
                *locus == Locus::SourcePort(0)
                    && matches!(carrier, Carrier::NavigatorMap | Carrier::NavigatorGram)
            })
    );
    assert!(released.navigator_port(0).is_none());
    assert!(
        released
            .continuing_state(0)
            .unwrap()
            .to_text()
            .starts_with("schema 3\n")
    );
    let released_state = released.continuing_state(0).unwrap();
    let released_restored = base
        .clone()
        .with_navigator_port(0, initial.clone())
        .unwrap()
        .continued(&ContinuingState::from_text(&released_state.to_text()).unwrap())
        .unwrap();
    assert_eq!(
        released_restored.navigator_law(0),
        released.navigator_law(0)
    );
    assert!(released_restored.navigator_port(0).is_none());

    let current = Current::at_rest(&field);
    let source = SourceMoment::open(&field, &current);
    let mut decoder_row = vec![Rat::zero(); field.ring(0).width()];
    decoder_row[0] = Rat::one();
    let face = ExactNavigatorReadFace::admit(
        &field,
        &current_material,
        0,
        vec![Rat::one(), Rat::zero(), Rat::zero(), Rat::zero()],
        ExactRatMatrix::new(vec![decoder_row]).unwrap(),
        state_selector(0),
    )
    .unwrap();
    assert!(
        Word::open_exact_received_with_navigator_face(
            &field,
            &current_material,
            &current,
            &source,
            &face,
            &WordOpening::Rest,
        )
        .unwrap()
        .1
        .closes()
    );
    assert!(
        Word::open_exact_received_with_navigator_face(
            &field,
            &released,
            &current,
            &source,
            &face,
            &WordOpening::Rest,
        )
        .is_err()
    );
}

#[test]
fn navigator_face_requires_scalar_row_space_but_keeps_full_coordinates() {
    let field = chain();
    let material = Constitution::initial(&field, OPEN_BUDGET)
        .unwrap()
        .with_navigator_port(0, rank_two_port(field.ring(0).width()))
        .unwrap();
    let coordinates = vec![integer(7), integer(2), integer(3), integer(5)];
    let decoder = selector(field.ring(0).width(), 0);
    let scalar = vec![integer(1), Rat::zero(), Rat::zero(), Rat::zero()];
    let face =
        ExactNavigatorReadFace::admit(&field, &material, 0, coordinates.clone(), decoder, scalar)
            .unwrap();
    assert_eq!(face.coordinates(), coordinates);
    assert_eq!(
        face.scalar(),
        &[integer(1), Rat::zero(), Rat::zero(), Rat::zero()]
    );

    // The scalar c x is 7 for both, while the retained coordinate vectors differ.
    let other_coordinates = vec![integer(7), integer(2), integer(13), integer(17)];
    assert_ne!(face.coordinates(), other_coordinates);
    assert_eq!(
        &face.scalar()[0] * &face.coordinates()[0],
        &face.scalar()[0] * &other_coordinates[0]
    );

    let unreadable_scalar = vec![Rat::zero(), Rat::zero(), integer(1), Rat::zero()];
    assert!(
        ExactNavigatorReadFace::admit(
            &field,
            &material,
            0,
            coordinates,
            selector(field.ring(0).width(), 2),
            unreadable_scalar,
        )
        .is_err()
    );

    // Two full coordinate vectors have the same current scalar c x. This explicitly authored
    // permutation action separates them; it is a witness for retaining x, not a claim that this
    // fixture has already admitted the action as a learned map.
    let future_action = ExactRatMatrix::new(vec![
        vec![Rat::zero(), Rat::zero(), integer(1), Rat::zero()],
        vec![Rat::zero(), integer(1), Rat::zero(), Rat::zero()],
        vec![integer(1), Rat::zero(), Rat::zero(), Rat::zero()],
        vec![Rat::zero(), Rat::zero(), Rat::zero(), integer(1)],
    ])
    .unwrap();
    let current_scalar = face.scalar()[0].clone();
    let current_a = &current_scalar * &face.coordinates()[0];
    let current_b = &current_scalar * &other_coordinates[0];
    assert_eq!(current_a, current_b);
    let next_a = future_action.apply(face.coordinates()).unwrap();
    let next_b = future_action.apply(&other_coordinates).unwrap();
    assert_eq!(next_a[0], integer(3));
    assert_eq!(next_b[0], integer(13));
    assert_ne!(next_a[0], next_b[0]);
}

#[test]
fn navigator_face_refuses_stale_material_and_field_then_reopens_from_fresh_admission() {
    let field = chain();
    let initial = identity_port(field.ring(0).width());
    let base = Constitution::initial(&field, OPEN_BUDGET).unwrap();
    let material = base
        .clone()
        .with_navigator_port(0, initial.clone())
        .unwrap();
    let coordinates = vec![integer(3), Rat::zero(), Rat::zero(), Rat::zero()];
    let scalar = state_selector(0);
    let mut decoder_row = vec![Rat::zero(); field.ring(0).width()];
    decoder_row[0] = Rat::one();
    let face = ExactNavigatorReadFace::admit(
        &field,
        &material,
        0,
        coordinates.clone(),
        ExactRatMatrix::new(vec![decoder_row]).unwrap(),
        scalar.clone(),
    )
    .unwrap();
    let current = Current::at_rest(&field);
    let source = SourceMoment::open(&field, &current);

    let mut changed_rows = initial.to_rows();
    changed_rows[0][0] = integer(2);
    let changed_initial = ExactRatMatrix::new(changed_rows).unwrap();
    let changed_material = base
        .clone()
        .with_navigator_port(0, changed_initial.clone())
        .unwrap();
    let (before_current, before_carry) = (current.clone(), source.clone());
    assert!(
        Word::open_exact_received_with_navigator_face(
            &field,
            &changed_material,
            &current,
            &source,
            &face,
            &WordOpening::Rest,
        )
        .is_err()
    );
    assert_eq!(current, before_current);
    assert_eq!(source, before_carry);

    let mut fresh_decoder = vec![Rat::zero(); field.ring(0).width()];
    fresh_decoder[0] = rat(1, 2);
    let fresh = ExactNavigatorReadFace::admit(
        &field,
        &changed_material,
        0,
        coordinates,
        ExactRatMatrix::new(vec![fresh_decoder]).unwrap(),
        scalar,
    )
    .unwrap();
    let (_, fresh_receipt) = Word::open_exact_received_with_navigator_face(
        &field,
        &changed_material,
        &current,
        &source,
        &fresh,
        &WordOpening::Rest,
    )
    .unwrap();
    assert!(fresh_receipt.closes());

    let field_other = super::learning::chain_two();
    let material_other = Constitution::initial(&field_other, OPEN_BUDGET)
        .unwrap()
        .with_navigator_port(0, identity_port(field_other.ring(0).width()))
        .unwrap();
    let current_other = Current::at_rest(&field_other);
    let source_other = SourceMoment::open(&field_other, &current_other);
    assert!(
        Word::open_exact_received_with_navigator_face(
            &field_other,
            &material_other,
            &current_other,
            &source_other,
            &fresh,
            &WordOpening::Rest,
        )
        .is_err()
    );
}

#[test]
fn actual_word_adjoint_deposits_only_the_independent_navigator_law() {
    let field = chain();
    let initial_port = identity_port(field.ring(0).width());
    let base = Constitution::initial(&field, OPEN_BUDGET).unwrap();
    let (current, source) = moment(&field, 813, 9);
    let zero_receiver_material = base
        .clone()
        .with_navigator_port(0, initial_port.clone())
        .unwrap();
    let zero_receiver_baseline = source
        .open_storage(&field, &zero_receiver_material, &current)
        .unwrap();
    assert!(
        zero_receiver_baseline[0]
            .iter()
            .any(|value| !value.is_zero())
    );
    // This authored fixture chooses x as the first four entries of the actual SourceMoment vector;
    // Eν embeds the four learned coordinates in the first four physical coordinates so the
    // quadratic work cross term is guaranteed nonzero.
    let coordinates = zero_receiver_baseline[0][..4].to_vec();
    let carrier = initial_port.apply(&coordinates).unwrap();
    let target_probes = [vec![0usize, 0], vec![0, 1], vec![1, 0], vec![1, 1]];

    // R=0 is the native initial-condition negative control: all fixed target probes must pull
    // back to zero because the reverse receiver seed is Rᵀ times the target gradient.
    let mut zero_receiver_readings = Vec::new();
    for targets in &target_probes {
        let (_, reached, _) = opening_with_nav(
            &field,
            &zero_receiver_material,
            &current,
            &source,
            coordinates.clone(),
            targets,
        );
        zero_receiver_readings.push((targets.clone(), reached.clone()));
        assert!(reached.iter().all(Zero::is_zero));
    }
    println!("fixed target-probe adjoints under founding R=0: {zero_receiver_readings:?}");

    // Author one concrete, nonzero receiver map at the declared receiver ring. This is a fixture
    // input to exercise the existing Word reverse pass; it is not inferred with Eν.
    let receiver_ring = field.receivers()[0].ring;
    let receiver_width = field.ring(receiver_ring).width();
    let mut receiver_rows = vec![vec![Rat::zero(); receiver_width]; 2 * field.alphabet()];
    for index in 0..receiver_width.min(2 * field.alphabet()) {
        receiver_rows[index][index] = Rat::one();
    }
    let receiver_map = ExactRatMatrix::new(receiver_rows).unwrap();
    let material = base
        .with_ports(receiver_ring, None, None, Some(receiver_map))
        .unwrap()
        .with_navigator_port(0, initial_port.clone())
        .unwrap();
    let baseline = source.open_storage(&field, &material, &current).unwrap();
    assert_eq!(baseline, zero_receiver_baseline);
    let form = PowerForm::read(&field, &material, &current).unwrap();
    let mut combined = baseline[0].clone();
    for (value, addend) in combined.iter_mut().zip(&carrier) {
        *value += addend;
    }
    let cross = form.ring_power(0, &combined)
        - form.ring_power(0, &baseline[0])
        - form.ring_power(0, &carrier);
    assert!(cross > Rat::zero());

    // Reuse exactly the same complete predeclared target set under the explicit nonzero R.
    let mut candidate_readings = Vec::new();
    let mut selected = None;
    for targets in &target_probes {
        let (candidate_receipt, candidate_reached, candidate_back) = opening_with_nav(
            &field,
            &material,
            &current,
            &source,
            coordinates.clone(),
            targets,
        );
        candidate_readings.push((targets.clone(), candidate_reached.clone()));
        if selected.is_none() && candidate_reached.iter().any(|value| !value.is_zero()) {
            selected = Some((
                targets.clone(),
                candidate_receipt,
                candidate_reached,
                candidate_back,
            ));
        }
    }
    println!("fixed target-probe adjoints on source ring 0: {candidate_readings:?}");
    let (selected_targets, receipt, reached, back) = selected
        .expect("the fixed target probe set has an actual native return reaching source ring 0");
    println!("selected target from fixed probe set: {selected_targets:?}");
    let (_, baseline_receipt) =
        Word::open_exact_received(&field, &material, &current, &source, &WordOpening::Rest)
            .unwrap();
    assert!(baseline_receipt.closes());
    assert!(receipt.closes());
    assert_eq!(receipt.imposed, form.ring_power(0, &combined));
    assert_ne!(
        receipt.imposed,
        baseline_receipt.imposed + form.ring_power(0, &carrier)
    );
    assert!(reached.iter().any(|value| !value.is_zero()));
    assert_eq!(back.opening[0], reached);

    let old_source = material.source_law(0).unwrap().map().clone();
    let old_nav = material.navigator_law(0).unwrap().map().clone();
    let sample = Sample {
        weight: Rat::one(),
        feature: coordinates.clone(),
        covector: reached.iter().map(|value| -value).collect(),
        masses: None,
    };
    let deposit = Deposit::new(
        material.commit(),
        vec![LinearStep {
            locus: LinearLocus::NavigatorPort(0),
            samples: vec![sample.clone()],
        }],
        Vec::new(),
        vec![Locus::SourcePort(0)],
    )
    .with_reach(chain_reach());
    let (next, reading) = material.deposited(&deposit).unwrap();
    assert!(reading.loci.contains(&Locus::SourcePort(0)));
    assert_ne!(next.navigator_law(0).unwrap().map(), &old_nav);
    assert_eq!(next.source_law(0).unwrap().map(), &old_source);
    assert!(next.on_lattice());

    // The live Eν map moved at the deposit, so its pre-deposit scalar face is stale. Re-solve
    // Eνᵀd=c against the actual next map for this same fixed scalar c, then use the newly admitted
    // face on a real Word opening. This is exact chart refresh, not a new learned-law update.
    let scalar_index = coordinates
        .iter()
        .position(|value| !value.is_zero())
        .unwrap();
    let scalar = state_selector(scalar_index);
    let predeposit_face = ExactNavigatorReadFace::admit(
        &field,
        &material,
        0,
        coordinates.clone(),
        selector(field.ring(0).width(), scalar_index),
        scalar.clone(),
    )
    .unwrap();
    assert!(
        Word::open_exact_received_with_navigator_face(
            &field,
            &next,
            &current,
            &source,
            &predeposit_face,
            &WordOpening::Rest,
        )
        .is_err()
    );
    let next_port = next.navigator_port(0).unwrap();
    let decoder_row = next_port
        .transpose()
        .unwrap()
        .preimage_fibre(&scalar)
        .unwrap()
        .expect("the moved rank-four map still reads this scalar")
        .0;
    let decoder = ExactRatMatrix::new(vec![decoder_row]).unwrap();
    assert_eq!(
        decoder.multiply(next_port).unwrap(),
        ExactRatMatrix::new(vec![scalar.clone()]).unwrap()
    );
    let refreshed_face =
        ExactNavigatorReadFace::admit(&field, &next, 0, coordinates, decoder, scalar).unwrap();
    let (_, refreshed_receipt) = Word::open_exact_received_with_navigator_face(
        &field,
        &next,
        &current,
        &source,
        &refreshed_face,
        &WordOpening::Rest,
    )
    .unwrap();
    assert!(refreshed_receipt.closes());

    let changes = material
        .staged_comparison_candidate(&deposit, &material.held(), 0)
        .unwrap()
        .changes();
    assert!(
        changes
            .published_operand_loci
            .contains(&Locus::SourcePort(0))
    );
    assert!(
        changes
            .matrix_deltas
            .iter()
            .any(|delta| { delta.locus == Locus::SourcePort(0) && delta.operand == "navigator" })
    );
    let navigator_carries = next
        .carried_remainders()
        .into_iter()
        .filter(|(locus, carrier, _, _)| {
            *locus == Locus::SourcePort(0)
                && matches!(carrier, Carrier::NavigatorMap | Carrier::NavigatorGram)
        })
        .collect::<Vec<_>>();
    println!("actual navigator map/Gram remainders: {navigator_carries:?}");
    assert!(
        !navigator_carries.is_empty(),
        "the actual-adjoint sample is expected to leave a navigator lattice remainder"
    );
    assert!(
        navigator_carries
            .iter()
            .any(|(_, carrier, _, _)| { *carrier == Carrier::NavigatorMap })
    );
    assert!(navigator_carries.iter().all(|(_, carrier, _, _)| matches!(
        carrier,
        Carrier::NavigatorMap | Carrier::NavigatorGram
    )));
    let mut released_after_deposit = next.clone();
    released_after_deposit
        .release(&std::collections::BTreeSet::from([Locus::SourcePort(0)]))
        .unwrap();
    assert!(
        released_after_deposit
            .carried_remainders()
            .iter()
            .all(|(locus, carrier, _, _)| {
                *locus != Locus::SourcePort(0)
                    || !matches!(carrier, Carrier::NavigatorMap | Carrier::NavigatorGram)
            })
    );
    assert!(
        released_after_deposit
            .navigator_law(0)
            .unwrap()
            .map()
            .entries()
            .iter()
            .all(Zero::is_zero)
    );
    assert!(released_after_deposit.navigator_port(0).is_none());
    let exact = next.with_remainders().unwrap();
    let nav = next.navigator_law(0).unwrap();
    let exact_nav = exact.navigator_law(0).unwrap();
    assert_eq!(
        exact_nav.map(),
        &nav.map().add(&nav.map_remainder()).unwrap()
    );
    assert_eq!(
        exact_nav.gram(),
        nav.gram().add(&nav.gram_remainder()).unwrap()
    );
    assert_eq!(exact.with_remainders().unwrap(), exact);
    assert!(
        !exact
            .carried_remainders()
            .iter()
            .any(|(locus, carrier, _, _)| {
                *locus == Locus::SourcePort(0)
                    && matches!(carrier, Carrier::NavigatorMap | Carrier::NavigatorGram)
            })
    );
    assert!(
        next.clone()
            .with_navigator_port(0, initial_port.clone())
            .is_err()
    );

    // Both linear names share the declared source locus. The conflict refuses before any update.
    let conflict = Deposit::new(
        material.commit(),
        vec![
            LinearStep {
                locus: LinearLocus::SourcePort(0),
                samples: vec![sample.clone()],
            },
            LinearStep {
                locus: LinearLocus::NavigatorPort(0),
                samples: vec![sample],
            },
        ],
        Vec::new(),
        vec![Locus::SourcePort(0)],
    )
    .with_reach(chain_reach());
    assert!(matches!(
        material.deposited(&conflict),
        Err(HnnError::RepeatedLinearStep {
            locus: Locus::SourcePort(0)
        })
    ));
    assert_eq!(material.navigator_law(0).unwrap().map(), &old_nav);
    assert_eq!(material.source_law(0).unwrap().map(), &old_source);

    let state = next.continuing_state(0).unwrap();
    let restored = Constitution::initial(&field, OPEN_BUDGET)
        .unwrap()
        .with_navigator_port(0, initial_port)
        .unwrap()
        .continued(&ContinuingState::from_text(&state.to_text()).unwrap())
        .unwrap();
    assert_eq!(restored.navigator_law(0), next.navigator_law(0));
    assert_eq!(restored.source_law(0).unwrap().map(), &old_source);
}

#[test]
fn phase_placed_opening_uses_current_ring_lift_and_inverse_rotated_adjoint() {
    let field = chain();
    let initial_port = identity_port(field.ring(0).width());
    let (base, count_only_pair) = material_with_nonzero_pair_response(
        &field,
        Constitution::initial(&field, OPEN_BUDGET).unwrap(),
    );
    let (current, source) = moment(&field, 813, 5);
    assert!(
        !current.lift()[0].is_zero(),
        "fixture requires nonzero source lift"
    );

    let receiver_ring = field.receivers()[0].ring;
    let receiver_width = field.ring(receiver_ring).width();
    let mut receiver_rows = vec![vec![Rat::zero(); receiver_width]; 2 * field.alphabet()];
    for index in 0..receiver_width.min(2 * field.alphabet()) {
        receiver_rows[index][index] = Rat::one();
    }
    let receiver_map = ExactRatMatrix::new(receiver_rows).unwrap();
    let material = base
        .with_ports(receiver_ring, None, None, Some(receiver_map))
        .unwrap()
        .with_navigator_port(0, initial_port.clone())
        .unwrap();

    let baseline = source.open_storage(&field, &material, &current).unwrap();
    let count_only_baseline = source
        .open_storage(&field, &count_only_pair, &current)
        .unwrap();
    assert_ne!(
        baseline, count_only_baseline,
        "fixture must retain a nonzero native pair response"
    );
    let coordinates = baseline[0][..4].to_vec();
    let unrotated_carrier = initial_port.apply(&coordinates).unwrap();
    let phase = &current.lift()[0];
    let inverse_phase = -phase;
    let source_ring = field.ring(0);
    let placed_carrier = source_ring.rotate(&unrotated_carrier, phase);
    assert_ne!(
        placed_carrier, unrotated_carrier,
        "fixture requires a nonzero phase class modulo the source rotor order"
    );

    // At zero lift, the placed API is exactly the legacy unrotated API on the same received
    // SourceMoment baseline and admitted carrier face.
    let zero_current = Current::at_rest(&field);
    assert!(zero_current.lift()[0].is_zero());
    let zero_source = SourceMoment::open(&field, &zero_current);
    let zero_coordinates = vec![integer(1), integer(2), integer(3), integer(4)];
    let zero_face = ExactNavigatorReadFace::admit(
        &field,
        &material,
        0,
        zero_coordinates,
        selector(source_ring.width(), 0),
        state_selector(0),
    )
    .unwrap();
    let (zero_legacy, zero_legacy_receipt) = Word::open_exact_received_with_navigator_face(
        &field,
        &material,
        &zero_current,
        &zero_source,
        &zero_face,
        &WordOpening::Rest,
    )
    .unwrap();
    let (zero_placed, zero_placed_receipt) = Word::open_exact_received_with_placed_navigator_face(
        &field,
        &material,
        &zero_current,
        &zero_source,
        &zero_face,
        &WordOpening::Rest,
    )
    .unwrap();
    assert_eq!(zero_legacy.change().unwrap(), zero_placed.change().unwrap());
    assert_eq!(zero_legacy_receipt, zero_placed_receipt);
    assert!(zero_placed_receipt.closes());

    let scalar_index = coordinates
        .iter()
        .position(|value| !value.is_zero())
        .expect("the opened fixture has a nonzero navigator coordinate");
    let face = ExactNavigatorReadFace::admit(
        &field,
        &material,
        0,
        coordinates.clone(),
        selector(source_ring.width(), scalar_index),
        state_selector(scalar_index),
    )
    .unwrap();
    let baseline_receipt =
        Word::open_exact_received(&field, &material, &current, &source, &WordOpening::Rest)
            .unwrap()
            .1;
    let (mut word, receipt) = Word::open_exact_received_with_placed_navigator_face(
        &field,
        &material,
        &current,
        &source,
        &face,
        &WordOpening::Rest,
    )
    .unwrap();
    assert!(baseline_receipt.closes());
    assert!(receipt.closes());
    let (mut carry_producer, carry_producer_receipt) =
        Word::open_exact_received_with_placed_navigator_face(
            &field,
            &material,
            &current,
            &source,
            &face,
            &WordOpening::Rest,
        )
        .unwrap();
    assert!(carry_producer_receipt.closes());

    let form = PowerForm::read(&field, &material, &current).unwrap();
    let mut combined = baseline.clone();
    for (value, addend) in combined[0].iter_mut().zip(&placed_carrier) {
        *value += addend;
    }
    let cross = form.ring_power(0, &combined[0])
        - form.ring_power(0, &baseline[0])
        - form.ring_power(0, &placed_carrier);
    assert_ne!(
        cross,
        Rat::zero(),
        "placed opening must exercise combined-work cross term"
    );
    assert_eq!(
        receipt.imposed,
        baseline_receipt.imposed + form.ring_power(0, &placed_carrier) + &cross
    );

    let receiver_phases = phases(&field, &material, &current);
    let anchors = word.forward(&receiver_phases).unwrap();
    let reads: Vec<_> = anchors
        .iter()
        .map(|anchor| receiver_phases.read(&field, &material, anchor).unwrap())
        .collect();
    let observed = vec![0usize, 0];
    let faces = crate::hnn::ratio::Faces::of_reads(&reads, receiver_phases.grain()).unwrap();
    let target = target_phases(
        &field,
        current.lift(),
        receiver_ring,
        &encoded(&field, &observed),
    )
    .unwrap();
    let target_covector = HolonRatio::compare(faces, &observed, &target)
        .unwrap()
        .covector()
        .unwrap();
    let back = word
        .pull_back(
            &target_covector,
            material.receiving_map(receiver_ring).unwrap(),
            &receiver_phases,
        )
        .unwrap();
    let physical_adjoint = &back.opening[0];
    let carrier_adjoint = source_ring.rotate(physical_adjoint, &inverse_phase);

    let dot =
        |left: &[Rat], right: &[Rat]| -> Rat { left.iter().zip(right).map(|(a, b)| a * b).sum() };
    let placed_pairing = dot(physical_adjoint, &placed_carrier);
    let pulled_back_pairing = dot(&carrier_adjoint, &unrotated_carrier);
    let omitted_rotation_pairing = dot(physical_adjoint, &unrotated_carrier);
    assert_eq!(placed_pairing, pulled_back_pairing);
    assert_ne!(placed_pairing, omitted_rotation_pairing);

    // NavigatorMap's actual Word sample is the negative inverse-rotated source covector paired
    // with the retained full x. This tests the existing native law with an actual Word adjoint.
    let sample = Sample {
        weight: Rat::one(),
        feature: coordinates.clone(),
        covector: carrier_adjoint.iter().map(|value| -value).collect(),
        masses: None,
    };
    println!(
        "phase-placed opening: lift={:?}, P^lift Eνx={placed_carrier:?}, -P^-lift h={:?}, work-cross={cross}",
        current.lift(),
        sample.covector
    );
    // Produce a real one-tick carried interior from the placed Word. Its absolute opening tick is
    // checked after the actual navigator deposit and fresh face admission below.
    carry_producer.tick().unwrap();
    let carry = carry_producer.reception_end().unwrap();
    assert_eq!(carry.ticks, 1);
    let carried_interior = carry.interior(&field);
    assert!(
        carried_interior
            .storage
            .iter()
            .skip(1)
            .flatten()
            .any(|value| !value.is_zero())
            || carried_interior
                .arrivals
                .iter()
                .flatten()
                .flatten()
                .any(|value| !value.is_zero())
            || carried_interior
                .states
                .iter()
                .flatten()
                .flatten()
                .any(|value| !value.is_zero()),
        "fixture must carry a nonzero interior"
    );
    let received_opening = WordOpening::Received {
        carry: carry.clone(),
        absorption: Absorption::Nothing,
    };

    let old_current_lift = current.lift().to_vec();
    let old_source = material.source_law(0).unwrap().map().clone();
    let old_nav = material.navigator_law(0).unwrap().map().clone();
    let source_before = source.clone();
    let deposit = Deposit::new(
        material.commit(),
        vec![LinearStep {
            locus: LinearLocus::NavigatorPort(0),
            samples: vec![sample],
        }],
        Vec::new(),
        vec![Locus::SourcePort(0)],
    )
    .with_reach(chain_reach());
    let (next, reading) = material.deposited(&deposit).unwrap();
    assert!(reading.loci.contains(&Locus::SourcePort(0)));
    assert_ne!(next.navigator_law(0).unwrap().map(), &old_nav);
    assert_eq!(next.source_law(0).unwrap().map(), &old_source);
    assert!(next.on_lattice());

    assert!(
        Word::open_exact_received_with_placed_navigator_face(
            &field,
            &next,
            &current,
            &source,
            &face,
            &received_opening,
        )
        .is_err()
    );
    assert_eq!(current.lift(), old_current_lift);
    assert_eq!(source, source_before);

    // The actual deposited Eν changed the old face. Recompute only its decoder from that map,
    // preserving the same full x and scalar c, then reopen the same real carried interior.
    let next_port = next.navigator_port(0).unwrap();
    let scalar = ExactRatMatrix::new(vec![face.scalar().to_vec()]).unwrap();
    let decoder_row = next_port
        .transpose()
        .unwrap()
        .preimage_fibre(&face.scalar().to_vec())
        .unwrap()
        .expect("the actual next map retains the fixture scalar in its row space")
        .0;
    let decoder = ExactRatMatrix::new(vec![decoder_row]).unwrap();
    assert_eq!(decoder.multiply(next_port).unwrap(), scalar);
    let fresh_face = ExactNavigatorReadFace::admit(
        &field,
        &next,
        0,
        face.coordinates().to_vec(),
        decoder,
        face.scalar().to_vec(),
    )
    .unwrap();
    let (mut received, received_receipt) = Word::open_exact_received_with_placed_navigator_face(
        &field,
        &next,
        &current,
        &source,
        &fresh_face,
        &received_opening,
    )
    .unwrap();
    assert_eq!(received.opened_at(), carry.ticks);
    assert_eq!(current.lift(), old_current_lift);
    assert!(received_receipt.closes());

    let operands = Operands::exact_at_cut(&field, &next, &current).unwrap();
    let conductances = operands
        .contacts()
        .iter()
        .map(|contact| contact.conductance().clone())
        .collect::<Vec<_>>();
    let capacities = operands
        .contacts()
        .iter()
        .map(|contact| contact.forms().0)
        .collect::<Vec<_>>();
    let resonators = operands
        .resonators()
        .iter()
        .map(|resonator| resonator.as_ref().map(|r| r.material().forms().0))
        .collect::<Vec<_>>();
    let crossed = carry
        .crossed(&conductances, &capacities, &resonators)
        .unwrap();
    let next_baseline = source.open_storage(&field, &next, &current).unwrap();
    let next_unrotated = next_port.apply(face.coordinates()).unwrap();
    let next_placed = source_ring.rotate(&next_unrotated, &current.lift()[0]);
    let mut expected = crossed;
    for &source_ring_index in field.sources() {
        expected.storage[source_ring_index] =
            vec![Rat::zero(); field.ring(source_ring_index).width()];
    }
    expected.storage[0] = next_baseline[0]
        .iter()
        .zip(&next_placed)
        .map(|(baseline, carrier)| baseline + carrier)
        .collect();
    assert_eq!(received.change().unwrap(), expected);
    assert!(received.tick().unwrap().closes());
    assert_eq!(received.opened_at(), carry.ticks);
    assert_eq!(current.lift(), old_current_lift);
}
